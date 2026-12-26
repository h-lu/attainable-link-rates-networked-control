module

public import RateReview.Proofs.Score.Builder
public import RateReview.Proofs.Programs

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Counter
open Effective Score


/-- Every instruction reads finitely many registers, changes at most one,
and increases the largest register by at most one. -/
inductive Instruction (Q : Type)
  | stop
  | write (i : ℕ) (a : Option ℕ) (inc : Bool) (q : Q)
  | branch (a b : Option ℕ) (yes no : Q)

structure Code where
  Q : Type
  [fin : Fintype Q]
  start : Q
  inst : Q → Instruction Q

attribute [instance] Code.fin

def assign (s : Store) (i : ℕ) (a : Option ℕ) (b : Bool) :=
  Function.update s i (val s a + b.toNat)

def execute {Q : Type} (s : Store) : Instruction Q → Option (Q × Store)
  | .stop => none
  | .write i a b q => some (q,assign s i a b)
  | .branch i j y n => some (if val s i = val s j then y else n,s)

def Code.step (C : Code) (q : C.Q) (s : Store) := execute s (C.inst q)

inductive Ends (C : Code) : C.Q → Store → Store → Prop
  | done {q s} : C.step q s = none → Ends C q s s
  | more {q q' s s' t} : C.step q s = some (q',s') → Ends C q' s' t → Ends C q s t

def Completes (C : Code) (s : Store) (P : Store → Prop) :=
  ∃ t, Ends C C.start s t ∧ P t

variable {C D : Code} {q : C.Q} {s t u : Store} {P : Store → Prop}

theorem Ends.unique (h : Ends C q s t) (h' : Ends C q s u) : t = u := by
  induction h with
  | done he =>
    cases h' with
    | done => rfl
    | more h => rw [he] at h; contradiction
  | more he _ ih =>
    cases h' with
    | done h => rw [he] at h; contradiction
    | more h h' =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans he))
      exact ih h'

def attach {X Y : Type} (f : X → Y) (j : Instruction Y) : Instruction X → Instruction Y
  | .stop => j
  | .write i a b q => .write i a b (f q)
  | .branch a b y n => .branch a b (f y) (f n)

theorem attach_step {X Y : Type} (f : X → Y) (j : Instruction Y) (a : Instruction X) :
    execute s (attach f j a) =
      match execute s a with
      | none => execute s j
      | some (q,t) => some (f q,t) := by
  cases a <;> simp [execute,attach,apply_ite f]

theorem Ends.attach (h : Ends C q s t) (f : C.Q → D.Q) (j : Instruction D.Q)
    (he : ∀ q, D.inst (f q) = Counter.attach f j (C.inst q))
    (hh : ∀ q, D.inst (f q) = j → Ends D (f q) t u) :
    Ends D (f q) s u := by
  induction h with
  | @done q s hx =>
    apply hh
    rw [he]
    unfold Code.step at hx
    cases hw : C.inst q <;> simp [hw,execute,Counter.attach] at hx ⊢
  | more h _ ih =>
    refine Ends.more ?_ (ih hh)
    unfold Code.step at h ⊢
    rw [he,attach_step,h]

def jump {X : Type} (x : X) : Instruction X := .branch none none x x

def chain (C D : Code) : Code where
  Q := C.Q ⊕ D.Q
  start := .inl C.start
  inst := Sum.elim (fun q => attach Sum.inl (jump (.inr D.start)) (C.inst q))
    (fun q => attach Sum.inr .stop (D.inst q))

theorem Ends.chain (h : Ends C q s t) (h' : Ends D D.start t u) :
    Ends (Counter.chain C D) (.inl q) s u := by
  apply h.attach (D := Counter.chain C D) Sum.inl (jump (.inr D.start)) (fun _ => rfl)
  intro r hr
  refine Ends.more (q' := Sum.inr D.start) (s' := t) ?_ ?_
  · unfold Code.step; erw [hr]; simp [jump,execute]
  exact h'.attach (D := Counter.chain C D) Sum.inr .stop (fun _ => rfl)
    (fun _ h => Ends.done (by unfold Code.step; erw [h]; rfl))

def put (i : ℕ) (a : Option ℕ) (b : Bool) : Code where
  Q := Bool
  start := false
  inst q := if q then .stop else .write i a b true

theorem ends_put (i a b) (s : Store) :
    Ends (put i a b) (put i a b).start s (assign s i a b) :=
  .more (q' := true) (s' := assign s i a b) rfl (.done rfl)

def loop (i j : Option ℕ) (C : Code) : Code where
  Q := Option C.Q ⊕ Unit
  start := .inl none
  inst
    | .inl none => .branch i j (.inr ()) (.inl (some C.start))
    | .inl (some q) => attach (fun q => .inl (some q)) (jump (.inl none)) (C.inst q)
    | .inr () => .stop

theorem ends_loop {i j} (h : val s i = val s j) : Ends (loop i j C) (loop i j C).start s s := by
  refine .more (q' := Sum.inr ()) (s' := s) ?_ (.done rfl)
  simp [Code.step,execute,loop,h]

theorem Ends.loop {i j} (h : Ends C C.start s t) (hne : val s i ≠ val s j)
    (h' : Ends (Counter.loop i j C) (Counter.loop i j C).start t u) :
    Ends (Counter.loop i j C) (Counter.loop i j C).start s u := by
  refine .more (q' := Sum.inl (some C.start)) (s' := s) ?_ ?_
  · simp [Code.step,execute,Counter.loop,hne]
  apply h.attach (D := Counter.loop i j C) (fun q => .inl (some q))
    (jump (.inl none)) (fun _ => rfl)
  intro q hq
  exact Ends.more (by unfold Code.step; erw [hq]; rfl) h'

end Counter

end Attainable
end
