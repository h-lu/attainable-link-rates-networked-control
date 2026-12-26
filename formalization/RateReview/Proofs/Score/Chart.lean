module

public import Statement

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


abbrev Store := ℕ → ℕ

/-- Only equality tests, copies, increment and erasure are needed. -/
inductive Op where
  | skip
  | put (k : ℕ) (a : Option ℕ) (d : ℕ)
  | test (i j : ℕ)

def val (s : Store) (i : Option ℕ) : ℕ := i.elim 0 s

def Op.step : Op → Store → Store
  | .put k a d, s => Function.update s k (val s a + d)
  | _, s => s

def Op.ok : Op → Store → Prop
  | .test i j, s => s i = s j
  | _, _ => True

structure Chart where
  Q : Type
  A : Type
  [finQ : Fintype Q]
  [finA : Fintype A]
  start : Q
  stop : Q
  src : A → Q
  dst : A → Q
  act : A → Op

attribute [instance] Chart.finQ Chart.finA

inductive Path (C : Chart) : C.Q → Store → C.Q → Store → Prop
  | refl (q s) : Path C q s q s
  | tail {q s t} (a : C.A) : Path C q s (C.src a) t → (C.act a).ok t →
    Path C q s (C.dst a) ((C.act a).step t)

def Run (C : Chart) (s t : Store) := Path C C.start s C.stop t

variable {C D : Chart} {q r v : C.Q} {s t u : Store}

theorem Path.trans (h : Path C q s r t) (h' : Path C r t v u) : Path C q s v u := by
  induction h' with
  | refl => exact h
  | tail a _ ha ih => exact .tail a ih ha

theorem Path.invariant (I : C.Q → Store → Prop) (h : Path C q s r t) (h₀ : I q s)
    (hi : ∀ (a : C.A) (w : Store), I (C.src a) w → (C.act a).ok w →
      I (C.dst a) ((C.act a).step w)) : I r t := by
  induction h with
  | refl => exact h₀
  | tail a _ ha ih => exact hi a _ ih ha

theorem Path.map (h : Path C q s r t) (f : C.Q → D.Q) (g : C.A → D.A)
    (h₁ : ∀ a, f (C.src a) = D.src (g a)) (h₂ : ∀ a, f (C.dst a) = D.dst (g a))
    (h₃ : ∀ a, C.act a = D.act (g a)) : Path D (f q) s (f r) t := by
  induction h with
  | refl => exact .refl ..
  | tail a _ ha ih =>
    rw [h₁] at ih
    rw [h₃] at ha
    rw [h₂,h₃]
    exact .tail (g a) ih ha

def single (a : Op) : Chart where
  Q := Bool
  A := Unit
  start := false
  stop := true
  src _ := false
  dst _ := true
  act _ := a

theorem run_single (a : Op) : Run (single a) s t ↔ a.ok s ∧ t = a.step s := by
  constructor
  · intro h
    let I (q : Bool) (v : Store) := if q then a.ok s ∧ v = a.step s else v = s
    apply Path.invariant (C := single a) I h (show s = s from rfl)
    intro _ w hw ha
    change w = s at hw
    subst w
    exact ⟨ha,rfl⟩
  · rintro ⟨ha,rfl⟩
    exact Path.tail (C := single a) () (.refl ..) ha

def seq (C D : Chart) : Chart where
  Q := C.Q ⊕ D.Q
  A := Option (C.A ⊕ D.A)
  start := .inl C.start
  stop := .inr D.stop
  src := fun
    | none => .inl C.stop
    | some (.inl a) => .inl (C.src a)
    | some (.inr a) => .inr (D.src a)
  dst := fun
    | none => .inr D.start
    | some (.inl a) => .inl (C.dst a)
    | some (.inr a) => .inr (D.dst a)
  act := fun
    | none => .skip
    | some (.inl a) => C.act a
    | some (.inr a) => D.act a

theorem run_seq : Run (seq C D) s t ↔ ∃ u, Run C s u ∧ Run D u t := by
  constructor
  · intro h
    let I : C.Q ⊕ D.Q → Store → Prop := fun
      | .inl q,w => Path C C.start s q w
      | .inr q,w => ∃ u, Run C s u ∧ Path D D.start u q w
    apply Path.invariant (C := seq C D) I h (Path.refl ..)
    rintro (_|a|b) w hw ha
    · exact ⟨_,hw,.refl ..⟩
    · exact Path.tail (C := C) a hw ha
    · obtain ⟨u,hu,h'⟩ := hw
      exact ⟨u,hu,.tail b h' ha⟩
  · rintro ⟨u,hu,hv⟩
    have h₁ := Path.map (D := seq C D) hu Sum.inl (fun a => some (.inl a))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have h₂ := Path.map (D := seq C D) hv Sum.inr (fun a => some (.inr a))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    exact (Path.tail (C := seq C D) none h₁ trivial).trans h₂

def repeatable (C : Chart) : Chart where
  Q := Option C.Q
  A := C.A ⊕ Bool
  start := none
  stop := none
  src := fun
    | .inl a => some (C.src a)
    | .inr false => none
    | .inr true => some C.stop
  dst := fun
    | .inl a => some (C.dst a)
    | .inr false => some C.start
    | .inr true => none
  act := fun
    | .inl a => C.act a
    | .inr _ => .skip

theorem run_repeatable : Run (repeatable C) s t ↔ ReflTransGen (Run C) s t := by
  constructor
  · intro h
    let I : Option C.Q → Store → Prop := fun
      | none,w => ReflTransGen (Run C) s w
      | some q,w => ∃ u, ReflTransGen (Run C) s u ∧ Path C C.start u q w
    apply Path.invariant (C := repeatable C) I h (ReflTransGen.refl)
    rintro (a|_|_) w hw ha
    · obtain ⟨u,hu,h'⟩ := hw
      exact ⟨u,hu,.tail a h' ha⟩
    · exact ⟨_,hw,.refl ..⟩
    · obtain ⟨u,hu,h'⟩ := hw
      exact ReflTransGen.tail hu h'
  · intro h
    induction h with
    | refl => exact Path.refl ..
    | tail _ ha ih =>
      have he := Path.map (D := repeatable C) ha some Sum.inl
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      have hi := Path.tail (C := repeatable C) (.inr false) ih trivial
      exact Path.tail (C := repeatable C) (.inr true) (hi.trans he) trivial

end Score

end Attainable
end
