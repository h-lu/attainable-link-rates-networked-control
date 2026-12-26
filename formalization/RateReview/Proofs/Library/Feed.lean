module

public import RateReview.Proofs.Probe.Recovery
public import RateReview.Proofs.Wire.Direct

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Library
open Effective Grid Wire Automata Design Signal


variable {X Y V W T α β : Type}

structure Feed (X V : Type) where
  word : ℕ → X
  view : ℕ → ℕ → V

namespace Feed

variable (F : Feed X V)

def Computed : Prop := Regular F.word ∧ Regular (fun z : ℕ × ℕ => F.view z.1 z.2)

def Bounded : Prop := PeriodicTail (fun t => (F.word t,F.view t)) ∧
  ∃ m : ℕ, ∀ t i, F.view t (min i m) = F.view t i

end Feed

structure Reader (X V T α : Type) where
  init : T
  mark : X → T → α → Bool
  change : X → T → α → V → T

namespace Reader

variable (R : Reader X V T α) (F : Feed X V)

def step (t : ℕ) (s : ℕ × T) (a : α) : ℕ × T :=
  let j := Probe.update t s.1 (R.mark (F.word t) s.2 a)
  (j,R.change (F.word t) s.2 a (F.view t j))

def run (l : List α) : ℕ × T :=
  (l.foldl (fun s a => (s.1+1,R.step F s.1 s.2 a)) ((0:ℕ),0,R.init)).2

@[simp] theorem run_nil : R.run F [] = (0,R.init) := rfl

theorem run_add (l : List α) (a : α) :
    R.run F (l++[a]) = R.step F l.length (R.run F l) a := by
  let δ (s : ℕ × ℕ × T) (b : α) := (s.1+1,R.step F s.1 s.2 b)
  have he : (l.foldl δ (0,0,R.init)).1 = l.length := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l b ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      simp only [List.length_append,List.length_singleton]
      exact congrArg Nat.succ ih
  unfold run
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact congrArg (fun t => R.step F t _ a) he

def state (r : ℕ → α) (t : ℕ) := R.run F (initial r t)

theorem state_succ (r : ℕ → α) (t : ℕ) :
    R.state F r (t+1) = R.step F t (R.state F r t) (r t) := by
  rw [state,initial_succ,run_add,length_initial]; rfl

def read (d : β → α) (out : T → ℕ) (l : List β) : ℕ :=
  out (R.run F (l.map d)).2

end Reader

theorem c_run [Primcodable α] [Primcodable T] (d : α) (r : List α → T)
    (f : ℕ × T × α → T) (hf : Computable f)
    (h : ∀ l a, r (l++[a]) = f (l.length,r l,a)) : Computable r := by
  let g (l : List α) (z : ℕ × T) := f (z.1,z.2,l.getD z.1 d)
  have hg : Computable₂ g := hf.comp (by fun_prop)
  apply (Computable.nat_rec Primrec.list_length.to_comp (Computable.const (r [])) hg).of_eq
  intro l
  suffices he : ∀ i, i ≤ l.length →
      Nat.rec (r []) (fun k s => g l (k,s)) i = r (l.take i) by
    simpa using he l.length le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    change g l (i,Nat.rec (r []) (fun k s => g l (k,s)) i) = _
    rw [ih (by omega),List.take_succ_eq_append_getElem (by omega),h,
      List.length_take,min_eq_left (by omega)]
    simp [g,List.getD,show i < l.length by omega]

namespace Reader
variable [Fintype X] [Fintype V] [Fintype T] [Fintype α]
    (R : Reader X V T α) {F : Feed X V}

theorem algorithm [Primcodable β] [Primcodable α] (h : F.Computed)
    (d : β → α) (hd : Primrec d) (a₀ : α) (out : T → ℕ) :
    Computable (R.read F d out) := by
  let := finCode X
  let := finCode V
  let := finCode T
  let f (z : ℕ × (ℕ × T) × α) := R.step F z.1 z.2.1 z.2.2
  have hf : Computable f := by
    have hm := (Primrec.dom_finite (fun z : X × T × α => R.mark z.1 z.2.1 z.2.2)).to_comp
    have hc := (Primrec.dom_finite (fun z : X × T × α × V =>
      R.change z.1 z.2.1 z.2.2.1 z.2.2.2)).to_comp
    have hu : Primrec (fun z : ℕ × ℕ × Bool => Probe.update z.1 z.2.1 z.2.2) := by
      unfold Probe.update
      fun_prop
    have hi : Computable fun z : ℕ × (ℕ × T) × α => (f z).1 :=
      hu.to_comp.comp (.pair .fst (.pair (Computable.fst.comp (Computable.fst.comp .snd))
        (hm.comp (.pair (h.1.code.comp .fst)
          (.pair (Computable.snd.comp (Computable.fst.comp .snd)) (Computable.snd.comp .snd))))))
    exact hi.pair (hc.comp (.pair (h.1.code.comp .fst) (.pair (Computable.snd.comp (Computable.fst.comp .snd))
      (.pair (Computable.snd.comp .snd) (h.2.code.comp (.pair .fst hi))))))
  have hr := c_run a₀ (R.run F) f hf (R.run_add F)
  have hh : Primrec (fun l : List β => l.map d) := by fun_prop
  exact (Primrec.dom_finite out).to_comp.comp (Computable.snd.comp
    (hr.comp hh.to_comp))

end Reader

end Library

end Attainable
end
