module

public import RateReview.Proofs.Grid.Product

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Grid
open Effective Score


def regs (k : ℕ) : Screen Store where
  X := Fin k → Bool
  blank _ := false
  init := 0
  render s i j := decide (i < s j)
  start _ _ := by funext j; simp

def known (k : ℕ) : Option ℕ → Prop
  | none => True
  | some i => i < k

def atBit {k : ℕ} (x : Fin k → Bool) : Option ℕ → Bool
  | none => false
  | some i => if h : i < k then x ⟨i,h⟩ else false

variable {a b : Option ℕ} {k : ℕ}

theorem blank_bit (k : ℕ) (a : Option ℕ) : atBit (k := k) (regs k).blank a = false := by
  cases a <;> simp [atBit,regs]

theorem here_bit (ha : known k a) (s : Store) (i) :
    atBit (k := k) ((regs k).view s i).here a = true ↔ i < val s a := by
  cases a with
  | none => simp [atBit,val]
  | some j =>
    change j < k at ha
    simp [atBit,Screen.view,window,regs,ha,val]

def before (w : View (Fin k → Bool)) (a : Option ℕ) := w.first || atBit w.left a

theorem before_bit (ha : known k a) (s : Store) (i) :
    before (k := k) ((regs k).view s i) a = true ↔ i ≤ val s a := by
  cases i with
  | zero => simp [before,Screen.view,window]
  | succ i => exact here_bit ha s i

theorem test_lt (ha : known k a) (hb : known k b) :
    (regs k).Tests (fun s => val s a < val s b) := by
  refine ⟨fun w => before (k := k) w a = true → atBit w.here b = true,?_,?_⟩
  · simp only [before,solid,blank_bit,Bool.false_or,Bool.false_eq_true,false_implies]
  intro s
  simp only [before_bit ha,here_bit hb]
  exact ⟨fun h _ hi => hi.trans_lt h,fun h => h _ le_rfl⟩

theorem test_eq (ha : known k a) (hb : known k b) :
    (regs k).Tests (fun s => val s a = val s b) := by
  refine ⟨fun w => atBit (k := k) w.here a = true ↔ atBit w.here b = true,?_,?_⟩
  · simp only [solid,blank_bit]
  intro s
  simp only [here_bit ha,here_bit hb]
  constructor
  · intro h; simp [h]
  · intro h
    have := h (val s a)
    have := h (val s b)
    omega

def order (x y : ℕ) : Ordering := if x = y then .eq else if x < y then .lt else .gt

theorem test_order (ha : known k a) (hb : known k b) (o : Ordering) :
    (regs k).Tests (fun s => order (val s a) (val s b) = o) := by
  cases o
  · apply (test_lt ha hb).iff; intro s; unfold order; split_ifs <;> simp_all
  · apply (test_eq ha hb).iff; intro s; unfold order; split_ifs <;> simp_all
  apply (test_lt hb ha).iff
  intro s; unfold order; split_ifs <;> simp_all <;> omega

theorem ordered (x y : ℕ) : order x y = .eq ↔ x = y := by
  unfold order
  split_ifs <;> simp_all

theorem write (j : ℕ) (ha : known k a) (inc : Bool) :
    (regs k).Writes (fun _ => True) (fun s => Counter.assign s j a inc) := by
  let f (w : View (Fin k → Bool)) (i : Fin k) : Bool :=
    if i.val = j then if inc then before w a else atBit w.here a else w.here i
  refine ⟨f,?_,fun s _ i => ?_⟩
  · funext m
    simp only [f,before,solid,blank_bit,Bool.false_or,ite_self]
    split <;> rfl
  funext m
  change f _ m = decide (i < Counter.assign s j a inc m)
  unfold f Counter.assign
  by_cases h : m.val = j
  · rw [ite_eq_left h,h,Function.update_self]
    apply Bool.eq_iff_iff.mpr
    cases inc <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      here_bit ha,before_bit ha,decide_eq_true_eq,Bool.toNat_false,Bool.toNat_true] <;> omega
  · rw [ite_eq_right h,Function.update_of_ne h]
    rfl

end Grid

end Attainable
end
