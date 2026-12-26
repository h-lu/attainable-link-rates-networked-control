module

public import RateReview.Proofs.Cross.Balance

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

def amount (q : Pulse) : ℝ := Rhythm.cost 0 (color q) + Rhythm.cost 1 (color q)

def reserve (i : ℕ) : ℝ := if i ≤ 2 then i/2 else (4-(i:ℝ))/2

def bank : Pulse → ℝ
  | .wait _ => 0
  | .row j _ _ => reserve j.val

theorem nonneg (q) : 0 ≤ bank q := by
  cases q with
  | wait => exact le_rfl
  | row i _ _ =>
    have hi : (i.val:ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 from i.isLt.le)
    rw [bank,reserve]; split <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem row_paid (i : Slot) (x : Token.Symbol) (y : Bill) :
    reserve (i.val+1) ≤ reserve i.val + amount (.row i x y) - 3/2 := by
  rcases lt_or_ge i.val 2 with hi|hi
  · have he : color (.row i x y) = none := by
      rw [color,Frame.Tick.bill,ite_eq_left (show i.val < clk.extra from hi)]; rfl
    rw [amount,he,reserve,reserve,ite_eq_left (by omega),ite_eq_left (by omega)]
    change _ ≤ _ + ((1:ℝ)+1) - _
    push_cast; linarith
  have hs : 1 ≤ amount (.row i x y) := credit_sum _
  rw [reserve,ite_eq_right (by omega),reserve]
  split
  · next hh => rw [show i.val = 2 by omega]; norm_num; linarith
  push_cast; linarith

theorem maintain (hf : Frame.Follows q q') :
    (if row q then (0:ℝ) else 1/2) + bank q' ≤ bank q + amount q - 3/2 := by
  cases q with
  | wait j =>
    have hh : bank q' = 0 := by
      cases q' with
      | wait => rfl
      | row i _ _ =>
        rw [bank,show i.val = 0 from hf.2.1]; norm_num [reserve]
    rw [hh,ite_eq_right (by simp [row])]
    change _ ≤ 0 + ((1:ℝ)+1) - _
    norm_num
  | row i x y =>
    rw [ite_eq_left (by trivial),zero_add,bank]
    apply le_trans _ (row_paid i x y)
    have hi : i.val < 4 := i.isLt
    cases q' with
    | wait =>
      have hu : ((i.val+1:ℕ):ℝ) ≤ 4 := by exact_mod_cast hi
      rw [bank,reserve]; split <;> linarith [Nat.cast_nonneg (α := ℝ) (i.val+1)]
    | row j _ _ =>
      rw [bank]
      rcases hf with h|h
      · rw [h.2.1,h.1]; norm_num [clk,Frame.Clock.span,reserve]
      rw [h.1]

theorem ideal (w : Channel g K U 2 p) (F : Pair g) (q : Pulse) :
    ∑ e : Link g, (Real.logb 2 (size F q e : ℝ) - Duo.budget F.port p (w.link.symm e))
      = amount q - 3/2 := by
  rw [← Finset.sum_subset (Finset.subset_univ {F.port false,F.port true}) (by
    intro e _ he
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
    have ha : e.val ≠ (F.port false).val := fun h => he.1 (Fin.ext h)
    have hb : e.val ≠ (F.port true).val := fun h => he.2 (Fin.ext h)
    change Real.logb 2 (size F q e : ℝ) - (pairPrice _ _ e.val : ℝ) = 0
    simp [size,Duo.ask,he.1,he.2,pairPrice,ha,hb]),Finset.sum_pair F.diff]
  simp only [Duo.price,price,due,Realize.bits]
  change (Rhythm.cost 0 (color q) - 3/4) + (Rhythm.cost 1 (color q) - 3/4) = _
  unfold amount; ring

end Cross

end Attainable
end
