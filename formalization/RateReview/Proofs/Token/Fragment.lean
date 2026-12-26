module

public import RateReview.Proofs.Token.Position

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Token
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}
    {T : ℕ × List ℕ → Prop} {X : Kind}

variable {A : Type} {p : A → Symbol} {u : ℕ → Option A} {v : ℕ → A}
    {w : Trace} {e d : Bool} {δ : ℝ}

variable {z : ℕ → ℕ → ℕ} {s : ℕ}

open Rhythm
variable {c : ℕ → ℝ} {i' : Fin 2}

def tiled (n : ℕ) (x : ℕ → ℕ) : Tape 2 := fun t => showAt (some (tile n (Ternary.word x) t))

theorem aligned (n x i b m) :
    blockCost (charge (tiled n x) i) ((n+2)*b) ((n+2)*m) =
      ((n:ℝ)+2)*(m+direction i (Ternary.total (Ternary.word x) b m))/2 := by
  have hh (j r) (hr : r < n+2) : charge (tiled n x) i (0+(n+2)*j+r) =
      weighted i (Ternary.word x j) := by
    rw [charge,tiled,zero_add,tile_eq _ _ _ hr]; rfl
  simpa using repeated hh b m

theorem nonnegative (hc : ∀ i, 0 ≤ c i) (a l) : 0 ≤ blockCost c a l :=
  Finset.sum_nonneg fun _ _ => hc _

theorem cover (hc : ∀ i, 0 ≤ c i) (ha : b ≤ a) (hl : a+l ≤ b+m) :
    blockCost c a l ≤ blockCost c b m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show r+l ≤ m by omega)
  rw [blockCost_add _ _ (r+l),blockCost_add c b r]
  linarith [nonnegative hc b r,nonnegative hc (b+(r+l)) i]

theorem tile_bound (n x i a l k) :
    blockCost (charge (tiled n x) i) a l ≤
      l*(1/2+tolerance (k+1)) + ↑((n+2)*(Ternary.reserve x k+2) : ℕ) := by
  let q := n+2
  let b := a/q
  let m := l/q+2
  have hd := Nat.div_add_mod a q
  change q*b + a%q = a at hd
  have he := Nat.div_add_mod l q
  have hr := Nat.mod_lt a (by omega : 0 < q)
  have hs := Nat.mod_lt l (by omega : 0 < q)
  have hw : q*m = q*(l/q)+q*2 := Nat.mul_add ..
  have hh : blockCost (charge (tiled n x) i) a l ≤
      blockCost (charge (tiled n x) i) ((n+2)*b) ((n+2)*m) :=
    cover (fun _ => (cost_unit ..).1) (by change q*b ≤ a; omega)
      (by change a+l ≤ q*b+q*m; omega)
  have hl : ((n:ℝ)+2)*m ≤ l+2*((n:ℝ)+2) := by
    exact_mod_cast (show (n+2)*m ≤ l+2*(n+2) by change q*m ≤ l+2*q; omega)
  apply hh.trans
  rw [aligned,Slow.tol_half]
  push_cast
  have ht : tolerance k ≤ 1 := by simpa [tolerance] using Slow.tol_down (Nat.zero_le k)
  have hu : direction i (Ternary.total (Ternary.word x) b m) ≤
      m*tolerance k+Ternary.reserve x k := by
    unfold direction
    split
    · exact (le_abs_self _).trans (Ternary.upper x k b m)
    exact (neg_le_abs _).trans (Ternary.upper x k b m)
  have hq : (0:ℝ) ≤ n+2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hu hq,mul_le_mul_of_nonneg_left ht hq,
    mul_le_mul_of_nonneg_right hl (tolerance_pos k).le,
    mul_nonneg hq (Nat.cast_nonneg (α := ℝ) (Ternary.reserve x k))]

theorem within (h : a+l ≤ width n s) (z) (i) :
    blockCost (charge (bill (write n z)) i) (startAt n s+a) l =
      blockCost (charge (tiled n (z s)) i) a l := by
  apply block_eq
  intro j hj
  simp only [bill,charge,Function.comp_apply,Nat.add_assoc,inside (by omega : a+j < width n s),tiled]

def fee (n q : ℕ) := (n+2)*(q+2)+1

theorem fragment (z) (i) (hq : Ternary.reserve (z s) k ≤ q)
    (ha : startAt n s ≤ a) (hu : a+l ≤ startAt n (s+1)) :
    blockCost (charge (bill (write n z)) i) a l ≤ l*(1/2+tolerance (k+1)) + fee n q := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [start_next] at hu
  have hh : ((n+2)*(Ternary.reserve (z s) k+2):ℕ) + 1 ≤ fee n q := by
    unfold fee; gcongr
  by_cases he : j+l ≤ width n s
  · rw [within he]
    exact (tile_bound ..).trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))
  cases l with
  | zero => simp
  | succ b =>
  rw [blockCost_add,within (by omega : j+b ≤ width n s)]
  have hh' := (Nat.cast_le (α := ℝ)).mpr hh
  simp only [Nat.cast_add,Nat.cast_one] at hh' ⊢
  have h₁ := charge_le (bill (write n z)) i (startAt n s+j+b) 1
  rw [Nat.cast_one] at h₁
  linarith [tile_bound n (z s) i j b k,tolerance_pos (k+1)]

end Token

end Attainable
end
