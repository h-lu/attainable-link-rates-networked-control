module

public import RateReview.Proofs.Ledger.Space

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ledger
open Effective Grid Relay Scroll Rhythm Gauge Speed Offer

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}
    {β h : ℚ} {K : Set (Vec d)} {x y z : Vec d} {ε δ : ℝ}

def Credit (K : Set (Vec d)) (n : ℕ) (y : Vec d) (ε : ℝ) :=
  ∃ z ∈ K, ∀ i, n*z i + ε ≤ y i

theorem Credit.add {c : ℝ} (hc : Convex ℝ K) (hx : Credit K n x ε) (hy : Credit K m y δ)
    (hz : ∀ i, x i + y i ≤ z i) (h : c ≤ ε+δ) :
    Credit K (n+m) z c := by
  obtain ⟨a,ha,ha'⟩ := hx
  obtain ⟨b,hb,hb'⟩ := hy
  by_cases hp : (n:ℝ)+m = 0
  · refine ⟨a,ha,fun i => ?_⟩
    have hn : n = 0 := by exact_mod_cast (show (n:ℝ) = 0 by
      linarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) n])
    have hm : m = 0 := by simpa [hn] using hp
    subst n; subst m
    simpa using h.trans ((add_le_add (by simpa using ha' i : ε ≤ x i)
      (by simpa using hb' i : δ ≤ y i)).trans (hz i))
  have he : (n:ℝ)/((n:ℝ)+m) + (m:ℝ)/((n:ℝ)+m) = 1 := by
    rw [← add_div,div_self hp]
  refine ⟨_,hc ha hb (by positivity) (by positivity) he,fun i => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add]
  rw [mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hp,mul_div_cancel₀ _ hp]
  linarith [ha' i,hb' i,hz i]

theorem Credit.relax (hc : Credit K n x ε) (h : δ ≤ ε) : Credit K n x δ := by
  obtain ⟨a,ha,ha'⟩ := hc
  exact ⟨a,ha,fun i => by linarith [ha' i]⟩

variable {f : Tape d} {B : Amount}

def bill (f : Tape d) (a n : ℕ) : Vec d := fun i => blockCost (charge f i) a n

theorem join {c : ℝ} (hc : Convex ℝ K) (hx : Credit K n (bill f a n) ε)
    (hy : Credit K m (bill f (a+n) m) δ) (h : c ≤ ε+δ) :
    Credit K (n+m) (bill f a (n+m)) c :=
  hx.add hc hy (by intro i; simp only [bill,blockCost_add,le_refl]) h

theorem Credit.at_cap (hc : Credit K n (bill f a n) ε) (hw : Cap f x B)
    (hn : 0 < n) (hk : B k * 2^k ≤ n) :
    ∃ y ∈ K, ∀ i, y i + ε/n ≤ x i + tolerance k*2 := by
  obtain ⟨y,hy,he⟩ := hc
  refine ⟨y,hy,fun i => ?_⟩
  have hp : 0 < (n : ℝ) := by positivity
  have hi := he i
  unfold bill at hi
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  linarith [hw k i a n,pay hk]

theorem enters (hs : Space β K) (hw : Cap f x B)
    (h : ∀ n, Credit K n (bill f 0 n) 0) : x ∈ K := by
  apply floor hs.upper hs.closed
  intro k
  let l := B k*2^k+1
  obtain ⟨y,hy,he⟩ := (h l).at_cap hw (by unfold l; omega) (k := k) (by unfold l; omega)
  exact ⟨y,hy,fun i => by simpa using he i⟩

theorem short (hs : Space β K) (hw : Cap f x B) (hx : x ∉ interior K)
    (hc : Credit K n (bill f a n) (n*ε)) (hk : tolerance k*2 < ε) :
    n ≤ B k * 2^k := by
  by_contra! h
  have hn : 0 < n := by omega
  obtain ⟨y,hy,he⟩ := hc.at_cap hw hn h.le
  apply hx
  apply strict hs.upper hy
  intro i
  have hi := he i
  rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne'] at hi
  linarith

end Ledger

end Attainable
end
