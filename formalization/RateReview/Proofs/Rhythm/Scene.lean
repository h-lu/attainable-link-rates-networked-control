module

public import RateReview.Proofs.Rhythm.Cap

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rhythm
open Effective QE Grid Necessity Reel

variable {d : ℕ} {i : Fin d} {k m t n a : ℕ} {q : RatVec d}

variable {x : Vec d} {f : Tape d} {B : Amount} {X : Kind}

/-- A performance seen on the priced links. An inactive page is allowed
only when no later page is active. -/
structure Scene (f : Tape d) where
  E : ℕ → Prop
  band : ℕ → Band d
  first : ℕ → ℕ
  pos : 0 < first 0
  up : StrictMono first
  prev : ∀ {i k}, E k → i ≤ k → E i
  space : ∀ k, E (k+1) → first k + (band k).2.2 + k + 1 ≤ first (k+1)
  good : ∀ k, E k → Good (band k)
  blind : ∀ t, (E 0 → t < first 0) → f t = none
  read : ∀ k, E k → ∀ t, first k ≤ t → (E (k+1) → t < first (k+1)) →
    f t = front (strip (band k)) (t-first k)

namespace Scene
variable (S : Scene f)

def Window (k a n : ℕ) := S.E k ∧ S.first k ≤ a ∧ (S.E (k+1) → a+n ≤ S.first (k+1))

theorem on_page (h : S.Window k a n) (i : Fin d) :
    blockCost (charge f i) a n = blockCost (price (S.band k) i) (a-S.first k) n := by
  apply block_eq
  intro t ht
  have hh := h.2.1
  rw [charge,S.read k h.1 _ (by omega) (fun he => by have := h.2.2 he; omega),price,
    show a+t-S.first k = a-S.first k+t by omega]

theorem start (hk : S.E k) (h : S.E (k+1) → S.first k+n ≤ S.first (k+1)) (i) :
    n * point (S.band k).1 i ≤ blockCost (charge f i) (S.first k) n := by
  rw [S.on_page ⟨hk,le_rfl,h⟩,Nat.sub_self]
  exact lower_price (S.good k hk) i _

theorem high (hk : S.E k) (i) :
    (S.band k).2.2 * point (S.band k).2.1 i ≤
      blockCost (charge f i) (S.first k) (S.band k).2.2 := by
  rw [S.on_page ⟨hk,le_rfl,fun hh => by have := S.space k hh; omega⟩,Nat.sub_self]
  exact lower_pulse (S.good k hk) i

theorem floor (hc : Cap f x B) (hk : S.E k) (i m) (hm : B m * 2^m ≤ k+1) :
    point (S.band k).1 i ≤ x i + tolerance m*2 := by
  have ht := S.start (n := k+1) hk (fun hh => by have := S.space k hh; omega) i
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.succ_pos k) : (0 : ℝ) < ↑(k+1:ℕ))
  linarith [hc m i (S.first k) (k+1),pay hm]

theorem ceiling (hc : Cap f x B) (hk : S.E k) (i m) (hl : 0 < (S.band k).2.2)
    (hm : B m * 2^m ≤ (S.band k).2.2) :
    point (S.band k).2.1 i ≤ x i + tolerance m*2 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hl : (0:ℝ) < ↑(S.band k).2.2)
  linarith [S.high hk i,hc m i (S.first k) (S.band k).2.2,pay hm]

theorem final_lower (hc : Cap f x B) (hk : S.E k) (hh : ¬ S.E (k+1)) :
    point (S.band k).1 ≤ x :=
  fun i => hc.test (m := S.first k) (fun _ => S.start hk (fun h => (hh h).elim) i)

theorem blank (h : S.E 0 → n ≤ S.first 0) (i : Fin d) : total f n i = n := by
  have he := block_eq (a := 0) (b := 0) (n := n) (f := charge f i) (g := fun _ => 1)
    (fun t ht => by rw [charge,S.blind _ (fun he => by have := h he; omega)]; rfl)
  simpa [total,blockCost] using he

theorem no_blank (hc : Cap f x B) (hi : x i < 1) : S.E 0 := by
  by_contra h
  apply hi.not_ge
  exact hc.test (m := 0) fun n => by rw [mul_one]; exact (S.blank (fun he => (h he).elim) i).ge

end Scene

end Rhythm

end Attainable
end
