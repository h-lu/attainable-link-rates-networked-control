module

public import RateReview.Proofs.Flow.Tour

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Flow
open Effective QE


variable {g : TestGraph} {b : List Fraction}

variable {p : Plant} {G : ℕ → TestGraph} {w : ℕ → Arc g} {s : Protocol p}

theorem match_avg (h : MatchesWalk s g w) (e : Edge p) (k n : ℕ) :
    average (cost s e) (k+1) n = average (fun i => arcCost g (w i) e.val) k n := by
  unfold average blockCost
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [show k+1+t = k+t+1 by omega,h]

theorem matches_bound (h : MatchesWalk s g w) (hl : Legal p s)
    (hb : LegalPrices p b) (hm : Meets s (prices p b)) : boundedWalk w b := by
  intro i y hy
  let e : Edge p := ⟨i.val,hb.1 ▸ i.isLt⟩
  have he : prices p b e = rat (b.get i) := by
    unfold prices
    exact congrArg (fun a => (rat a : ℝ)) (getD_fin _ _ i)
  have ht := eventually_average_lt (hl.cost_nonneg e) (hl.cost_le e)
    ((hm.2 e).trans_lt (he.trans_lt hy))
  filter_upwards [ht] with n hn k
  exact (match_avg h e k n).symm.trans_le (hn _).le

theorem matches_meets (h : MatchesWalk s g w) (hl : Legal p s) (hb : LegalPrices p b)
    {k n : ℕ} (hn : 0 < n) (hw : ∀ t ≥ k, w (t+n) = w t)
    (havg : ∀ e : Fin b.length, average (fun i => arcCost g (w i) e.val) k n ≤ rat (b.get e)) :
    Meets s (prices p b) := by
  refine ⟨hb.2,fun e => ?_⟩
  have hp : ∀ t ≥ k+1, cost s e (t+n) = cost s e t := by
    rintro (_|t) ht
    · omega
    rw [Nat.succ_add,h,h,hw _ (by omega)]
  rw [periodic_rate (hl.cost_nonneg _) (hl.cost_le _) hn hp,match_avg h]
  let i : Fin b.length := ⟨e.val,by rw [hb.1]; exact e.isLt⟩
  have he : prices p b e = rat (b.get i) :=
    congrArg (fun a => (rat a : ℝ)) (getD_fin _ _ i)
  exact (havg i).trans_eq he.symm

theorem criterion (hp : Valid p) (hG : RepresentsWalks p G)
    (hb : LegalPrices p b) (X : Kind) :
    prices p b ∈ region p .reserve X ↔ ∃ i, Circulation (G i) b := by
  constructor
  · rintro ⟨s,hs,hm,_⟩
    obtain ⟨i,w,hw,h⟩ := hG.2 s hs
    exact ⟨i,circulation_of_walk hw (matches_bound h hs.legal hb hm)⟩
  · rintro ⟨i,hi⟩
    obtain ⟨hg,hs⟩ := hG.1 i
    rw [← hb.1] at hg
    obtain ⟨w,hw,k,n,hn,hp',havg⟩ := periodic_walk hg hi
    obtain ⟨s,hs,hm,hf⟩ := hs w hw
    exact region_finite_subset hp X ⟨s,hs,matches_meets hm hs.legal hb hn hp' havg,
      hf ⟨k,n,hn,hp'⟩⟩

def Enumeration := ∃ G : ℕ × ℕ → TestGraph, Computable G ∧
    ∀ n : ℕ, IndependentPlant (readPlant n) → RepresentsWalks (readPlant n) (fun i => G (n,i))

theorem Enumeration.flow (h : Enumeration) : FlowEnumeration := by
  obtain ⟨G,hG,h⟩ := h
  exact ⟨flow_decidable,G,hG,fun n hp => ⟨h n hp,fun _ => criterion hp.1 (h n hp)⟩⟩

theorem Enumeration.agreement (h : Enumeration) : RationalAgreement := by
  obtain ⟨G,_,h⟩ := h
  intro p hp b hb X Y
  have he := read_encode p
  have h' := h (Encodable.encode p) (by rwa [he])
  rw [he] at h'
  exact (criterion hp.1 h' hb X).trans (criterion hp.1 h' hb Y).symm

end Flow

end Attainable
end
