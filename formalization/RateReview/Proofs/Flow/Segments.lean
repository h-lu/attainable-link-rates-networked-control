module

public import RateReview.Proofs.Flow.Decide

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Flow
open Effective QE


variable {g : TestGraph} {b : List Fraction}

variable {w : ℕ → Arc g} {S : Set (Arc g)} {L : ℕ}

def within (w : ℕ → Arc g) (S : Set (Arc g)) (k n : ℕ) : Prop :=
  ∀ i < n, w (k+i) ∈ S

def hits (w : ℕ → Arc g) (S : Set (Arc g)) (L : ℕ) : Prop :=
  ∀ a ∈ S, ∀ k, within w S k L → ∃ i < L, w (k+i) = a

def frequent (w : ℕ → Arc g) (S : Set (Arc g)) : Prop := ∀ n, ∃ k, within w S k n

theorem minimal_segments (w : ℕ → Arc g) :
    ∃ S L, frequent w S ∧ 0 < L ∧ hits w S L := by
  let A := {S | frequent w S}
  have hA : A.Nonempty := ⟨univ,fun _ => ⟨0,fun _ _ => trivial⟩⟩
  obtain ⟨S,hf,hmin⟩ := (Set.toFinite A).exists_minimal hA
  have he : ∀ᶠ n : ℕ in atTop, hits w S n := by
    unfold hits
    apply eventually_all.mpr
    intro a
    by_cases ha : a ∈ S
    · have h : ¬ frequent w (S \ {a}) := fun h =>
        (hmin h sdiff_subset ha).2 rfl
      unfold frequent at h
      push Not at h
      obtain ⟨m,hm⟩ := h
      filter_upwards [eventually_ge_atTop m] with n hn _ k hk
      by_contra! h'
      exact hm k fun i hi => ⟨hk i (hi.trans_le hn),h' i (hi.trans_le hn)⟩
    exact Eventually.of_forall fun _ ha' => (ha ha').elim
  obtain ⟨L,hp,h⟩ := ((eventually_gt_atTop 0).and he).exists
  exact ⟨S,L,hf,hp,h⟩

theorem interval_via (hw : Walk g w) {k j : ℕ} (h : k ≤ j)
    (hs : ∀ i, k ≤ i → i < j → w i ∈ S) :
    Via g (· ∈ S) (endpoints g (w k)).1 (endpoints g (w j)).1 := by
  induction j, h using Nat.le_induction with
  | base => exact .refl
  | succ j hj ih =>
    rw [← hw.2 j]
    exact (ih (fun i hi h' => hs _ hi (by omega))).trans
      (via_arc (a := w j) (hs j hj (by omega)))

theorem support_of_segment (hw : Walk g w) (hf : frequent w S) (hL : 0 < L)
    (hh : hits w S L) : supported g (· ∈ S) := by
  obtain ⟨k,hk⟩ := hf (L+L)
  refine ⟨⟨_,hw.1,w k,by simpa using hk 0 (by omega),
    interval_via (S := univ) hw (Nat.zero_le _) (fun _ _ _ => trivial)⟩,?_⟩
  intro a b ha hb
  obtain ⟨i,hi,rfl⟩ := hh a ha k (fun i hi => hk i (by omega))
  obtain ⟨j,hj,rfl⟩ := hh b hb (k+L) (fun j hj => by
    rw [Nat.add_assoc]; exact hk _ (by omega))
  rw [hw.2]
  apply interval_via hw (by omega)
  intro t ht ht'
  simpa only [Nat.add_sub_of_le (by omega : k ≤ t)] using hk (t-k) (by omega)

def hit (a : Arc g) (w : ℕ → Arc g) (t : ℕ) : ℝ := if w t = a then 1 else 0

theorem hit_nonneg (a : Arc g) (w : ℕ → Arc g) (t : ℕ) : 0 ≤ hit a w t := by
  unfold hit; split <;> norm_num

theorem hit_le (a : Arc g) (w : ℕ → Arc g) (t : ℕ) : hit a w t ≤ 1 := by
  unfold hit; split <;> norm_num

theorem visits (hh : hits w S L) {a : Arc g} (ha : a ∈ S) (k n : ℕ)
    (hs : within w S k (n*L)) : (n:ℝ) ≤ blockCost (hit a w) k (n*L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at hs ⊢
    rw [blockCost_add,Nat.cast_succ]
    refine add_le_add (ih fun i hi => hs i (by omega)) ?_
    obtain ⟨i,hi,he⟩ := hh a ha (k+n*L) fun i hi => by
      rw [Nat.add_assoc]; exact hs _ (by omega)
    exact le_trans (show (1:ℝ) ≤ hit a w (k+n*L+i) by simp [hit,he])
      (Finset.single_le_sum (f := fun t => hit a w (k+n*L+t))
        (fun _ _ => hit_nonneg _ _ _) (Finset.mem_range.mpr hi))

theorem visits_pos (hL : 0 < L) (hh : hits w S L) {a : Arc g} (ha : a ∈ S)
    (k n : ℕ) (hn : 0 < n) (hs : within w S k (n*L)) :
    1 / (L:ℝ) ≤ average (hit a w) k (n*L) := by
  rw [average,le_div_iff₀ (by positivity),Nat.cast_mul,
    show (1 : ℝ) / L * (n*L) = n by field_simp]
  exact visits hh ha k n hs

theorem visits_zero {a : Arc g} (ha : a ∉ S) (k n : ℕ) (hs : within w S k n) :
    average (hit a w) k n = 0 := by
  have h : blockCost (hit a w) k n = 0 := Finset.sum_eq_zero fun i hi => by
    have he : w (k+i) ≠ a := fun he => ha (he ▸ hs i (Finset.mem_range.mp hi))
    simp [hit,he]
  rw [average,h,zero_div]

end Flow

end Attainable
end
