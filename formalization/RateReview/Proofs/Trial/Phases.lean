module

public import RateReview.Proofs.Trial.Stages

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

variable {v : ℕ → Stage} {l t m k : ℕ} {q : ℕ → ℕ} {f : ℕ → Move}


def Plain (v : ℕ → Stage) (l T : ℕ) :=
  ∀ t, l < t → v t = .pause ∨ v t = .spend ∨ v t = .charge ∧ t < T

structure Track (v : ℕ → Stage) (l k : ℕ) (r : ℕ → ℕ) : Prop where
  after : l < r 0
  strict : StrictMono r
  quiet : ∀ t, l < t → t < r 0 → v t = .pause
  start : v (r 0) = .beginScore
  load : ∀ i, i < k → v (r (i+1)) = .plus
  between : ∀ i, i ≤ k → ∀ t, r i < t → t < r (i+1) → v t = .pause
  search : ∀ t, r (k+1) ≤ t → v t = .search

namespace Stages
variable (h : Stages v l f q)
include h

theorem whereAt (ht : q 0 ≤ t) :
    ∃ i, q i ≤ t ∧ t < q (i+1) ∧ (v t = immediate (f i) ∨ v t = later (f i)) := by
  have hex : ∃ i, t < q (i+1) := ⟨t,h.advance.id_le (t+1)⟩
  let i := Nat.find hex
  have hu : t < q (i+1) := Nat.find_spec hex
  have hl : q i ≤ t := by
    cases he : i with
    | zero => exact ht
    | succ j => exact not_lt.mp (Nat.find_min hex (by change j < i; omega))
  refine ⟨i,hl,hu,?_⟩
  rcases hl.eq_or_lt with he|hl
  · exact .inl (he ▸ h.atTime i)
  exact .inr (h.waits _ _ hl hu)

theorem endless (hf : ∀ i, f i = .reserve) (ht : q 0 ≤ t) : v t = .charge := by
  obtain ⟨i,_,_,he⟩ := h.whereAt ht
  rw [hf] at he
  exact he.elim id id

theorem constant (hf : ∀ i, basic (f i)) : Plain v l 0 := by
  intro t ht
  left
  rcases lt_or_ge t (q 0) with hi|hi
  · exact h.initial _ ht hi
  obtain ⟨i,_,_,he⟩ := h.whereAt hi
  rcases hf i with hh|hh|⟨b,hh⟩|hh <;> rw [hh] at he <;> exact he.elim id id

theorem choices {a : Move} (ha : a = .reserve ∨ a = .count)
    (hf : f = Choice.choices a m) : Plain v l (q m) := by
  intro t ht
  rcases lt_or_ge t (q 0) with hi|hi
  · exact .inl (h.initial _ ht hi)
  obtain ⟨i,_,hu,he⟩ := h.whereAt hi
  simp only [hf,Choice.choices] at he
  split at he
  · next hl =>
    have ht' := hu.trans_le (h.advance.monotone hl)
    rcases ha with rfl|rfl
    · exact .inr (.inr ⟨he.elim id id,ht'⟩)
    rcases he with he|he
    · exact .inr (.inl he)
    exact .inl he
  exact .inl (he.elim id id)

theorem count (he : v t = .spend) : ∃ i, q i = t ∧ f i = .count := by
  have hh : q 0 ≤ t := by
    by_contra! ht
    rcases lt_trichotomy t l with hi|rfl|hi
    · rw [h.read _ hi] at he; contradiction
    · rw [h.stop] at he; contradiction
    rw [h.initial _ hi ht] at he; contradiction
  obtain ⟨i,hl,hu,_⟩ := h.whereAt hh
  rcases hl.eq_or_lt with rfl|hi
  · rw [h.atTime] at he
    exact ⟨i,rfl,by cases h' : f i <;> simp [h',immediate] at he ⊢⟩
  rw [h.waits _ _ hi hu] at he
  cases h' : f i <;> rw [h'] at he <;> contradiction

theorem watching (hf : f = watchword m k) : Track v l k (fun i => q (m+i)) := by
  refine ⟨h.after.trans_le (h.advance.monotone (Nat.zero_le _)),fun _ _ hi =>
    h.advance (Nat.add_lt_add_left hi _),?_,?_,?_,?_,?_⟩
  · intro t ht hi
    rcases lt_or_ge t (q 0) with hh|hh
    · exact h.initial _ ht hh
    obtain ⟨i,hl,_,he⟩ := h.whereAt hh
    have hm : i < m := h.advance.lt_iff_lt.mp (hl.trans_lt hi)
    rw [hf,watchword,ite_eq_left hm] at he
    exact he.elim id id
  · rw [Nat.add_zero,h.atTime,hf]
    simp [watchword,immediate]
  · intro i hi
    rw [h.atTime,hf,watchword,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)]
    rfl
  · intro i hi t ha hb
    rw [h.waits _ _ ha hb,hf,watchword,ite_eq_right (by omega)]
    split
    · rfl
    rw [ite_eq_left (by omega)]; rfl
  intro t ht
  obtain ⟨i,_,hu,he⟩ := h.whereAt ((h.advance.monotone (Nat.zero_le _)).trans ht)
  have := h.advance.lt_iff_lt.mp (ht.trans_lt hu)
  rw [hf,watchword,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)] at he
  exact he.elim id id

theorem spend {τ b} (hf : SafeMode τ b f) :
    ∃ T, ∀ i, v i = .spend → i < T ∧ b = .someFinite := by
  cases hf with
  | basic hh =>
    refine ⟨0,fun i hi => ?_⟩
    obtain ⟨r,_,hr⟩ := h.count hi
    have := hh r
    simp [hr,basic] at this
  | charge m =>
    refine ⟨0,fun i hi => ?_⟩
    obtain ⟨r,_,hr⟩ := h.count hi
    unfold Choice.choices at hr; split at hr <;> contradiction
  | spend m hh =>
    refine ⟨q m,fun i hi => ?_⟩
    obtain ⟨r,rfl,hr⟩ := h.count hi
    exact ⟨h.advance (by by_contra! hn; simp [Choice.choices,hn] at hr),hh⟩
  | score m k _ _ =>
    refine ⟨0,fun i hi => ?_⟩
    obtain ⟨r,_,hr⟩ := h.count hi
    unfold watchword at hr; split_ifs at hr
end Stages

end Trial

end Attainable
end
