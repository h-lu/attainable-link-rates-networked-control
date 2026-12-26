module

public import RateReview.Proofs.Storage.Sweep

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Storage
open Design Effective Signal Score

variable {I A : Type} [Fintype I] {n : ℕ}
variable (D : Machine I A (1/4))

open scoped Topology

theorem charge_ends {d : ℝ} (hd : 0 < d) {x : ℕ → ℝ}
    (hu : ∀ i, x i ≤ 7-d) : ¬∀ i, x (i+1) = x i/2 + 7/2 := by
  intro h
  have he (i : ℕ) : 7 - x i = (1/2:ℝ)^i * (7-x 0) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,h]; linarith
  have hh : Tendsto (fun i : ℕ => (1/2:ℝ)^i * (7-x 0)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_const (7-x 0)
  obtain ⟨i,hi⟩ := (hh.eventually (gt_mem_nhds hd)).exists
  change (1/2:ℝ)^i * (7-x 0) < d at hi
  linarith [hu i,he i]

theorem attempt_sound {d : ℝ} {u : ℕ → Option (Option A)}
    (hi : u 0 = none) (hu : ∀ i, u (i+1) ≠ none)
    (hd : 0 < d) (h : (attempt D).Pass n u d) : Halts n := by
  by_contra hn
  let x := (attempt D).high n u (fun _ => false)
  have hw (i : ℕ) (l) (hl : data (x (i+1)) = shifted D n l) :
      ∃ a, u (i+1) = some (some a) := by
    have hx : x (i+1+1) none ≤ 7-d := h _ _
    change Step.high n (x (i+1)) (attempt D (u (i+1)) false) none ≤ 7-d at hx
    rcases hc : u (i+1) with _|_|a
    · exact False.elim (hu i hc)
    · rw [hc,attempt,Step.high_read,hl] at hx
      simp only [pair] at hx
      exact False.elim (hn ((negative_iff D n).mp ⟨l,by linarith⟩))
    · exact ⟨a,rfl⟩
  have ha (i : ℕ) : ∃ l, data (x (i+1)) = shifted D n l := by
    induction i with
    | zero =>
      refine ⟨[],?_⟩
      simp only [x,Program.high,hi,attempt,biased_start,data_pair]
    | succ i ih =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨a,hc⟩ := hw i l hl
      refine ⟨l++[a],?_⟩
      change data (Step.high n (x (i+1)) (attempt D (u (i+1)) false)) = _
      rw [hc,attempt,ite_eq_right (by decide),Step.high_centered,data_pair,hl]
      exact funext (shifted_apply D n l a)
  apply charge_ends (x := fun i => (attempt D).high n u (fun _ => true) (i+1) none)
    hd (h (fun _ => true))
  intro i
  obtain ⟨l,hl⟩ := ha i
  obtain ⟨a,hc⟩ := hw i l hl
  rw [Program.high,hc,attempt,ite_eq_left rfl,Step.high_charge]
  rfl

theorem witness_bound (l : List A) (f : ℕ → Bool) (i) (hi : i ≤ l.length) :
    data ((attempt D).high n (witness l) f (i+1)) ≤ shifted D n (l.take i) ∧
    (attempt D).high n (witness l) f (i+1) none ≤ 7 - (1/2:ℝ)^i := by
  induction i with
  | zero =>
    rw [Program.high,witness,attempt,biased_start,data_pair]
    exact ⟨le_rfl,by norm_num [pair]⟩
  | succ i ih =>
    obtain ⟨hx,hz⟩ := ih (by omega)
    rw [Program.high,witness,List.getElem?_eq_getElem hi,attempt]
    split
    · rw [Step.high_charge,data_pair]
      refine ⟨shifted_nonneg D n _,?_⟩
      rw [pow_succ]
      simp only [pair]
      linarith
    · rw [Step.high_centered,data_pair,List.take_succ_eq_append_getElem hi]
      refine ⟨fun j => ?_,?_⟩
      · rw [← shifted_apply]
        exact add_le_add_left ((forward D _ _).monotone (fun j => sub_le_sub (hx j) le_rfl)) _
      · simp only [pair]
        linarith [pow_le_one₀ (n := i+1) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]

theorem attempt_complete (h : Halts n) :
    ∃ l d, 0 < d ∧ d ≤ 1 ∧ (attempt D).Pass n (witness l) d := by
  obtain ⟨l,hl⟩ := (negative_iff D _).mpr h
  let a := ((threshold D).val n : ℝ)
  let b := (negative D).act (shifted D n l)
  have ha : 0 < a := threshold_pos ..
  have hb : 0 < a-b := sub_pos.mpr hl
  let d := min ((1/2:ℝ)^l.length) (min a (a-b))
  have hd : d ≤ (1/2:ℝ)^l.length := min_le_left ..
  have hd' : d ≤ min a (a-b) := min_le_right ..
  refine ⟨l,d,lt_min (by positivity) (lt_min ha hb),hd.trans
    (pow_le_one₀ (by norm_num) (by norm_num)),fun f t => ?_⟩
  by_cases ht : t ≤ l.length
  · exact (witness_bound D l f _ ht).2.trans (sub_le_sub_left
      (hd.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht)) _)
  obtain _|t := t
  · omega
  rw [Program.high,witness,List.getElem?_eq_none (by omega),attempt,Step.high_read]
  simp only [pair]
  rcases (show l.length ≤ t from by omega).eq_or_lt with h|h
  · subst t
    have hw := (witness_bound D (n := n) l f _ le_rfl).1
    rw [List.take_length] at hw
    have hb' : d ≤ a-b := hd'.trans (min_le_right ..)
    unfold a b at hb'
    linarith [(negative D).monotone hw]
  · obtain _|t := t
    · omega
    rw [Program.high,witness,List.getElem?_eq_none (by omega),attempt,Step.high_read,data_pair]
    have h₀ : (negative D).act 0 = 0 := by simp [Row.act,dot]
    have ha' : d ≤ a := hd'.trans (min_le_left ..)
    unfold a at ha'
    linarith

end Storage

end Attainable
end
