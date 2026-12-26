module

public import RateReview.Proofs.Speed.Words

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

open Turing TM2


variable {d : ℕ} {h : ℚ} {K : Set (Vec d)}
open scoped Topology

theorem scale_exists {r : ℝ} (h : 0 < r) (hu : r ≤ 1) :
    ∃ m, 3*tolerance m < r ∧ r ≤ 6*tolerance m := by
  obtain ⟨i,hi⟩ := (tolerance_zero.eventually (gt_mem_nhds (show 0 < r/3 by positivity))).exists
  have he : ∃ m, 3*tolerance m < r := ⟨i,by linarith⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases hn : Nat.find he with
  | zero => norm_num [tolerance]; linarith
  | succ m =>
    have := Nat.find_min he (by omega : m < Nat.find he)
    rw [Slow.tol_half]; linarith

structure Detector (h : ℚ) (K : Set (Vec d)) where
  I : Type
  A : Type
  [fin : Fintype I]
  [alphabet : Fintype A]
  meter : Meter I A
  name : RatVec d → ℕ
  bill : RatVec d → ℕ
  c_name : Computable name
  c_bill : Computable bill
  accepts : ∀ a, point a ∈ box d h → point a ∈ K → ∀ t, meter.SafeFor (name a) t
  covers : ∀ a, point a ∈ box d h → Metric.infDist (point a) K ≤ 1 →
    ∀ t, meter.SafeFor (name a) t → t * Metric.infDist (point a) K ≤ (bill a : ℝ)

attribute [instance] Detector.fin Detector.alphabet

def Computes (D : Device) (p : Polynomial ℕ) (l : List Letter) (r : ℕ → ℚ) :=
  ∀ m, ∃ t ≤ p.eval (l.length+m),
    D.run (l++List.replicate m none) t = some (D.last (rationalWord (r m)))

theorem refute {D : Device} {p l r} {x : ℝ} (h : Computes D p l r)
    (he : ∀ m, |(r m : ℝ) - x| ≤ tolerance m) {m} (hm : 3*tolerance m < x) :
    ∃ t ≤ D.time l.length m (p.eval (l.length+m)), D.reader.Solves (D.code l) t := by
  have hy : yes (r m) m := enough (by
    linarith [(abs_le.mp (he m)).1,le_abs_self (r m : ℝ)])
  obtain ⟨t,ht,hr⟩ := h m
  rw [def_word] at hr
  exact D.witness hy.1 hy.2 hr ht

theorem detector (hs : FastDistance h K) : Nonempty (Detector h K) := by
  obtain ⟨_,f,⟨M,hf⟩,he⟩ := hs
  let D : Device := ⟨M.tm,M.inputAlphabet,M.outputAlphabet,hf⟩
  let q (a : RatVec d) (ha : point a ∈ box d h) (m) : Query d h :=
    ⟨(fun i => rat (a i),m),ha⟩
  have hc (a) (ha : point a ∈ box d h) : Computes D M.time (input a) (f ∘ q a ha) := by
    intro m
    have hq := M.outputsFun (q a ha m)
    refine ⟨hq.steps,?_,hq.evals_in_steps⟩
    simpa only [q,queryWord,input,List.length_append,List.length_replicate] using hq.steps_le_m
  have hx (a) (ha : point a ∈ box d h) (m) :
      |((f ∘ q a ha) m : ℝ) - Metric.infDist (point a) K| ≤ tolerance m := he (q a ha m)
  obtain ⟨F,hF,hB⟩ := D.allowance M.time
  obtain ⟨W,hW⟩ := D.reader.meter
  refine ⟨⟨_,_,W,fun a => D.code (input a),fun a => 6 * F (input a).length,
    D.pr_code.to_comp.comp c_input,?_,?_,?_⟩⟩
  · exact (Primrec.nat_mul.comp (.const 6) hF).to_comp.comp
      (Primrec.list_length.to_comp.comp c_input)
  · intro a ha hk t
    apply (hW _ _).mpr
    intro s _
    apply (D.invalid (hc a ha)).mpr _ s
    intro m hy
    have hh := hx a ha m
    rw [Metric.infDist_zero_of_mem hk,sub_zero] at hh
    exact (detects hy).not_ge hh
  intro a ha hu t ht
  rcases Metric.infDist_nonneg (s := K) (x := point a) |>.eq_or_lt with hh|hh
  · rw [← hh,mul_zero]; exact Nat.cast_nonneg _
  obtain ⟨m,hm,hm'⟩ := scale_exists hh hu
  obtain ⟨s,hs,hs'⟩ := refute (hc a ha) (hx a ha) hm
  have hl := (lt_of_not_ge fun h => (hW _ _).mp ht s h hs').le.trans hs
  apply (mul_le_mul (Nat.cast_le.mpr hl) hm' hh.le (Nat.cast_nonneg _)).trans
  push_cast
  linarith [hB (input a).length m]

end Speed

end Attainable
end
