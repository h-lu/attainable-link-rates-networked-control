module

public import RateReview.Proofs.Trial.Matrix

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

open Guard Wire

variable {P n j t : ℕ} {R : Prices P} {D : Solver R} {b : Excess} {B : ℝ}
  {S : Style b} {lo : Bool} {z : ℕ → Guard.Call (Cmd D)} {u : ℕ → Cmd D}
  {f : ℕ → Move} {q : ℕ → ℕ} {τ : Attainable.Row} {Y : Kind}


open Transfer
variable {shape goal : Plant → Prop} {c : LogCode}
  (ha : Geometry.Available shape) (hm : ∀ p, Valid p → shape p → goal p)


theorem simpler (p : Plant) (R : Prices P) (S : Style b) (j) :
    price R S true j p = fun e : Edge p => (base S e.val : ℝ) := by
  funext e
  unfold price rates base
  split <;> simp_all

theorem style (hc : 0 < logValue c) : Nonempty (Style (.fixed c)) := by
  rcases lt_or_ge (logValue c) 1 with h|h
  · obtain ⟨r⟩ := exists_rates hc h
    exact ⟨.short r⟩
  exact ⟨.long h⟩

include ha hm
theorem low : Low goal := by
  intro P c hP hc _ τ Y
  obtain ⟨S⟩ := style hc
  obtain ⟨R⟩ := prices_exist hP
  have hh : Funded P true (.fixed c) := fun _ =>
    ⟨_,⟨hc.le,rfl⟩,by simp,by simp⟩
  obtain ⟨p,hp,h⟩ := instance_family ha hm R S hh
  obtain ⟨l,hl⟩ := price_codes 11 (base S) (base_pos S)
  refine ⟨burst_upper _ _ _ _,fun L hL => ?_⟩
  obtain ⟨f,hf,hf'⟩ := hard hL
  let i := number (Contest.target τ Y (.fixed c)) ∘ f
  have hi : Primrec i := (pr_number _).comp hf
  refine ⟨fun n => joint (p (i n)) l,(pr_joint.comp ((hp.comp hi).pair (.const _))).to_comp,
    fun n => ?_⟩
  obtain ⟨hv,hk,hs,hg,he⟩ := h (i n)
  obtain ⟨hl',hb⟩ := hl _ (eleven hg)
  have he' := he τ Y (f n) (fun _ => rfl)
  rw [simpler] at he'
  dsimp only
  rw [joint_burst,joint_input,joint_plant,hb]
  exact ⟨⟨⟨hv,hl'⟩,hk⟩,hs,(hf' n).trans he'.symm⟩

theorem fixed (hP : 2 ≤ P) (hg : gap P ≤ logValue c) : FixedBurstPlant goal P c := by
  have hc := (separation hP).trans_le hg
  obtain ⟨S⟩ := style hc
  obtain ⟨R⟩ := prices_exist hP
  exact common ha hm R S (fun _ => ⟨_,⟨hc.le,rfl⟩,fun _ => hg,by simp⟩)

theorem some_finite (hP : 2 ≤ P) : FiniteBurstPlant goal P := by
  have hh : Funded P false .someFinite := by
    intro T
    refine ⟨max (T:ℝ) 1,⟨by positivity,trivial⟩,
      fun _ => (gap_le_one hP).trans (le_max_right ..),fun _ => ⟨le_max_right ..,le_max_left ..⟩⟩
  obtain ⟨R⟩ := prices_exist hP
  obtain ⟨p,j,a,T,hv,hk,hs,_,hb,_,_,he⟩ := common ha hm R .unknown hh
  refine ⟨p,hv,hk,hs,fun τ Y => ⟨full_upper hv hk _ _ _,fun L hL => ?_⟩⟩
  obtain ⟨g,hg,hg'⟩ := (he τ Y).2 L hL
  obtain ⟨f,hf,hf'⟩ := indexed j hb T
  let r (n) := Encodable.encode (pricePart (f (g n)))
  have hr : Computable r :=
    Primrec.encode.to_comp.comp (pr_pricePart.to_comp.comp (hf.comp hg))
  refine ⟨r,hr,fun n => ?_⟩
  obtain ⟨hn,_,hn'⟩ := hg' n
  obtain ⟨hp,hi,hq⟩ := hf' _ hn
  have hu := hi hv
  have hw := hn'.trans (hq τ Y .someFinite)
  unfold Input inputRate at hu
  unfold inputRate at hw
  rw [hp] at hu hw
  simp only [r,Denumerable.ofNat_encode]
  exact ⟨hu.2,trivial,hw⟩

theorem high : High goal := fun _ hP =>
  ⟨fun _ _ hg => fixed ha hm hP hg,some_finite ha hm hP⟩

theorem levels : AtGapOrFinite goal ∧ VariablePlant goal :=
  ⟨high_levels (high ha hm),variable_levels (low ha hm) (high ha hm)⟩

end Trial

end Attainable
end
