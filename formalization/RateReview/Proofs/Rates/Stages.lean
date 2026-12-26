module

public import RateReview.Proofs.Rates.Pulses

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

namespace Description
variable (D : Description d β fast)

variable {D} (F : D.Cuts) (t : ℕ)

def wave (j k : ℕ) (p : RatVec d) : RatVec d × ℕ :=
  if fast then (p,0)
  else if k%2=0 then (high p (F.sample (j,row k,k)),row k+1)
  else if flash k then (bump p (t+row k),k+1) else (p,0)

def stage (j k a : ℕ) : Band d := (price F t j k a,wave F t j k (price F t j k a))

theorem c_wave : Computable (fun z : Index × RatVec d => wave F t z.1.1 z.1.2.1 z.2) := by
  have hh := F.comp.comp (by fun_prop : Computable fun z : Index × RatVec d =>
    (z.1.1,row z.1.2.1,z.1.2.1))
  unfold wave
  exact c_ite (by fun_prop) (by fun_prop) (c_ite (by fun_prop)
    (((pr_high (d := d)).to_comp.comp (Computable.snd.pair hh)).pair (by fun_prop))
    (by fun_prop))

theorem c_stage : Computable (fun z : Index => stage F t z.1 z.2.1 z.2.2) := by
  have hh := (c_price F t).pair ((c_wave F t).comp (Computable.id.pair (c_price F t)))
  exact hh.of_eq (fun _ => rfl)

theorem wave_lower (j k p) : point p ≤ point (wave F t j k p).1 := by
  intro i
  unfold wave
  split
  · exact le_rfl
  split
  · simp
  split
  · simp [(tolerance_pos _).le]
  exact le_rfl

theorem good (h : (β:ℝ)+tolerance t*3 < 1) (j k a) : Good (stage F t j k a) := by
  have hu : unit (price F t j k a) := fun i => (price_bound F t j k a i).imp_right
    (fun h' => by linarith [tolerance_pos t])
  refine ⟨hu,?_,wave_lower F t j k _⟩
  intro i
  refine ⟨(hu i).1.trans (wave_lower F t j k _ i),?_⟩
  change point (wave F t j k (price F t j k a)).1 i ≤ 1
  unfold wave
  split
  · exact (hu i).2
  split
  · simp only [point_high]
    exact max_le (hu i).2 (((F.bound (j,row k,k) i).2).trans (by linarith [tolerance_pos t]))
  split
  · simp only [point_bump]
    linarith [(price_bound F t j k a i).2,Slow.tol_down (Nat.le_add_right t (row k))]
  exact (hu i).2

theorem ordinary (hf : fast = false) (i s j a) :
    (stage F t j (normal i s) a).2 =
      (high (price F t j (normal i s) a) (F.sample (j,i,normal i s)),i+1) := by
  simp [stage,wave,hf]

theorem special (hf : fast = false) {i s} (hh : stops i s) (j a) :
    (stage F t j (alert i s) a).2 =
      (bump (price F t j (alert i s) a) (t+i),alert i s+1) := by
  simp [stage,wave,hf,(flashing hh).1,flashing hh]

theorem easy (hf : fast = true) (j k a) :
    (stage F t j k a).2 = (price F t j k a,0) := by simp [stage,wave,hf]

end Description

end Rates

end Attainable
end
