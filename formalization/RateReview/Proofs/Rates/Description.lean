module

public import RateReview.Proofs.License.Grant

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

structure Description (d : ℕ) (β : ℚ) (fast : Bool) where
  test : ℕ × ℕ × ℕ → Prop
  value : ℕ × ℕ × ℕ → RatVec d
  ct : ComputablePred test
  cv : Computable value
  bound : ∀ t, point (value t) ∈ box d β
  same : fast = true → ∀ j r s, value (j,r,s) = value (j,0,s)

namespace Description
variable (D : Description d β fast)

def valid (j : ℕ) := ∀ k, ∃ t, D.test (j,k,t)
def height (j r : ℕ) (i : Fin d) := ⨆ s : ℕ, point (D.value (j,r,s)) i
def target (j : ℕ) (i : Fin d) := ⨅ r : ℕ, D.height j r i
def Codes (h : ℚ) (U : Set (Vec d)) :=
  ∀ x, x ∈ U ↔ x ∈ box d h ∧ ∃ j, D.valid j ∧ D.target j ≤ x

theorem below (j r s i) : point (D.value (j,r,s)) i ≤ D.height j r i :=
  le_ciSup (f := fun s => point (D.value (j,r,s)) i)
    ⟨(β:ℝ),by rintro _ ⟨s,rfl⟩; exact (D.bound _ _).2⟩ s

theorem positive (j r i) : 0 ≤ D.height j r i :=
  (D.bound (j,r,0) i).1.trans (D.below j r 0 i)

theorem nonneg (j i) : 0 ≤ D.target j i := le_ciInf (fun r => D.positive j r i)

theorem above (j r i) : D.target j i ≤ D.height j r i :=
  ciInf_le (f := fun r => D.height j r i)
    ⟨0,by rintro _ ⟨r,rfl⟩; exact D.positive ..⟩ r

theorem simple (hf : fast = true) (j i) : D.target j i = D.height j 0 i := by
  simp only [target,height,D.same hf,ciInf_const]

theorem active (hc : D.Codes h U) (hv : D.valid j) (hx : x ∈ box d h)
    (he : D.target j ≤ x) : D.target j ∈ U :=
  (hc _).mpr ⟨fun i => ⟨D.nonneg j i,(he i).trans (hx i).2⟩,j,hv,le_rfl⟩

theorem tend (j i) {ε : ℝ} (he : 0 < ε) :
    ∃ r, D.height j r i < D.target j i + ε :=
  exists_lt_of_ciInf_lt (f := fun r => D.height j r i) (lt_add_of_pos_right _ he)

theorem approximates (j r i) {ε : ℝ} (he : 0 < ε) :
    ∃ s, D.target j i < point (D.value (j,r,s)) i + ε := by
  obtain ⟨s,hs⟩ := exists_lt_of_lt_ciSup (f := fun s => point (D.value (j,r,s)) i)
    (show D.target j i - ε < D.height j r i from
      (sub_lt_self _ he).trans_le (D.above j r i))
  exact ⟨s,by linarith⟩

end Description

theorem of_c (hc : CDescription h β U) : ∃ D : Description d β false, D.Codes h U := by
  obtain ⟨G,b,⟨T,hT,he⟩,hb,hu,rfl⟩ := hc
  let D : Description d β false :=
    ⟨T,fun t => b (t.1,t.2.1+1,t.2.2+1),hT,hb.comp (by fun_prop),
      fun _ => (hu _).2,by simp⟩
  refine ⟨D,fun x => ?_⟩
  simp only [mem_ofPred_eq,he,D,Description.valid]
  rfl

theorem of_d (hc : DDescription h β U) : ∃ D : Description d β true, D.Codes h U := by
  obtain ⟨G,b,⟨T,hT,he⟩,hb,hu,rfl⟩ := hc
  let D : Description d β true :=
    ⟨T,fun t => b (t.1,t.2.2+1),hT,hb.comp (by fun_prop),fun _ => (hu _).2,
      fun _ _ _ _ => rfl⟩
  refine ⟨D,fun x => ?_⟩
  simp only [mem_ofPred_eq,he,D,Description.valid,Pi.le_def,Description.target,Description.height,ciInf_const]

end Rates

end Attainable
end
