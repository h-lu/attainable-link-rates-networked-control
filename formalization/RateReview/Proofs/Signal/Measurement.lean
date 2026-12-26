module

public import RateReview.Proofs.Signal.Ready

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Signal
open Design Effective Geometry

open Label
variable {g : Net} {U K : Type} [Fintype K]
namespace System

variable {S : System g U K} {b : Body S.layout}


variable [Fintype U] {P n : ℕ} {p : Plant} (h : Compiled (S.plan b) P n p)
include h

theorem input_slot (v : Vertex p) (i : K) :
    ∃ j, h.coord v j = S.input (h.site v) i := by
  obtain ⟨w,j,he⟩ := h.coord_surj (S.input (h.site v) i)
  have hh := h.home_coord w j
  rw [he] at hh
  have : v = w := h.site.injective hh
  subst w
  exact ⟨j,he⟩

theorem measured : Measured p := by
  refine ⟨1/4,by norm_num,fun v => ?_⟩
  choose j hj using input_slot h v
  let digit (x : Vec (dim p v)) : Letter K := fun i => decide (0 ≤ x (j i))
  let P' (y : ℕ) (x : Vec (dim p v)) :=
    ∀ i, if action (Letter K) y i then 0 ≤ x (j i) else x (j i) < 0
  have hP (y x) : P' y x ↔ digit x = action (Letter K) y := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    cases action (Letter K) y i <;> simp [digit]
  have ht (y : Fin (Size (Letter K))) :
      Test (dim p v) List.ofFn (fun _ x => P' y.val x) := by
    apply test_all
    intro i
    have hx : Expr (dim p v) List.ofFn (fun _ (x : Vec (dim p v)) => x (j i)) :=
      (slot (j i).val (j i).isLt).eq fun _ x => getD_ofFn x _ (j i)
    cases he : action (Letter K) y.val i
    · exact hx.lt expr_zero
    · exact hx.nonneg
  unfold Test at ht
  choose F _ hF hE using ht
  let q := List.ofFn (fun i => F i 0)
  have hl : q.length = Size (Letter K) := List.length_ofFn
  have he (y) (hy : y < q.length) (x : Vec (dim p v)) :
      Holds (q.getD y []) (List.ofFn x) ↔ digit x = action (Letter K) y := by
    rw [hl] at hy
    unfold q
    rw [getD_ofFn _ _ (⟨y,hy⟩ : Fin (Size (Letter K)))]
    exact (hE ⟨y,hy⟩ 0 x).trans (hP y x)
  refine ⟨q,hl.trans (h.length_fibers v).symm,List.forall_mem_ofFn_iff.mpr
    (fun i => hF i 0),?_,?_⟩
  · intro x
    have hp : aCode (digit x) < q.length := by rw [hl]; exact aCode_lt _
    refine ⟨_,⟨hp,(he _ hp x).mpr (action_code _).symm⟩,?_⟩
    rintro y ⟨hy,hh⟩
    rw [(he _ hy x).mp hh]
    rw [hl] at hy
    exact (code_action hy).symm
  · intro x y
    obtain ⟨x,rfl⟩ := h.local_surjective v x
    rw [h.reading]
    change Size (Letter K) > y ∧ (∀ i, ReadsBit (x (S.input (h.site v) i))
      (action (Letter K) y i)) ↔ _
    have hj' (i) : h.state x v (j i) = x (S.input (h.site v) i) := congrArg x (hj i)
    constructor
    · rintro ⟨hy,hr⟩
      have hy' : y < q.length := by rwa [hl]
      let delta : S.State := fun z => match z with
        | fresh (Sum.inl (_,some i)) => if action (Letter K) y i then 1/4 else -1/4
        | _ => 0
      refine ⟨hy',h.state (x + delta) v,?_,(he _ hy' _).mpr ?_⟩
      · have hd (z) : |delta z| ≤ 1/4 := by
          unfold delta
          split
          · split <;> norm_num
          · norm_num
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro k
        simpa [Compiled.state] using hd (h.coord v k)
      · funext i
        change decide (0 ≤ (x+delta) (h.coord v (j i))) = _
        rw [hj,Pi.add_apply]
        specialize hr i
        cases ha : action (Letter K) y i <;>
          simp [delta,input,ReadsBit,ha] at hr ⊢ <;> linarith
    · rintro ⟨hy,z,hz,he'⟩
      refine ⟨by rwa [hl] at hy,fun i => ?_⟩
      have hd := congrFun ((he _ hy _).mp he') i
      have hh := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ ((1/4:ℚ):ℝ))).mp hz (j i)
      simp only [Pi.sub_apply,Real.norm_eq_abs,hj',Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hh
      rw [← hd]
      unfold ReadsBit digit
      simp only [decide_eq_true_eq]
      split <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

end System

end Signal

end Attainable
end
