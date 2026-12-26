module

public import RateReview.Proofs.Geometry.Layout

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Geometry
open Design Effective QE


open Label
variable {S : Layout}

def bound : Codes S
  | fresh _ => 4
  | mem _ => S.H + 4
  | gate _ _ => S.H + 4
  | aux _ => 4
  | store _ => 10
  | score => 8

theorem bound_pos (i : Label S) : 0 < bound i := by
  cases i <;> simp only [bound] <;> positivity

theorem Start.bound {x : Space S} (h : Start x) (i : Label S) : |x i| ≤ Geometry.bound i := by
  cases i with
  | fresh j => norm_num [Geometry.bound]; linarith [h.inputs j]
  | mem j => norm_num [Geometry.bound]; linarith [h.memory j]
  | gate j v => simp [Geometry.bound,h.events]
  | aux j => simp [Geometry.bound,h.selectors]
  | store j => simp [Geometry.bound,h.payload]
  | score => simp [Geometry.bound,h.marker]

theorem Good.bound {x : Space S} {δ s} (h : Good x δ s) (hd : δ ≤ 1) (hs : 0 ≤ s)
    (i : Label S) : |x i| ≤ Geometry.bound i := by
  obtain ⟨a,h₁,h₂,hy,hz⟩ := h.blend
  cases i with
  | fresh j => norm_num [Geometry.bound]; linarith [h.inputs j]
  | mem j => norm_num [Geometry.bound]; linarith [h.memory j]
  | gate j v => norm_num [Geometry.bound]; linarith [h.events j v]
  | aux j => norm_num [Geometry.bound]; linarith [h.selectors j]
  | store j => norm_num [Geometry.bound]; linarith [hy j]
  | score => norm_num [Geometry.bound]; linarith

theorem sumGate_lower {x : Space S} (h : ∀ i, |x i| ≤ bound i) (j : S.J) :
    - (Fintype.card S.V : ℝ) * (S.H+4) ≤ sumGate x j := by
  have he : ∀ i, -((S.H : ℝ) + 4) ≤ x (gate j i) := by
    intro i
    simpa [bound] using (abs_le.mp (h (gate j i))).1
  simpa only [sumGate,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg,neg_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)

theorem Good.off {x : Space S} {δ s} (h : Good x δ s) :
    ∃ f : S.J → S.V, ∀ j, x (gate j (f j)) ≤ 0 := by
  apply Classical.axiomOfChoice (r := fun j v => x (gate j v) ≤ 0)
  intro j
  by_contra! hn
  have hh : 0 ≤ sumGate x j := Finset.sum_nonneg fun v _ => (hn v).le
  linarith [h.disabled j]

theorem interval_test {I : Type} [Fintype I] {k : ℕ} {X : Type} {args : X → List ℝ}
    {r : X → I → ℝ} (hr : ∀ i, Expr k args (fun _ x => r x i)) (l u : I → ℚ) :
    Test k args (fun _ x => r x ∈ Icc (real l) (real u)) :=
  (test_all (fun i => (rational (l i)).le (hr i))).and
    (test_all (fun i => (hr i).le (rational (u i))))

def upper (f : S.J → S.V) : Codes S
  | gate j v => if f j = v then 0 else bound (gate j v)
  | i => bound i

def unionBox (x : Space S) :=
  ∃ f : S.J → S.V, x ∈ Icc (real (-bound)) (real (upper f))

theorem union_iff (x : Space S) :
    unionBox x ↔ (∀ i, |x i| ≤ bound i) ∧ ∃ f : S.J → S.V, ∀ j, x (gate j (f j)) ≤ 0 := by
  constructor
  · rintro ⟨f,hl,hu⟩
    refine ⟨fun i => abs_le.mpr ⟨by simpa [real] using hl i,?_⟩,f,fun j =>
      by simpa [real,upper] using hu (gate j (f j))⟩
    apply le_trans (hu i)
    change (upper f i : ℝ) ≤ _
    apply Rat.cast_le.mpr
    cases i <;> simp [upper]
    split <;> simp [bound]
    positivity
  · rintro ⟨h,f,hf⟩
    refine ⟨f,fun i => by simpa [real] using (abs_le.mp (h i)).1,fun i => ?_⟩
    have he := (abs_le.mp (h i)).2
    cases i with
    | gate j v =>
      by_cases hv : f j = v
      · subst v; simpa [real,upper] using hf j
      simpa [real,upper,hv] using he
    | _ => exact he

theorem union_compact (S : Layout) : IsCompact {x : Space S | unionBox x} := by
  rw [show {x : Space S | unionBox x} =
    ⋃ f : S.J → S.V, Icc (real (-bound)) (real (upper f)) by ext; simp [unionBox]]
  exact isCompact_iUnion fun _ => isCompact_Icc

def boxes (S : Layout) : Body S where
  ok := unionBox
  compact := union_compact S
  formula := fun _ _ h => test_some fun f => interval_test (r := id) h _ (upper f)
  start := fun x h => (union_iff x).mpr ⟨h.bound,fun _ => Classical.arbitrary _,fun _ =>
    by rw [h.events]; simp⟩
  small := fun x h i => ((union_iff x).mp h).1 (fresh i) |>.trans (by
    simpa [bound] using radius_ge S)
  margin := 1/2
  pos := by norm_num
  le := le_rfl
  allow := fun x _ _ _ hs hu hd h => (union_iff x).mpr ⟨h.bound (by linarith) hs,h.off⟩
  reject := by
    intro x j h hx
    obtain ⟨_,f,hf⟩ := (union_iff x).mp hx
    linarith [hf j,h.positive (f j)]
  excess := by
    intro x h hx
    have he := le_abs_self (x score) |>.trans (((union_iff x).mp hx).1 score)
    norm_num [bound] at he
    exact h.marker.not_ge he

theorem compiled_boxes {U : Type} [Fintype U] {g : Net} {D : Plan g (Label S) U}
    {P n : ℕ} {p : Plant} (h : Compiled D P n p)
    (he : ∀ x, D.inside n x ↔ boxes S x) : Boxes p := by
  let pair := fun f : S.J → S.V => (h.rationalState (-bound),h.rationalState (upper f))
  have hstate (x : Codes S) : realState (h.rationalState x) = h.state (real x) := rfl
  have hl (x y : Space S) : h.state x ≤ h.state y ↔ x ≤ y := by
    refine ⟨fun hz i => ?_,fun hz v j => hz _⟩
    obtain ⟨v,j,rfl⟩ := h.coord_surj i
    exact hz v j
  refine ⟨Finset.univ.toList.map pair,?_⟩
  ext x
  obtain ⟨x,rfl⟩ := h.state_surjective x
  simp only [h.state_mem,he,mem_ofPred,List.mem_map,Finset.mem_toList,Finset.mem_univ,
    true_and,pair,exists_exists_eq_and,hstate,hl]
  rfl

end Geometry

end Attainable
end
