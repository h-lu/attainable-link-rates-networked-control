module

public import RateReview.Proofs.Design.Hull

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective


variable {I U : Type} {g : Net}

abbrev Bound (b : I → ℝ) (x : I → ℝ) := ∀ i, |x i| ≤ b i

/-- Coordinates of a lower rank may enter freely. Coordinates of the same
rank enter with a gain at most one half. Later coordinates cannot enter. -/
def Damped (D : Plan g I U) (n : ℕ) (b : I → ℝ) (l : I → ℕ) :=
  ∀ i a x y, Bound b x → Bound b y → (∀ j, l j < l i → x j = y j) →
    ∀ r : ℝ, 0 ≤ r → (∀ j, l j = l i → |x j - y j| ≤ r) →
      |D.rule i a n x - D.rule i a n y| ≤ r / 2

def Layered (D : Plan g I U) (n : ℕ) (l : I → ℕ) :=
  ∀ i a x y, (∀ j, l j < l i → (x : I → ℝ) j = (y : I → ℝ) j) →
    D.rule i a n x = D.rule i a n y

theorem Layered.damped {D : Plan g I U} {n l} (h : Layered D n l) (b) : Damped D n b l := by
  intro i a x y _ _ he r hr _
  rw [h i a x y he,sub_self,abs_zero]
  linarith

def Regular (b : I → ℝ) (f : (I → ℝ) → ℝ) :=
  ∃ c : ℝ, 0 ≤ c ∧ (∀ x, Bound b x → |f x| ≤ c) ∧
    ∀ x y, Bound b x → Bound b y → ∀ r : ℝ, 0 ≤ r →
      (∀ i, |x i - y i| ≤ r) → |f x - f y| ≤ c * r

namespace Regular

variable {b : I → ℝ} {f g : (I → ℝ) → ℝ}

theorem const (c : ℝ) : Regular b (fun _ => c) :=
  ⟨|c|,abs_nonneg _,fun _ _ => le_rfl,fun x y _ _ _ hr _ => by
    rw [sub_self,abs_zero]; exact mul_nonneg (abs_nonneg _) hr⟩

theorem proj (i : I) : Regular b (fun x => x i) :=
  ⟨max 1 (b i),zero_le_one.trans (le_max_left _ _),fun _ h => (h _).trans (le_max_right _ _),
    fun _ _ _ _ _ hr h => (h _).trans (le_mul_of_one_le_left hr (le_max_left _ _))⟩

theorem add (hf : Regular b f) (hg : Regular b g) : Regular b (fun x => f x + g x) := by
  obtain ⟨a,ha,h₁,h₂⟩ := hf
  obtain ⟨c,hc,h₃,h₄⟩ := hg
  refine ⟨a+c,add_nonneg ha hc,fun x h => (abs_add_le ..).trans
    (add_le_add (h₁ x h) (h₃ x h)),fun x y hx hy r hr h => ?_⟩
  rw [add_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (h₂ x y hx hy r hr h) (h₄ x y hx hy r hr h))

theorem mul (hf : Regular b f) (hg : Regular b g) : Regular b (fun x => f x * g x) := by
  obtain ⟨a,ha,h₁,h₂⟩ := hf
  obtain ⟨c,hc,h₃,h₄⟩ := hg
  refine ⟨a*c+a*c,by positivity,fun x h => ?_,fun x y hx hy r hr h => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (h₁ x h) (h₃ x h) (abs_nonneg _) ha).trans
      (le_add_of_nonneg_right (mul_nonneg ha hc))
  rw [show f x*g x - f y*g y = f x*(g x-g y) + (f x-f y)*g y by ring]
  apply le_trans (abs_add_le ..)
  rw [abs_mul,abs_mul]
  exact le_trans (add_le_add
    (mul_le_mul (h₁ x hx) (h₄ x y hx hy r hr h) (abs_nonneg _) ha)
    (mul_le_mul (h₂ x y hx hy r hr h) (h₃ y hy) (abs_nonneg _) (by positivity))) (by linarith)

theorem poly [Fintype I] (p : Poly) :
    Regular b (fun (x : I → ℝ) => polyValue p (List.ofFn fun j => x ((Fintype.equivFin I).symm j))) := by
  let args (x : I → ℝ) := List.ofFn fun j => x ((Fintype.equivFin I).symm j)
  have he (j) : Regular b (fun x => (args x).getD j 0) := by
    by_cases hj : j < Fintype.card I
    · have eq (x) : (args x).getD j 0 = x ((Fintype.equivFin I).symm ⟨j,hj⟩) :=
        getD_ofFn _ _ (⟨j,hj⟩ : Fin (Fintype.card I))
      simp only [eq]
      exact proj _
    simp only [show ∀ x, (args x).getD j 0 = 0 from
      fun x => List.getD_eq_default _ _ (by simpa [args] using Nat.le_of_not_gt hj)]
    exact const _
  have ht (l : List ℕ) : Regular b (fun x => (l.map fun j => (args x).getD j 0).prod) := by
    induction l with
    | nil => exact const 1
    | cons j l ih => simpa only [List.map_cons,List.prod_cons] using (he j).mul ih
  induction p with
  | nil => exact const 0
  | cons t p ih =>
    simp only [polyValue,List.map_cons,List.sum_cons]
    exact ((const _).mul (ht t.2)).add ih

end Regular

variable [Fintype I] [Fintype U] {D : Plan g I U}

theorem Ready.regular (h : Ready D) (n : ℕ) (b : I → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i a x y, Bound b x → Bound b y → ∀ r : ℝ, 0 ≤ r →
      (∀ j, |x j - y j| ≤ r) → |D.rule i a n x - D.rule i a n y| ≤ C * r := by
  let args (x : I → ℝ) := List.ofFn fun j => x ((Fintype.equivFin I).symm j)
  have hh (i : I) : Expr (Fintype.card I) args (fun _ x => x i) := by
    let e := Fintype.equivFin I
    exact (slot _ (e i).isLt).eq fun _ x => by
      rw [show (args x).getD (e i).val 0 = x (e.symm (e i)) from getD_ofFn _ _ (e i)]
      simp
  have hr (z : I × U) : Regular b (D.rule z.1 z.2 n) := by
    obtain ⟨p,_,_,he⟩ := h.poly z.1 z.2 _ args (fun i _ => hh i)
    rw [← funext (he n)]
    exact Regular.poly _
  unfold Regular at hr
  choose c _ _ hc using hr
  obtain ⟨C,hC⟩ := (finite_range c).bddAbove
  refine ⟨max 1 C,le_max_left _ _,fun i a x y hx hy r hr hxy => ?_⟩
  exact (hc (i,a) x y hx hy r hr hxy).trans
    (mul_le_mul_of_nonneg_right ((hC (mem_range_self _)).trans (le_max_right ..)) hr)

end Design

end Attainable
end
