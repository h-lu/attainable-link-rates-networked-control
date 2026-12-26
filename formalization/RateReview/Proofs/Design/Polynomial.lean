module

public import RateReview.Proofs.Validity

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective QE


variable {n k : ℕ} {p q : Poly}

theorem uses_weaken (h : Uses n p) (hk : n ≤ k) : Uses k p :=
  fun _ ht _ hi => (h _ ht _ hi).trans_le hk

theorem uses_const (k : ℕ) (c : Fraction) : Uses k (constS c) := by simp [Uses,constS]
theorem uses_var (h : n < k) : Uses k (varS n) := by simp [Uses,varS,h]

theorem uses_sum (h : Uses k p) (h' : Uses k q) : Uses k (p ++ q) := by
  intro a ha
  rcases List.mem_append.mp ha with hp | hq
  · exact h a hp
  · exact h' a hq

theorem uses_sub (h : Uses k p) (h' : Uses k q) : Uses k (subS p q) := by
  apply uses_sum h
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h' b hb

theorem uses_mul (h : Uses k p) (h' : Uses k q) : Uses k (mulS p q) := by
  intro a ha
  obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  intro i hi
  exact (List.mem_append.mp hi).elim (h b hb i) (h' c hc i)

theorem uses_sumS {l : List Poly} (h : ∀ p ∈ l, Uses k p) : Uses k (sumS l) := by
  induction l with
  | nil => simp [Uses,sumS]
  | cons p l ih => exact uses_sum (h p (.head _)) (ih fun _ hi => h _ (.tail _ hi))

theorem append_value {l : List ℝ} (h : Uses l.length p) (r : List ℝ) :
    polyValue p (l ++ r) = polyValue p l := by
  unfold polyValue
  congr 1
  apply List.map_congr_left
  intro a ha
  congr 2
  apply List.map_congr_left
  intro i hi
  simp [List.getD,List.getElem?_append_left (h a ha i hi)]

variable {X J : Type} {args : X → List ℝ} {f g : ℕ → X → ℝ}

def Expr (k : ℕ) (args : X → List ℝ) (f : ℕ → X → ℝ) :=
  ∃ E : ℕ → Poly, Primrec E ∧ (∀ n, Uses k (E n)) ∧
    ∀ n x, polyValue (E n) (args x) = f n x

theorem Expr.eq (h : Expr k args f) (he : ∀ n x, f n x = g n x) : Expr k args g :=
  (funext fun n => funext (he n) : f = g) ▸ h

theorem expr_fraction {a : ℕ → Fraction} (ha : Primrec a) :
    Expr k args (fun n _ => (rat (a n) : ℝ)) :=
  ⟨_,pr_constS.comp ha,fun _ => uses_const _ _,fun _ _ => val_const ..⟩

theorem rational (a : ℚ) : Expr k args (fun _ _ => (a : ℝ)) := by
  obtain ⟨c,rfl⟩ := rat_fraction a
  exact expr_fraction (.const _)

theorem integer (a : ℤ) : Expr k args (fun _ _ => (a : ℝ)) :=
  (rational a).eq fun _ _ => by norm_cast

theorem expr_zero : Expr k args (fun _ _ => 0) := (rational 0).eq fun _ _ => by simp
theorem expr_one : Expr k args (fun _ _ => 1) := (rational 1).eq fun _ _ => by simp

theorem slot (i : ℕ) (hi : i < k) :
    Expr k args (fun _ x => (args x).getD i 0) :=
  ⟨_,.const (varS i),fun _ => uses_var hi,fun _ _ => val_var ..⟩

theorem Expr.add (h : Expr k args f) (h' : Expr k args g) :
    Expr k args (fun n x => f n x + g n x) := by
  obtain ⟨F,hF,h₁,he⟩ := h
  obtain ⟨G,hG,h₂,he'⟩ := h'
  exact ⟨fun n => F n ++ G n,by fun_prop,fun n => uses_sum (h₁ n) (h₂ n),
    fun _ _ => by simp [he,he']⟩

theorem Expr.sub (h : Expr k args f) (h' : Expr k args g) :
    Expr k args (fun n x => f n x - g n x) := by
  obtain ⟨F,hF,h₁,he⟩ := h
  obtain ⟨G,hG,h₂,he'⟩ := h'
  exact ⟨fun n => subS (F n) (G n),by fun_prop,fun n => uses_sub (h₁ n) (h₂ n),
    fun _ _ => by simp [he,he']⟩

theorem Expr.mul (h : Expr k args f) (h' : Expr k args g) :
    Expr k args (fun n x => f n x * g n x) := by
  obtain ⟨F,hF,h₁,he⟩ := h
  obtain ⟨G,hG,h₂,he'⟩ := h'
  exact ⟨fun n => mulS (F n) (G n),by fun_prop,fun n => uses_mul (h₁ n) (h₂ n),
    fun _ _ => by simp [he,he']⟩

theorem Expr.sq (h : Expr k args f) : Expr k args (fun n x => (f n x)^2) :=
  (h.mul h).eq fun _ _ => (pow_two _).symm

theorem expr_sum {F : J → ℕ → X → ℝ} (s : Finset J) (h : ∀ i ∈ s, Expr k args (F i)) :
    Expr k args (fun n x => ∑ i ∈ s, F i n x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (expr_zero (k := k) (args := args))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using ((h i (by simp)).add
      (ih fun a ha => h _ (Finset.mem_insert_of_mem ha)))

theorem expr_total [Fintype J] {F : J → ℕ → X → ℝ} (h : ∀ i, Expr k args (F i)) :
    Expr k args (fun n x => ∑ i, F i n x) := expr_sum _ fun i _ => h i

end Design

end Attainable
end
