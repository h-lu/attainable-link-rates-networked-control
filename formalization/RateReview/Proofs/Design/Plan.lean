module

public import RateReview.Proofs.Design.Actions

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective QE


/-- A coordinate is stored at one vertex. A rule has access to that block
and to just one action, the one selected at this vertex. -/
structure Plan (g : Net) (I U : Type) where
  home : I → Fin g.count
  K : ℕ
  sense : Fin g.count → ℕ → ℕ → (I → ℝ) → Prop
  rule : I → U → ℕ → (I → ℝ) → ℝ
  inside : ℕ → (I → ℝ) → Prop

variable {I U : Type} {g : Net} (D : Plan g I U)

abbrev Site (g : Net) := Fin g.count

def Reads (v : Site g) (k : ℕ) (args : (I → ℝ) → List ℝ) :=
  ∀ i, D.home i = v → Expr k args (fun _ x => x i)

structure Ready : Prop where
  graph : GraphOK g
  observe : ∀ v n x, ∃ y < D.K, D.sense v y n x
  sensor : ∀ v y, y < D.K → ∀ k args, Reads D v k args → Test k args (D.sense v y)
  poly : ∀ i a k args, Reads D (D.home i) k args → Expr k args (D.rule i a)
  goal : ∀ k (args : (I → ℝ) → List ℝ),
    (∀ i, Expr k args (fun _ x => x i)) → Test k args D.inside
  point : ∀ n, ∃ x, D.inside n x
  compact : ∀ n, IsCompact {x | D.inside n x}

def transition (n : ℕ) (x : I → ℝ) (u : Site g → U) : I → ℝ :=
  fun i => D.rule i (u (D.home i)) n x

variable [Fintype I]

abbrev Block (v : Site g) := {i // D.home i = v}

def arity (v : Site g) := Fintype.card (Block D v)

def whereAt (v : Site g) (j : Fin (arity D v)) : I :=
  ((Fintype.equivFin (Block D v)).symm j).val

theorem home_at (v : Site g) (j : Fin (arity D v)) : D.home (whereAt D v j) = v :=
  ((Fintype.equivFin (Block D v)).symm j).property

def number (v : Site g) (i : I) (hi : D.home i = v) : Fin (arity D v) :=
  Fintype.equivFin (Block D v) ⟨i,hi⟩

theorem at_number (v : Site g) (i : I) (hi : D.home i = v) :
    whereAt D v (number D v i hi) = i := by simp [whereAt,number]

theorem at_inj (v : Site g) : Function.Injective (whereAt D v) :=
  Subtype.val_injective.comp (Fintype.equivFin (Block D v)).symm.injective

def localArgs (v : Site g) (x : I → ℝ) := List.ofFn fun j => x (whereAt D v j)

@[simp] theorem local_length (v : Site g) (x : I → ℝ) :
    (localArgs D v x).length = arity D v := List.length_ofFn

theorem local_reads (v : Site g) : Reads D v (arity D v) (localArgs D v) := by
  intro i hi
  refine (slot _ (number D v i hi).isLt).eq fun _ x => ?_
  rw [localArgs,getD_ofFn _ _ (number D v i hi),at_number]

def whole (x : I → ℝ) := (List.ofFn fun v => localArgs D v x).flatten

def width := (List.ofFn (arity D)).sum

def index (v : Site g) (j : Fin (arity D v)) :=
  ((List.ofFn (arity D)).take v.val).sum + j.val

@[simp] theorem whole_length (x : I → ℝ) : (whole D x).length = width D := by
  simp [whole,width,List.length_flatten,Function.comp_def]

theorem whole_at (x : I → ℝ) (v : Site g) (j : Fin (arity D v)) :
    (whole D x).getD (index D v j) 0 = x (whereAt D v j) := by
  have h : (List.ofFn (fun v => localArgs D v x)).map List.length = List.ofFn (arity D) := by
    simp [Function.comp_def]
  rw [whole,index,← h,getD_flatten_aux _ _ _ _ (by simp) (by simp)]
  simp [localArgs,List.getD,j.isLt]

theorem index_lt (v : Site g) (j : Fin (arity D v)) : index D v j < width D := by
  by_contra! h
  have e := whole_at D (fun _ => 1) v j
  rw [List.getD_eq_default _ _ (by rwa [whole_length])] at e
  exact zero_ne_one e

theorem whole_reads (i : I) : Expr (width D) (whole D) fun _ x => x i := by
  refine (slot _ (index_lt D _ (number D _ i rfl))).eq fun _ x => ?_
  rw [whole_at,at_number]

end Design

end Attainable
end
