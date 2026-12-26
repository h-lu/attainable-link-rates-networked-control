module

public import RateReview.Proofs.Design.Tests

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective QE


variable {U : Type} [Fintype U] {k : ℕ}

abbrev Size (U : Type) [Fintype U] := Fintype.card U

def unitVec (u : Fin k) : List Fraction :=
  List.ofFn fun i : Fin k => if i = u then (1,0) else (0,0)

def options (U : Type) [Fintype U] : List (List Fraction) :=
  List.ofFn (unitVec (k := Size U))

def vector (u : Fin k) : List ℝ := (unitVec u).map fun a => (rat a : ℝ)

@[simp] theorem vector_value (u i : Fin k) :
    (vector u).getD i.val 0 = if i = u then 1 else 0 := by
  rw [vector,unitVec,List.map_ofFn,getD_ofFn _ _ i]
  simp [Function.comp,rat]; split <;> simp

theorem options_nodup (U : Type) [Fintype U] : ((options U).map fun l => l.map rat).Nodup := by
  rw [options,List.map_ofFn,List.nodup_ofFn]
  intro i j h
  have hv : vector i = vector j := by
    simpa only [Function.comp_def,vector,List.map_map] using congrArg (List.map (fun a : ℚ => (a:ℝ))) h
  have he := congrArg (fun l : List ℝ => l.getD i.val 0) hv
  change (vector i).getD i.val 0 = (vector j).getD i.val 0 at he
  rw [vector_value,vector_value] at he
  split_ifs at he <;> simp_all

theorem options_lengths (U : Type) [Fintype U] (u : List Fraction) (h : u ∈ options U) :
    u.length = Size U := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact List.length_ofFn

@[simp] theorem options_length (U : Type) [Fintype U] : (options U).length = Size U :=
  List.length_ofFn

theorem length_first (U : Type) [Fintype U] [Nonempty U] :
    ((options U).getD 0 []).length = Size U := by
  have h : 0 < (options U).length := (options_length U).symm ▸ Fintype.card_pos
  exact options_lengths U _ (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _)

def aCode (u : U) := ((Fintype.equivFin U) u).val

theorem aCode_lt (u : U) : aCode u < Size U := ((Fintype.equivFin U) u).isLt

def action (U : Type) [Fintype U] [Nonempty U] (i : ℕ) : U :=
  if h : i < Size U then (Fintype.equivFin U).symm ⟨i,h⟩ else Classical.arbitrary U

@[simp] theorem action_code [Nonempty U] (u : U) : action U (aCode u) = u := by
  rw [action,dite_eq_left (aCode_lt u)]
  exact Equiv.symm_apply_apply ..

theorem code_action [Nonempty U] {i : ℕ} (hi : i < Size U) : aCode (action U i) = i := by
  rw [action,dite_eq_left hi,aCode,Equiv.apply_symm_apply]

theorem action_value (u : U) :
    (((options U).getD (aCode u) []).map fun a => (rat a : ℝ)) = vector (Fintype.equivFin U u) := by
  rw [options,aCode,getD_ofFn _ _ (Fintype.equivFin U u)]
  rfl

variable {X : Type} {args : X → List ℝ} {m : ℕ}

def select (k : ℕ) (F : Fin m → Poly) :=
  sumS (List.ofFn fun i => mulS (varS (k+i.val)) (F i))

theorem select_uses {F : Fin m → Poly} (h : ∀ i, Uses k (F i)) :
    Uses (k+m) (select k F) := by
  apply uses_sumS
  rw [List.forall_mem_ofFn_iff]
  exact fun i => uses_mul (uses_var (by omega)) (uses_weaken (h _) (by omega))

theorem select_value {F : Fin m → Poly} (h : ∀ i, Uses k (F i))
    {l : List ℝ} (hl : l.length = k) (u : Fin m) :
    polyValue (select k F) (l ++ vector u) = polyValue (F u) l := by
  subst k
  have ha (i : Fin m) : (l ++ vector u).getD (l.length + i.val) 0 = if i = u then 1 else 0 := by
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left,vector_value]
  rw [select,val_sum,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,val_mul,val_var,ha,append_value (h _) _,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem selection {f : ℕ → X → U → ℝ} (hlen : ∀ x, (args x).length = k)
    (h : ∀ u, Expr k args (fun n x => f n x u)) :
    ∃ E : ℕ → Poly, Primrec E ∧ (∀ n, Uses (k + Size U) (E n)) ∧
      ∀ n x u, polyValue (E n) (args x ++ vector (Fintype.equivFin U u)) = f n x u := by
  unfold Expr at h
  choose F hF h₁ he using h
  let G (n : ℕ) (i : Fin (Size U)) := F ((Fintype.equivFin U).symm i) n
  have hp : Primrec fun n => List.ofFn (fun i => mulS (varS (k+i.val)) (G n i)) :=
    Primrec.list_ofFn (f := fun i n => mulS (varS (k+i.val)) (G n i)) fun _ =>
      pr_mulS.comp ((Primrec.const _).pair (hF _))
  refine ⟨fun n => select k (G n),pr_sumS.comp hp,fun n =>
    select_uses (fun _ => h₁ _ n),fun n x u => ?_⟩
  rw [select_value (fun i => h₁ _ n) (hlen x)]
  simp [he]

end Design

end Attainable
end
