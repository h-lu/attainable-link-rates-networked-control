module

public import RateReview.Proofs.Flow.Rational

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Flow
open Effective QE


variable {g : TestGraph} {b : List Fraction}

def row (g : TestGraph) (a : ℕ) := g.2.2.getD a (0,0,[])

@[fun_prop] theorem pr_row :
    Primrec (fun t : TestGraph × ℕ => row t.1 t.2) := by unfold row; fun_prop

@[fun_prop] theorem pr_test : PrimrecPred (fun t : ℕ × TestGraph => TestOK t.1 t.2) := by
  unfold TestOK; fun_prop

theorem row_eq (g : TestGraph) (a : Arc g) : row g a.val = g.2.2.get a := getD_fin _ _ _

theorem arc_ok {n : ℕ} (hg : TestOK n g) (a : Arc g) :
    (endpoints g a).1 < g.1 ∧ (endpoints g a).2 < g.1 ∧
      (g.2.2.get a).2.2.length = n ∧ ∀ k ∈ (g.2.2.get a).2.2, k ≤ 1 :=
  hg.2 _ (List.get_mem _ _)

def useD (restricted : Bool) (i : ℕ) :=
  if restricted then ltD [] (varS i) else [[]]

def reachD (g : TestGraph) (z : Bool × ℕ × ℕ) :=
  everyD (words [false,true] g.1) fun l =>
    impD (andD (boolD (l.getD z.2.1 false))
      (everyD (List.range g.2.2.length) fun a =>
        impD (andD (useD z.1 a) (boolD (l.getD (row g a).1 false)))
          (boolD (l.getD (row g a).2.1 false))))
      (boolD (l.getD z.2.2 false))

def supportD (g : TestGraph) :=
  let l := List.range g.2.2.length
  andD (anyD g.2.1 fun u => anyD l fun a =>
    andD (useD true a) (reachD g (false,u,(row g a).1)))
    (everyD l fun a => everyD l fun b =>
      impD (andD (useD true a) (useD true b)) (reachD g (true,(row g a).2.1,(row g b).1)))

@[fun_prop] theorem pr_useD : Primrec (fun t : Bool × ℕ => useD t.1 t.2) := by
  unfold useD; fun_prop

@[fun_prop] theorem pr_reachD :
    Primrec (fun t : TestGraph × Bool × ℕ × ℕ => reachD t.1 t.2) := by
  unfold reachD; fun_prop

@[fun_prop] theorem pr_supportD : Primrec supportD := by unfold supportD; fun_prop

theorem via_cut {n : ℕ} (hg : TestOK n g) {u v : ℕ} (hu : u < g.1) (hv : v < g.1)
    (U : Arc g → Prop) :
    (∀ l ∈ words [false,true] g.1,
      (l.getD u false = true ∧ ∀ a, U a ∧ l.getD (endpoints g a).1 false = true →
        l.getD (endpoints g a).2 false = true) → l.getD v false = true) ↔
      Via g U u v := by
  constructor
  · intro h
    let f (i : ℕ) := decide (Via g U u i)
    have hm : initial f g.1 ∈ words [false,true] g.1 :=
      mem_words_initial fun i _ => by cases f i <;> simp
    have hf (i : ℕ) (hi : i < g.1) : (initial f g.1).getD i false = true ↔ Via g U u i := by
      rw [getD_initial hi,show f i = _ from rfl,decide_eq_true_eq]
    apply (hf v hv).mp
    refine h _ hm ⟨(hf u hu).mpr .refl,fun a ha => ?_⟩
    exact (hf _ (arc_ok hg a).2.1).mpr
      (((hf _ (arc_ok hg a).1).mp ha.2).trans (via_arc ha.1))
  · rintro h l _ ⟨h₀,hstep⟩
    clear hv
    induction h with
    | refl => exact h₀
    | tail _ he ih =>
      obtain ⟨a,ha,he⟩ := he
      have he' := Prod.mk.inj he
      rw [← he'.2]
      exact hstep a ⟨ha,by rw [he]; exact ih⟩

theorem reach_iff {n : ℕ} (hg : TestOK n g) {u v : ℕ} (hu : u < g.1) (hv : v < g.1)
    (r : Bool) (f : Arc g → ℝ) :
    Sat (List.ofFn f) (reachD g (r,u,v)) ↔
      Via g (fun a => if r then 0 < f a else True) u v := by
  rw [← via_cut hg hu hv]
  simp only [reachD,sat_every,sat_imp,sat_and,sat_bool]
  refine forall_congr' fun l => imp_congr_right fun _ =>
    imp_congr (and_congr_right fun _ => ?_) Iff.rfl
  apply forall_range
  intro a
  rw [row_eq]
  cases r <;> simp [endpoints,useD]

theorem support_iff {n : ℕ} (hg : TestOK n g) (f : Arc g → ℝ) :
    Sat (List.ofFn f) (supportD g) ↔ supported g (fun a => 0 < f a) := by
  simp only [supportD,sat_and,sat_any,sat_every,sat_imp,supported]
  apply and_congr
  · refine exists_congr fun u => and_congr_right fun hu => ?_
    apply exists_range
    intro a
    rw [row_eq]
    have h := reach_iff hg (hg.1 u hu) (arc_ok hg a).1 false f
    simpa [useD,getD_ofFn,endpoints] using and_congr (Iff.rfl (a := 0 < f a)) h
  · apply forall_range
    intro a
    apply forall_range
    intro b
    rw [row_eq,row_eq]
    have h := reach_iff hg (arc_ok hg a).2.1 (arc_ok hg b).1 true f
    simp [useD,and_imp]
    exact imp_congr_right fun _ => imp_congr_right fun _ => h

end Flow

end Attainable
end
