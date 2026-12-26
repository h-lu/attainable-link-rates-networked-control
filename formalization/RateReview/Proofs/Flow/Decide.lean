module

public import RateReview.Proofs.Flow.Support

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Flow
open Effective QE


variable {g : TestGraph} {b : List Fraction}

def balanceD (g : TestGraph) (v : ℕ) :=
  let l := List.range g.2.2.length
  eqD (sumS (l.map fun a => if (row g a).1 = v then varS a else []))
      (sumS (l.map fun a => if (row g a).2.1 = v then varS a else []))

def costD (g : TestGraph) (z : List Fraction × ℕ) :=
  leD (sumS ((List.range g.2.2.length).map fun a =>
    mulS (varS a) (constS (natF ((row g a).2.2.getD z.2 0)))))
    (constS (z.1.getD z.2 (0,0)))

def equationD (z : TestGraph × List Fraction) :=
  let g := z.1
  let l := List.range g.2.2.length
  andD (everyD l fun a => leD [] (varS a))
    (andD (eqD (sumS (l.map varS)) (constS (1,0)))
      (andD (everyD (List.range g.1) (balanceD g))
        (andD (everyD (List.range z.2.length) fun e => costD g (z.2,e))
          (supportD g))))

@[fun_prop] theorem pr_balanceD : Primrec (fun z : TestGraph × ℕ => balanceD z.1 z.2) := by
  unfold balanceD; fun_prop

@[fun_prop] theorem pr_costD : Primrec (fun z : TestGraph × List Fraction × ℕ => costD z.1 z.2) := by
  unfold costD; fun_prop

@[fun_prop] theorem pr_equationD : Primrec equationD := by
  unfold equationD; fun_prop

theorem sum_range {n : ℕ} {l : List ℝ} {x : Fin n → ℝ} {p : ℕ → Poly}
    (he : ∀ i, polyValue (p i.val) l = x i) :
    polyValue (sumS ((List.range n).map p)) l = ∑ i, x i := by
  rw [val_sum,List.map_map,map_range_ofFn _ x he,List.sum_ofFn]

theorem equation_iff (hg : TestOK b.length g) (f : Arc g → ℝ) :
    Sat (List.ofFn f) (equationD (g,b)) ↔
    (∀ a, 0 ≤ f a) ∧ (∑ a, f a) = 1 ∧
    (∀ v : Fin g.1,
      (∑ a, if (endpoints g a).1 = v.val then f a else 0) =
      (∑ a, if (endpoints g a).2 = v.val then f a else 0)) ∧
    (∀ e : Fin b.length, (∑ a, f a * (arcCost g a e.val : ℝ)) ≤ rat (b.get e)) ∧
    supported g (fun a => 0 < f a) := by
  simp only [equationD,sat_and,sat_every,sat_le,sat_eq,val_nil,val_const,
    show rat (1,0) = 1 by simp [rat],Rat.cast_one,support_iff hg]
  refine and_congr (forall_range fun i => by simp) (and_congr ?_
    (and_congr (forall_range fun v => ?_) (and_congr (forall_range fun e => ?_) Iff.rfl)))
  · rw [sum_range (x := f) (by intro a; simp)]
  · rw [balanceD,sat_eq]
    apply iff_of_eq
    congr 1
    · apply sum_range
      intro a
      simp [row_eq,endpoints,apply_ite (fun t => polyValue t (List.ofFn f))]
      rfl
    · apply sum_range
      intro a
      simp [row_eq,endpoints,apply_ite (fun t => polyValue t (List.ofFn f))]
      rfl
  · rw [costD,sat_le,val_const,getD_fin]
    apply iff_of_eq
    congr 1
    apply sum_range
    intro a
    simp [row_eq,arcCost]

theorem test_iff (hg : TestOK b.length g) :
    Sat [] (exN g.2.2.length (equationD (g,b))) ↔ Circulation g b := by
  rw [← real_iff,sat_exN]
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨f,rfl⟩ := ofFn_surj l hl
    rw [List.append_nil] at h
    exact ⟨f,(equation_iff hg f).mp h⟩
  · rintro ⟨f,h⟩
    exact ⟨List.ofFn f,List.length_ofFn,by rw [List.append_nil]; exact (equation_iff hg f).mpr h⟩

theorem pr_flow : PrimrecPred (fun z : TestGraph × List Fraction =>
    TestOK z.2.length z.1 ∧ Circulation z.1 z.2) := by
  have ht : PrimrecPred (fun z : TestGraph × List Fraction =>
      TestOK z.2.length z.1 ∧ Sat [] (exN z.1.2.2.length (equationD z))) := by fun_prop
  exact ht.of_eq fun _ => and_congr_right test_iff

theorem flow_decidable : FlowDecidable := pr_flow.computablePred

end Flow

end Attainable
end
