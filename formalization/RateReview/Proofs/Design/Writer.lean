module

public import RateReview.Proofs.Design.Plan

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective QE


variable {I U : Type} [Fintype I] [Fintype U] {g : Net} (D : Plan g I U)

structure Written (v : Site g) (n : ℕ) (d : LocalData) : Prop where
  actions : d.1 = options U
  count : d.2.1.length = arity D v
  letters : d.2.2.length = D.K
  proper : ∀ f ∈ d.2.1, Uses (arity D v + Size U) f
  formulas : ∀ s ∈ d.2.2, SyntaxOK (arity D v) s
  effect : ∀ j : Fin (arity D v), ∀ x u, polyValue (d.2.1.getD j.val [])
      (localArgs D v x ++ vector (Fintype.equivFin U u)) = D.rule (whereAt D v j) u n x
  reading : ∀ y < D.K, ∀ x, Holds (d.2.2.getD y []) (localArgs D v x) ↔ D.sense v y n x

variable {D}

theorem Ready.node (h : Ready D) (v : Site g) :
    ∃ d : ℕ → LocalData, Primrec d ∧ ∀ n, Written D v n (d n) := by
  have hp (j : Fin (arity D v)) (u : U) :
      Expr (arity D v) (localArgs D v) (D.rule (whereAt D v j) u) :=
    h.poly _ _ _ _ (by rw [home_at]; exact local_reads D v)
  have h' (j : Fin (arity D v)) := selection
    (f := fun n x u => D.rule (whereAt D v j) u n x) (local_length D v) (hp j)
  choose F hF h₁ he using h'
  have hr (y : Fin D.K) := h.sensor v y.val y.isLt _ _ (local_reads D v)
  unfold Test at hr
  choose G hG h₂ hr using hr
  refine ⟨fun n => (options U,List.ofFn fun i => F i n,List.ofFn fun i => G i n),
    (Primrec.const _).pair ((Primrec.list_ofFn hF).pair (Primrec.list_ofFn hG)),fun n =>
      ⟨rfl,List.length_ofFn,List.length_ofFn,?_,?_,?_,?_⟩⟩
  · exact List.forall_mem_ofFn_iff.mpr fun i => h₁ i n
  · exact List.forall_mem_ofFn_iff.mpr fun i => h₂ i n
  · intro j x u
    dsimp only
    rw [getD_ofFn _ _ j]
    exact he j n x u
  · intro y hy x
    dsimp only
    rw [getD_ofFn _ _ (⟨y,hy⟩ : Fin D.K)]
    exact hr ⟨y,hy⟩ n x

def numbered (p : Plant) (h : p.nodes.length = g.count) : Vertex p ≃ Site g := finCongr h

structure Compiled (D : Plan g I U) (P n : ℕ) (p : Plant) : Prop where
  ready : Ready D
  peak_ok : 2 ≤ P
  size : p.nodes.length = g.count
  graph : p.links = g.links
  depth : p.depth = (1,0)
  peaks : p.peaks = List.replicate g.links.length P
  local_data : ∀ v : Vertex p, Written D (numbered p size v) n (p.nodes.get v)
  goal_ok : SyntaxOK (width D) p.goal
  goal_eval : ∀ x, Holds p.goal (whole D x) ↔ D.inside n x

theorem compile {P : ℕ} (h : Ready D) (hP : 2 ≤ P) :
    ∃ p : ℕ → Plant, Primrec p ∧ ∀ n, Compiled D P n (p n) := by
  choose d hd hw using h.node
  obtain ⟨E,hE,he,he'⟩ := h.goal _ _ (whole_reads D)
  let N (n : ℕ) := List.ofFn fun v => d v n
  let L := List.replicate g.links.length P
  let p (n : ℕ) : Plant := ⟨N n,g.links,L,E n,(1,0)⟩
  have hp : Primrec p := pr_plant.comp ((Primrec.list_ofFn hd).pair
    ((Primrec.const g.links).pair ((Primrec.const L).pair (hE.pair (.const (1,0))))))
  refine ⟨p,hp,fun n => ⟨h,hP,List.length_ofFn,rfl,rfl,rfl,?_,he n,he' n⟩⟩
  intro v
  have hd' : (p n).nodes.get v = d (numbered (p n) List.length_ofFn v) n := by
    dsimp only [p,N]
    rw [List.get_ofFn]
    rfl
  rw [hd']
  exact hw _ _

end Design

end Attainable
end
