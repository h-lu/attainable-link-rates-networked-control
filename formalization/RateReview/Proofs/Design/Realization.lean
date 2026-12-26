module

public import RateReview.Proofs.Design.Coordinates

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective QE

namespace Compiled
variable {I U : Type} [Fintype I] [Fintype U] {g : Net} {D : Plan g I U}
  {P n : ℕ} {p : Plant} (h : Compiled D P n p)


include h

theorem length_actions (v : Vertex p) : (actions p v).length = Size U := by
  rw [actions,(h.local_data v).actions,options_length]

theorem length_fibers (v : Vertex p) : (fibers p v).length = D.K :=
  (h.local_data v).letters

theorem reading (v : Vertex p) (x : I → ℝ) (y : ℕ) :
    Reading p v (h.state x v) y ↔ y < D.K ∧ D.sense (h.site v) y n x := by
  rw [Reading,h.length_fibers,h.state_local]
  exact and_congr_right fun hy => (h.local_data v).reading y hy x

theorem local_surjective (v : Vertex p) (x : Vec (dim p v)) :
    ∃ z, h.state z v = x := by
  obtain ⟨z,hz⟩ := h.state_surjective (Function.update (0 : State p) v x)
  exact ⟨z,by rw [hz,Function.update_self]⟩

theorem local_ok [Nonempty U] (v : Vertex p) : LocalOK p v := by
  have hV := h.local_data v
  have hf : 0 < D.K := by
    obtain ⟨i,hi,_⟩ := h.ready.observe (h.site v) n 0
    exact Nat.zero_lt_of_lt hi
  unfold LocalOK
  dsimp only
  have ha : actions p v = options U := hV.actions
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← List.length_pos_iff,h.length_actions]
    exact Fintype.card_pos
  · rw [ha]
    exact options_nodup _
  · rw [ha,length_first]
    exact options_lengths U
  · rw [ha,length_first,h.dim_eq]
    exact hV.proper
  · rwa [← List.length_pos_iff,h.length_fibers]
  · rw [h.dim_eq]
    exact hV.formulas
  · intro x
    obtain ⟨z,rfl⟩ := h.local_surjective v x
    obtain ⟨y,hy,hr⟩ := h.ready.observe (h.site v) n z
    exact ⟨y,(h.reading ..).mpr ⟨hy,hr⟩⟩

theorem depth_eq : (rat p.depth : ℝ) = 1 := by simp [h.depth,rat]

theorem valid [Nonempty U] : Valid p := by
  refine ⟨h.net.symm ▸ h.ready.graph,by rw [h.peaks,List.length_replicate,h.graph],?_,
    h.local_ok,?_,?_,?_,?_⟩
  · intro k hk
    rw [h.peaks,List.mem_replicate] at hk
    exact hk.2.symm ▸ h.peak_ok
  · simp [h.depth,rat]
  · obtain ⟨x,hx⟩ := h.state_surjective 0
    rw [← hx,h.state_whole,whole_length]
    exact h.goal_ok
  · obtain ⟨x,hx⟩ := h.ready.point n
    exact ⟨_,(h.state_mem x).mpr hx⟩
  · rw [h.image]
    exact (h.ready.compact n).image h.space.continuous

theorem common : CommonPeak p P := by
  refine ⟨h.peak_ok,fun e => ?_⟩
  have hi : e.val < g.links.length := by rw [← h.graph]; exact e.isLt
  simp [peak,h.peaks,List.getD,hi]

theorem act_ok (u : Site g → U) : ActionOK p (fun v => aCode (u (h.site v))) := by
  intro v
  rw [h.length_actions]
  exact aCode_lt _

theorem update_eq (x : I → ℝ) (u : Site g → U) :
    update p (h.state x) (fun v => aCode (u (h.site v))) = h.state (transition D n x u) := by
  funext v j
  rw [update,h.state_local,actions,(h.local_data v).actions,action_value,
    ← getD_fin _ [] j,state,transition,h.home_coord]
  exact (h.local_data v).effect ((Fin.cast (h.dim_eq v)) j) x _

def label [Nonempty U] (a : Vertex p → ℕ) (v : Site g) := action U (a (h.site.symm v))

theorem label_eq [Nonempty U] {a : Vertex p → ℕ} (ha : ActionOK p a) :
    (fun v => aCode (h.label a (h.site v))) = a := by
  funext v
  rw [label,Equiv.symm_apply_apply,code_action]
  rw [← h.length_actions v]
  exact ha _

theorem update_label [Nonempty U] {a : Vertex p → ℕ} (ha : ActionOK p a) (x : I → ℝ) :
    update p (h.state x) a = h.state (transition D n x (h.label a)) := by
  rw [← h.update_eq,h.label_eq ha]

end Compiled

end Design

end Attainable
end
