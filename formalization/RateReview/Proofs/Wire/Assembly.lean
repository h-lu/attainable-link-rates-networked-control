module

public import RateReview.Proofs.Wire.Channel

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Wire
open Design Effective Signal Storage

variable {g : Net} {K U I H : Type} [Fintype K] [Fintype U] [Nonempty U]
  [Fintype I] [Fintype H] [Nonempty H] {P n : ℕ} {p : Plant}
  {D : Monitor g U K} {C : Program U H I} {v : Site g}

open Geometry

theorem budget {m d : ℝ} {τ : Attainable.Row} (hm : 0 < m) (hm' : m ≤ 1/2)
    (hd : Gap τ d) :
    ∃ s δ : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ δ ∧ δ ≤ m*s ∧ s+2*δ ≤ d ∧ Radius τ (1+δ) := by
  obtain ⟨hp,hq,hr⟩ := hd
  cases τ with
  | base => exact ⟨0,0,le_rfl,zero_le_one,le_rfl,by simp,by simpa,by simp [Radius]⟩
  | reserve =>
    have ha := hr rfl
    exact ⟨d/2,m*(d/2),by linarith,by linarith,by positivity,le_rfl,
      by nlinarith,lt_add_of_pos_right _ (by positivity)⟩

variable {S : System g U K} {b : Body S.layout}

theorem channel (h : Compiled (S.plan b) P n p) : Channel g K U P p :=
  ⟨h.valid,h.common,h.size,h.graph,fun e => (alphabet_eq h.valid e).trans
    (h.length_fibers _),h.length_actions⟩

theorem assembles (h : Compiled (S.plan b) P n p) (he : S.B = C.bank S.R) :
    Implements S.D C S.control P n p := by
  refine ⟨channel h,System.measured h,by simp [h.depth,rat],?_,?_,?_,?_⟩
  · intro hh
    apply System.contracts h hh
    unfold System.DampedWork
    rw [he]
    exact fun i a e x y r => C.damped S.R i a n e x y r
  · intro hh hc
    apply System.forgets h hh
    unfold System.Idle
    rw [he]
    intro i a e x y
    change C.select S.R a n e x i = C.select S.R a n e y i
    have hm (z : Letter H) : Step.run n x (C a (pick z)) = Step.run n y (C a (pick z)) :=
      (hc _ _ _ _).trans (hc _ _ _ _).symm
    exact congrArg (fun y : Letter H → Storage.Vector I =>
      Storage.join (weight S.R e) y i) (funext hm)
  · intro s ρ t hl hs hr r
    have hb := System.lower h hl hs hr r
    rw [he] at hb
    exact ⟨System.checked h hl hs hr r,fun f =>
      C.necessity S.R hr t hb f (min_le_left ..) (min_le_right ..)⟩
  · intro s τ d hl hd hm hc hp
    obtain ⟨a,δ,ha,ha',hδ,hδ',hk,hr⟩ := budget b.pos b.le hd
    refine ⟨_,hr,System.secure h s hl hm ?_ ha ha' hδ hδ'⟩
    intro r
    rw [he]
    exact Program.upper S.R_ge (hc r) (fun f i => (hp r f i).trans
      (sub_le_sub_left hk _)) hδ ha (hk.trans hd.2.1)

theorem assemble {shape : Plant → Prop} (ha : Available shape) (hg : GraphOK g)
    (D : Monitor g U K) (C : Program U H I) (v : Site g) (hP : 2 ≤ P) :
    ∃ p : ℕ → Plant, Primrec p ∧ ∀ n, shape (p n) ∧ Implements D C v P n (p n) := by
  let R := 4 * (Fintype.card ((Site g × Option K) ⊕ H) + 1)
  obtain ⟨S,hD,hB,hv⟩ := system_exists D (C.bank R) v
  obtain ⟨b,hb⟩ := ha S.layout
  obtain ⟨p,hp,h⟩ := compile (System.ready hg b) hP
  have hR : S.R = R := by
    change 4 * (Fintype.card ((Site g × Option K) ⊕ S.B.E) + 1) = R
    rw [hB]
    rfl
  refine ⟨_,hp,fun n => ⟨hb (h n) (fun _ => Iff.rfl),?_⟩⟩
  rw [← hD,← hv]
  exact assembles (h n) (by rw [hR,hB])

end Wire

end Attainable
end
