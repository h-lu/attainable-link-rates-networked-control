module

public import RateReview.Proofs.Wire.Assembly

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

structure Uniform (D : Monitor g U K) (C : Program U H I) (v : Site g)
    (P n : ℕ) (p : Plant) : Prop extends Implements D C v P n p where
  fixed_radius : ∃ ρ, 1 < ρ ∧ ∀ s, Legal p s →
    (∀ r, D.LegalMoves r (toChannel.moves s r)) →
    (∀ r, C.Clears (fun i => toChannel.moves s r i v)) →
    (∀ r, C.Pass n (fun i => toChannel.moves s r i v) 1) → SafeAt p s ρ

variable {S : System g U K} {b : Body S.layout}

theorem at_radius (h : Compiled (S.plan b) P n p) (he : S.B = C.bank S.R) :
    Uniform S.D C S.control P n p := by
  have hd : Gap .reserve 1 := ⟨zero_le_one,le_rfl,fun _ => zero_lt_one⟩
  obtain ⟨a,δ,ha,ha',hδ,hδ',hk,hr⟩ := budget b.pos b.le hd
  refine ⟨assembles h he,_,hr,fun s hl hm hc hp => System.secure h s hl hm ?_ ha ha' hδ hδ'⟩
  intro r
  rw [he]
  exact Program.upper S.R_ge (hc r) (fun f i => (hp r f i).trans
    (sub_le_sub_left hk _)) hδ ha (hk.trans hd.2.1)

theorem uniform {shape : Plant → Prop} (ha : Available shape) (hg : GraphOK g)
    (D : Monitor g U K) (C : Program U H I) (v : Site g) (hP : 2 ≤ P) :
    ∃ p : ℕ → Plant, Primrec p ∧ ∀ n, shape (p n) ∧ Uniform D C v P n (p n) := by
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
  exact at_radius (h n) (by rw [hR,hB])

end Wire

end Attainable
end

