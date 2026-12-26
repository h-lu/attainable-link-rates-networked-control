module

public import RateReview.Proofs.Cross.Limit

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

variable {d h : ℕ} {u : ℕ → Bill}

variable [Nonempty U] {W : Channel g Bool U 2 p}
    {tag : U → Pulse} {read : U → Bool}

def blank (g : Net) : Inputs g Bool := fun _ _ _ => false

def act (F : Pair g) (W : Channel g Bool U 2 p) (s : Protocol p) (r : Inputs g Bool)
    (t : ℕ) (b : Bool) := W.moves s r t (F.head b)

def pulses (F : Pair g) (W : Channel g Bool U 2 p) (s : Protocol p) (tag : U → Pulse)
    (r : Inputs g Bool) : Time := fun t => tag (act F W s r t false)

def base (F : Pair g) (W : Channel g Bool U 2 p) (s : Protocol p) (tag : U → Pulse) :=
  pulses F W s tag (blank g)

structure Reports (F : Pair g) (W : Channel g Bool U 2 p) (s : Protocol p)
    (tag : U → Pulse) (read : U → Bool) : Prop where
  legal : Legal p s
  same : ∀ r t b, tag (act F W s r t b) = pulses F W s tag r t
  time : ∀ r, Frame.Valid (pulses F W s tag r)
  report : ∀ r t b, due (pulses F W s tag r t) b = 2 → read (act F W s r t b) = raw F r t b

def switch (F : Pair g) (r : Inputs g Bool) (t : ℕ) (b : Bool) : Inputs g Bool :=
  fun i v => if i=t ∧ v=F.tail b then fun _ => !raw F r t b else r i v

theorem switched (F : Pair g) (r t b) :
    raw F (switch F r t b) t b = !raw F r t b := by simp [raw,switch]

theorem unchanged (hi : i < t) : switch F r t b i = r i := by
  funext v; simp [switch,hi.ne]

omit [Nonempty U] in
theorem single (hl : Legal p s) (h : s.clock (W.link.symm e) t = 1) (r r') :
    W.packet s r t e = W.packet s r' t e := by
  have := W.packet_ok hl r t e
  have := W.packet_ok hl r' t e
  omega

namespace Reports
variable (H : Reports F W s tag read)
include H

theorem two (hd : due (pulses F W s tag r t) b = 2) :
    2 ≤ s.clock (W.link.symm (F.port b)) t := by
  by_contra! h
  have hm : act F W s r t b = act F W s (switch F r t b) t b := by
    apply Fan.same_move W (F.unique _)
    · intro i _ v hv
      change v ≠ F.tail b at hv
      simp [switch,hv]
    intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · exact single H.legal (by have := (H.legal.1 (W.link.symm (F.port b)) i).1; omega) _ _
    exact W.packet_congr _ fun j hj => congrFun (unchanged (hj.trans_lt hi)).symm _
  have hs := congrArg tag hm
  rw [H.same,H.same] at hs
  rw [hs] at hd
  have hr := congrArg read hm
  rw [H.report _ _ _ (hs.symm ▸ hd),H.report _ _ _ hd,switched] at hr
  cases hx : raw F r t b <;> simp [hx] at hr

theorem covers (r) : Covers F W s (pulses F W s tag r) := by
  intro t e
  by_cases hd : size F (pulses F W s tag r t) e = 2
  · have hu : ∃ b, e = F.port b := by
      unfold size Duo.ask at hd
      split_ifs at hd with h₁ h₂
      · exact ⟨false,h₁⟩
      · exact ⟨true,h₂⟩
      contradiction
    obtain ⟨b,rfl⟩ := hu
    rw [hd]
    rw [price] at hd
    exact H.two hd
  have hu : size F (pulses F W s tag r t) e ≤ 2 := (Duo.bound ..).2
  exact (show size F _ _ ≤ 1 by omega).trans (H.legal.1 _ _).1

end Reports

end Cross

end Attainable
end
