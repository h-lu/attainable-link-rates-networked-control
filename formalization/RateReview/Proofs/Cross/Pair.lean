module

public import RateReview.Proofs.Duo.Joined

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

structure Pair (g : Net) where
  hg : GraphOK g
  unique : ∀ e, Wire.Unique g e
  port : Bool → Link g
  different : dst hg (port false) ≠ dst hg (port true)
  along : src hg (port true) = src hg (port false) ∨ src hg (port true) = dst hg (port false)

namespace Pair

variable (F : Pair g)
abbrev head (b) := dst F.hg (F.port b)
abbrev tail (b) := src F.hg (F.port b)
abbrev pivot := F.tail true

theorem diff : F.port false ≠ F.port true :=
  fun h => F.different (congrArg (dst F.hg) h)

theorem inject : Function.Injective F.head := by
  rintro (_|_) (_|_) h <;> first | rfl | exact (F.different h).elim | exact (F.different h.symm).elim

theorem incident : Incident g (F.port false).val (F.port true).val := by
  refine ⟨⟨(F.port _).isLt,(F.port _).isLt,fun h => F.diff (Fin.ext h)⟩,?_⟩
  rw [Merge.ends_get,Merge.ends_get]
  rcases F.along with h|h
  · exact .inl (congrArg Fin.val h.symm)
  exact .inr (.inr (.inl (congrArg Fin.val h.symm)))

end Pair

theorem split (hg : GraphOK g) (hn : g.links.Nodup) (hs : Sharing g) :
    Nonempty (Pair g) ∨ Nonempty (Merge.Join g) := by
  have both (a b : Link g) (h : dst hg a ≠ dst hg b)
      (ha : src hg b = src hg a ∨ src hg b = dst hg a) : Nonempty (Pair g) :=
    ⟨hg,fun _ _ he => hn.get_inj_iff.mp he,fun i => if i then b else a,h,ha⟩
  by_cases h : Nonempty (Pair g)
  · exact .inl h
  right
  obtain ⟨a,b,⟨ha,hb,hd⟩,hi⟩ := hs
  let x : Link g := ⟨a,ha⟩
  let y : Link g := ⟨b,hb⟩
  have he : x ≠ y := fun e => hd (congrArg Fin.val e)
  have hc : dst hg x = dst hg y := by
    by_contra h'
    apply h
    change (ends g x.val).1 = (ends g y.val).1 ∨ (ends g x.val).1 = (ends g y.val).2 ∨
      (ends g x.val).2 = (ends g y.val).1 ∨ (ends g x.val).2 = (ends g y.val).2 at hi
    rw [Merge.ends_get,Merge.ends_get] at hi
    rcases hi with h₁|h₁|h₁|h₁
    · exact both x y h' (.inl (Fin.ext h₁.symm))
    · exact both y x (Ne.symm h') (.inr (Fin.ext h₁))
    · exact both x y h' (.inr (Fin.ext h₁.symm))
    exact (h' (Fin.ext h₁)).elim
  have source (a : Link g) (ha : src hg a ≠ dst hg a) : Source g (src hg a) := by
    intro e he
    exact h (both e a (fun hh => ha ((Fin.ext he.symm).trans hh)) (.inr (Fin.ext he.symm)))
  by_cases hx : src hg x = dst hg x
  · have hy : src hg y ≠ dst hg y := fun hy =>
      Merge.fst_ne hg hn he hc (hx.trans (hc.trans hy.symm))
    exact ⟨Merge.joined hg hn he.symm hc.symm (source _ hy)⟩
  exact ⟨Merge.joined hg hn he hc (source _ hx)⟩

theorem incident (F : Merge.Join g) : Incident g (F.port false).val (F.port true).val := by
  refine ⟨⟨(F.port _).isLt,(F.port _).isLt,fun h => Duo.distinct F (Fin.ext h)⟩,?_⟩
  rw [Merge.ends_get,Merge.ends_get]
  exact .inr (.inr (.inr (congrArg Fin.val (F.common true).symm)))

end Cross

end Attainable
end
