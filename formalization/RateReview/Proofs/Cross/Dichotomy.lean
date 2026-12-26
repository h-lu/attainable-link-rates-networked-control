module

public import RateReview.Proofs.Cross.Build

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

open Transfer
variable {shape : Plant → Prop} {g : Net} {j : Bool → Link g}

theorem valid_of (h : Duo.Realizes j shape) : Duo.Realizes j Valid := by
  intro S A _ _ E D out T hr
  obtain ⟨p,hp,hh⟩ := h hr
  exact ⟨p,hp,fun n => ⟨(hh n).1,(hh n).1.1,(hh n).2.2⟩⟩

theorem dichotomy (hs : Single.Available shape)
    (hd : ∀ {g}, ∀ F : Pair g, Duo.Realizes F.port shape)
    (hm : ∀ {g}, ∀ F : Merge.Join g, Duo.Realizes F.port shape) : Dichotomy shape := by
  refine dichotomy_of (Single.one hs) ?_
  intro g hg hn hu hi
  rcases split hg hu hi with h|h <;> obtain ⟨F⟩ := h
  · exact ⟨_,_,F.incident,Duo.fixed (hd F) hs hg hn hu⟩
  exact ⟨_,_,incident F,Duo.fixed (hm F) hs hg hn hu⟩

theorem shaped (ha : Geometry.Available shape) (hs : Single.Available shape) : Dichotomy shape :=
  dichotomy hs (fun F => realizes ha F) (fun F => Duo.shared_sink ha F)

theorem unrestricted : Dichotomy Valid :=
  dichotomy Single.valid_body (fun F => valid_of (realizes Geometry.available_boxes F))
    (fun F => valid_of (Duo.shared_sink Geometry.available_boxes F))

end Cross

end Attainable
end
