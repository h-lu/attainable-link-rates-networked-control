module

public import RateReview.Proofs.Frame.Delay

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame


abbrev K (g : Net) := Option (Link g)

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g} {t k i j n m N : ℕ}
    {r r' : Inputs g (K g)}


variable {U : Type} [Fintype U] [Nonempty U] (w : Channel g (K g) U 2 p)
    {out : U → Bool} (hl : Legal p s) (he : Wire.Unique g e)

def insist (b : Bool) : Letter (K g)
  | none => true
  | some _ => b

def Forced (s : Protocol p) (e : Link g) (t : ℕ) (out : U → Bool) :=
  ∀ r, r t (src w.graphOK e) none = true →
    out (w.moves s r t (dst w.graphOK e)) = r t (src w.graphOK e) (some e)

def replace (r : Inputs g (K g)) (t : ℕ) (v : Site g) (b : Bool) : Inputs g (K g) :=
  fun i u => if i=t ∧ u=v then insist b else r i u

theorem replaced (hf : Forced w s e t out) (r : Inputs g (K g)) b :
    out (w.moves s (replace r t (src w.graphOK e) b) t (dst w.graphOK e)) = b := by
  rw [hf _ (by simp [replace,insist])]
  simp [replace,insist]

include he

theorem different (hf : Forced w s e t out) (r : Inputs g (K g)) :
    w.packet s (replace r t (src w.graphOK e) true) t e ≠
    w.packet s (replace r t (src w.graphOK e) false) t e := by
  intro hh
  have hw := w.unique_input he (fun i hi => by funext v; simp [replace,hi.ne])
    (fun v hv => by simp [replace,hv]) hh
  have := congrArg out hw
  rw [replaced w hf,replaced w hf] at this
  contradiction

theorem prescribed (hf : Forced w s e t out) (r : Inputs g (K g)) (b : Bool)
    (h : w.packet s r t e = w.packet s (replace r t (src w.graphOK e) b) t e) :
    out (w.moves s r t (dst w.graphOK e)) = b := by
  rw [w.unique_input he (fun i hi => by funext v; simp [replace,hi.ne])
    (fun v hv => by simp [replace,hv]) h,replaced w hf]

include hl

theorem privacy (hf : Forced w s e t out)
    (hr : ∀ i ≤ t, r i (src w.graphOK e) = r' i (src w.graphOK e)) :
    out (w.moves s r t (dst w.graphOK e)) = out (w.moves s r' t (dst w.graphOK e)) := by
  have ha := different w he hf r
  have hb : ∃ b, w.packet s r t e =
      w.packet s (replace r t (src w.graphOK e) b) t e := by
    by_contra! h
    exact ha (Fan.third (Fan.range w hl _ _ _) (Fan.range w hl _ _ _) (Fan.range w hl r t e)
      (h true).symm (h false).symm)
  obtain ⟨b,hb⟩ := hb
  rw [prescribed w he hf r b hb]
  symm
  apply prescribed w he hf
  rw [← w.packet_congr s (e := e) hr,hb]
  apply w.packet_congr
  intro i hi
  simp only [replace,hr _ hi]

theorem binary (hf : Forced w s e t out) : 2 ≤ s.clock (w.link.symm e) t := by
  apply w.quota hl he (fun a => insist (decide (a=1))) (fun u => if out u then 1 else 0)
  intro r a ha
  rw [hf _ (by rw [ha]; rfl),ha]
  fin_cases a <;> rfl

end Merge

end Attainable
end
