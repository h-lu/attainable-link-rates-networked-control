module

public import RateReview.Proofs.Borel.Repeated

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

variable {α X Y Z : Type} [MeasurableSpace α] {i k n m : ℕ}
    {f : α → X} {g : α → Y} {u : α → ℕ → X} {v : α → ℕ → Y}

variable {C : Frame.Clock} {z : α → ℕ → Frame.Tick C X} {w : α → ℕ → Option X}

theorem counts (hz : Reads z) (t) : Read (fun x => Frame.count (z x) t) := by
  induction t with
  | zero => exact Read.const 0
  | succ t ih =>
    simp only [Frame.count]
    exact (ih.pair (hz t)).map fun e => e.1 + if e.2.close then 1 else 0

theorem emitted (hz : Reads z) (hl : ∀ x, Frame.Live (z x)) (he : ∀ x, Frame.Emits (z x) (w x)) :
    Reads w := by
  intro k
  obtain ⟨i,hi,hk⟩ := search (P := fun x t => (z x t).close ∧ Frame.count (z x) t = k)
    (fun t => ((hz t).pair (counts hz t)).test (fun e => e.1.close ∧ e.2 = k))
    (fun x => Frame.at_count (hl x) k)
  have hh : (fun x => w x k) = fun x => (z x (i x)).prev := by
    funext x
    exact (congrArg (w x) (hk x).2.symm).trans (he x (i x) (hk x).1)
  rw [hh]
  exact (hz.get hi).map Frame.Tick.prev

variable {b : Bool} {p : Plant} {I A : Type} [Fintype I]
    {N : Score.Machine I A (1/4)} {F : Merge.Join squareNet}
    {T : (Index.table b).Solver} {D : Merge.LoadOf F C T}
    {M : α → Calendar p} {t : α → ℝ}

open Merge Offer Offerings Ledger Gauge
variable (W : Market Line.β D (convert N) trivialMeter p (firstEdges 4))
include W

theorem observed {a : α → Stream} (ha : Reads a) :
    Reads (fun x => W.word (coded p (a x))) := by
  intro n
  let v := W.law.toChannel.site.symm F.key
  let h := initial (fun _ => (0 : Mail p)) (n+1)
  exact (ha (actKey v.val (written h))).map fun i =>
    (Design.action (Merge.Label squareNet C (Scroll.Plan.Cmd T))
      (min ((actions p v).length-1) i)).z

theorem transcript (he : C.extra=C.width) {s : Protocol p} {y : ℝ} (hy : y ∈ segment)
    (hs : AtSplit p 1 y s) :
    Frame.Live (W.word s) ∧ ∃ u B, Frame.Emits (W.word s) u ∧
      Witness (convert N) trivialMeter T .base .A (split y) u B := by
  have hh : Attains p .base .A s (fill p (firstEdges 4) (Frame.scaled C (split y))) := by
    rw [Frame.double he]
    exact ⟨⟨1,rfl,hs.1⟩,hs.2,trivial⟩
  obtain ⟨hs'⟩ := W.time
  have hv := obeys_time _ (works W.law hh.1)
  obtain ⟨hl,u,hu,B,hB,hc⟩ := Frame.low hs' W.positive (Line.subpeak_of_box (Line.inside hy)) hv
    (Realize.from_windows W.distinct hh (W.lower hh.1))
  obtain ⟨hz,hp,_,_⟩ := necessary W.law (Frame.suitable T _ _) hh.1 hl hu
  exact ⟨hl,u,B,hu,⟨hz,hp⟩,hB,by simp,hc,by simp⟩

theorem witness (he : C.extra=C.width) (hm : Measurable M)
    (ht : ∀ x, t x ∈ segment) (hs : ∀ x, Choosable p 1 (t x) (M x)) :
    ∃ u, Reads u ∧ ∀ x, ∃ B, Witness (convert N) trivialMeter T .base .A (split (t x)) (u x) B := by
  obtain ⟨a,ha,hp⟩ := lift_calendar W.law.valid hm hs
  have hh := fun x => transcript W he (ht x) (hp x).1
  choose u B hu hb using fun x => (hh x).2
  exact ⟨u,emitted (observed W ha) (fun x => (hh x).1) hu,fun x => ⟨B x,hb x⟩⟩

end Borel

end Attainable
end
