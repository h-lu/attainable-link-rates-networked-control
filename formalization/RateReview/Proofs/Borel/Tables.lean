module

public import RateReview.Proofs.Borel.Commands

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

variable {α X Y Z : Type} [MeasurableSpace α] {i k n m : ℕ}
    {f : α → X} {g : α → Y} {u : α → ℕ → X} {v : α → ℕ → Y}

open Library Wire

variable {V T H : Type} {F : α → Feed X V}

theorem reader (R : Reader X V T H) (h : Reads fun x => (F x).word)
    (hv : ∀ i, Reads fun x => (F x).view i) (l : List H) :
    Read fun x => R.run (F x) l := by
  induction l using List.reverseRecOn with
  | nil => exact Read.const _
  | append_singleton l a ih =>
    simp only [Reader.run_add]
    let j := fun z : X × ℕ × T => Probe.update l.length z.2.1 (R.mark z.1 z.2.2 a)
    have hh := (h l.length).pair ih
    exact (hh.pair ((hv l.length).get (hh.map j))).map fun z =>
      (j z.1,R.change z.1.1 z.1.2.2 a z.2)

theorem measurable_tables {g : Net} {K U : Type} [Fintype K] [Fintype U] [Nonempty U]
    {P : ℕ} {p : Plant} (L : Scheme g X V K U P) (w : Channel g K U P p)
    (h : Reads fun x => (F x).word) (hv : ∀ i, Reads fun x => (F x).view i) :
    ProtocolMeasurable fun x => L.protocol w (F x) := by
  refine ⟨measurable_pi_iff.mpr fun e => measurable_pi_iff.mpr fun t =>
    ((h t).map fun b => L.size b (w.link e)).measurable,fun e l => ?_,fun v l => ?_⟩
  · exact ((reader (L.send (w.link e)) h hv (l.map (Scheme.sense (K := K) e))).map
      (fun s => s.2.val)).measurable
  exact ((reader (L.act (w.site v)) h hv (l.map (Scheme.decode w))).map
    (fun s => Design.aCode s.2)).measurable

theorem stream (C : Frame.Clock) (h : Reads u) : Reads fun x => Frame.stream C (u x) := by
  have hl : Reads (fun x => Branch.launch (u x)) := by
    rintro (_|i)
    · exact Read.const none
    exact (h i).map some
  intro t
  exact ((h (Frame.rank C t)).pair (hl (Frame.rank C t))).map fun z =>
    if hi : t < C.boot then Frame.Tick.wait (C := C) ⟨t,hi⟩ else Frame.Tick.row (Frame.pos C t) z.1 z.2

theorem states {S : Type} {E : Screen S} (D : Law S X E) (h : Reads u) :
    Reads fun x => D.state (u x) := by
  intro t
  induction t with
  | zero => exact Read.const _
  | succ t ih =>
    simp only [Law.state]
    exact ((h t).pair ih).map fun z => D.apply z.1 z.2

theorem protocol {g : Net} {C : Frame.Clock} {J : Merge.Join g} {p : Plant}
    {S : Type} {E : Screen S} [Fintype X] (L : Merge.Load J C E X)
    (D : Law S X E) (w : Channel g (Merge.K g) (Merge.Label g C X) 2 p) (h : Reads u) :
    ProtocolMeasurable fun x => L.protocol D (u x) w :=
  measurable_tables (F := fun x => Merge.feed C D (u x)) L.scheme w (stream C h)
    (fun i j => (states D h (Frame.rank C i)).map (fun s => E.view s (Merge.index C j)))

end Borel

end Attainable
end
