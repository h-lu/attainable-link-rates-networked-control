module

public import RateReview.Proofs.Borel.Policy

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

variable {α X Y Z : Type} [MeasurableSpace α] {i k n m : ℕ}
    {f : α → X} {g : α → Y} {u : α → ℕ → X} {v : α → ℕ → Y}

variable {A : Type} [Fintype A] {M : Mission A}

theorem command (D : M.Solver) (n : ℕ) {a : α → ℕ → A} (ha : Reads a) :
    Reads fun x => (D.produce n (a x)).commands := by
  have asked (i) (hs : Read fun x => D.drive n (a x) i) :
      Read fun x => D.request n (a x) i (D.drive n (a x) i) := by
    apply hs.bind (a := fun s x => D.request n (a x) i s)
    intro s
    exact ((ha (s.2 1)).pair (ha 0)).map fun z =>
      if i < n then none else some (if s.1 = Relay.Phase.choose then z.1 else z.2)
  have hr (i) : Read fun x => D.drive n (a x) i := by
    induction i with
    | zero => exact Read.const _
    | succ i ih =>
      simp only [Mission.Solver.drive]
      exact (ih.pair (asked i ih)).map fun z => D.engine.run z.1 z.2
  exact fun i => ((hr i).pair (asked i (hr i))).map fun z => D.engine.command z.1 z.2

theorem emit (e : X → Reel.Edit Y) (hu : Reads u) :
    Reads (fun x => Reel.emit e (u x)) := by
  have hs (i) : Read fun x => Reel.state (e ∘ u x) i := by
    induction i with
    | zero => exact Read.const _
    | succ i ih =>
      simp only [Reel.state]
      exact ((hu i).pair ih).map fun z => Reel.shift (e z.1) z.2
  exact fun i => (hu i).pair ((hs i).map fun z => z.1.head?)

theorem label (q : Y) (δ : X → Y → Y) (hu : Reads u) :
    Reads (fun x => Guide.label q δ (u x)) := by
  have hs (i) : Read fun x => Guide.state q δ (u x) i := by
    induction i with
    | zero => exact Read.const _
    | succ i ih =>
      simp only [Guide.state]
      exact ((hu i).pair ih).map fun z => δ z.1 z.2
  exact fun i => (hu i).pair (hs i)

variable [Primcodable Y] [Fintype Y] {R : Scroll.Plan Y}

theorem produce (T : R.Solver) {a : α → ℕ → ℕ} {j : ℕ}
    (ha : Reads a) (hp : ∀ x, R.book.proper j (a x)) :
    ∃ v, Reads v ∧ ∀ x, (Plan.law T).Plays (v x) ∧
      ∃ W : Run R (Plan.event T ∘ v x), W.j = j ∧ W.a = a x ∧ W.E = R.book.openAt j (a x) := by
  obtain ⟨f,hf,hw⟩ := buttons ha hp
  let v := fun x => Guide.label false (Plan.step T) (Reel.showtime T Scroll.update j (f x))
  refine ⟨v,label _ _ (emit (Reel.edit Scroll.update ∘ T.event) (command T (2*j) hf)),
    fun x => ?_⟩
  obtain ⟨hg,c,hc⟩ := hw x
  have hh := Script.Game.path_iff.mpr hg
  obtain ⟨p,ht⟩ := T.runs hh
  exact ⟨Guide.plays _ _ (Reel.valid_show T _ hh),⟨j,f x,p,a x,c,_,ht.time,hg,hc⟩,rfl,rfl,rfl⟩

end Borel

end Attainable
end
