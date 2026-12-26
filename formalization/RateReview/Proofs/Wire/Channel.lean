module

public import RateReview.Proofs.Storage.Ceiling

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Wire
open Design Effective Signal Storage


abbrev Link (g : Net) := Fin g.links.length

structure Channel (g : Net) (K U : Type) [Fintype K] [Fintype U] (P : ℕ) (p : Plant) : Prop where
  valid : Valid p
  common : CommonPeak p P
  size : p.nodes.length = g.count
  graph : p.links = g.links
  raw : ∀ e, alphabet p e = Size (Letter K)
  labels : ∀ v, (actions p v).length = Size U

variable {g : Net} {K U : Type} [Fintype K] [Fintype U] [Nonempty U]
  {P : ℕ} {p : Plant}

namespace Channel

variable (w : Channel g K U P p)

def site : Vertex p ≃ Site g := numbered p w.size
def link : Edge p ≃ Link g := finCongr (congrArg List.length w.graph)

def packed (r : Inputs g K) (t : ℕ) (v : Vertex p) := aCode (r t (w.site v))

def moves (s : Protocol p) (r : Inputs g K) : Moves g U :=
  fun t v => action U (commands p s (w.packed r) t (w.site.symm v))

omit [Nonempty U] in
theorem net (w : Channel g K U P p) : network p = g := by rw [network,w.size,w.graph]

omit [Nonempty U] in
theorem edge (e : Edge p) : p.links.get e = g.links.get (w.link e) := by
  rw [← getD_fin _ (0,0) e,← getD_fin _ (0,0) (w.link e)]
  exact congrArg (fun l => List.getD l e.val (0,0)) w.graph

omit [Nonempty U] in
theorem graphOK (w : Channel g K U P p) : GraphOK g := w.net ▸ w.valid.1

end Channel

def Gap (τ : Attainable.Row) (d : ℝ) :=
  0 ≤ d ∧ d ≤ 1 ∧ (τ = .reserve → 0 < d)

theorem gap_of_radius {τ : Attainable.Row} {ρ} (h : Radius τ ρ) :
    Gap τ (min 1 (ρ-1)) := by
  refine ⟨le_min zero_le_one (sub_nonneg.mpr h.one_le),min_le_left ..,?_⟩
  rintro rfl
  exact lt_min one_pos (sub_pos.mpr h)

structure Implements {g : Net} {K U I H : Type} [Fintype K] [Fintype U] [Nonempty U]
    [Fintype I] (D : Monitor g U K) (C : Program U H I) (v : Site g)
    (P n : ℕ) (p : Plant) : Prop extends Channel g K U P p where
  measured : Measured p
  depth : rat p.depth = 1
  contracts : D.depth ≠ none → Contracts p
  forgets : D.depth ≠ none → (∀ a h, (C a h).Clears) → Forgets p
  checked : ∀ {s ρ t}, Legal p s → SafeThrough p s ρ (t+1) → 1 ≤ ρ → ∀ r,
    D.OK r (toChannel.moves s r) t ∧
    ∀ h, C.high n (fun i => toChannel.moves s r i v) h (t+1) none ≤ 7-min 1 (ρ-1)
  secure : ∀ {s τ d}, Legal p s → Gap τ d →
    (∀ r, D.LegalMoves r (toChannel.moves s r)) →
    (∀ r, C.Clears (fun i => toChannel.moves s r i v)) →
    (∀ r, C.Pass n (fun i => toChannel.moves s r i v) d) → Safe p τ s

end Wire

end Attainable
end
