module

public import RateReview.Proofs.Index.Offers

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Index
open Effective Grid Rhythm Offer Offerings Ledger

variable {x y : ℕ → ℕ} {j k i n m a l : ℕ} {b : Bool} {L : ℕ → Prop}
    {τ : Attainable.Row} {X : Kind} {t : ℝ} {v : Vec 4}
    {I A : Type} [Fintype I] {N : Score.Machine I A (1/4)}
    {B : Amount} {f : Tape 4}

open Gauge Universal
variable {p : Plant} {C : Frame.Clock} {F : Merge.Join squareNet}

def table (b : Bool) := combine Line.universal (menu b)

theorem check (N : Score.Machine I A (1/4)) (b τ) :
    Rules (convert N) trivialMeter (table b) τ Line.β Line.K :=
  Line.combine_rules Line.universal_rules rules

def Right (N : Score.Machine I A (1/4)) (b : Bool) (τ : Attainable.Row)
    (X : Kind) (t : ℝ) (j : ℕ) (x : ℕ → ℕ) :=
  Line.Outcome (convert N) trivialMeter (menu b) τ X (split t) j x

theorem chosen_left (h : Line.Outcome (convert N) trivialMeter (table b) τ X (split t) j x)
    (ht : t < 1/2) : Line.Admits j.unpair.2 x ∧ Line.price j.unpair.2 x = t := by
  rcases h.part with ha|ha
  · exact ⟨ha.universal_of.1,Line.eq_of_le ha.universal_of.2.2⟩
  exact (ht.not_ge ((outcome ha) ▸ (above _).le)).elim

structure Represents (N : Score.Machine I A (1/4)) (b : Bool) (p : Plant) : Prop where
  valid : Valid p
  low : ∀ {τ X t}, t ∈ sectionSet p τ X →
    ∃ j x, Line.Outcome (convert N) trivialMeter (table b) τ X (split t) j x
  high : ∀ {τ X t}, t ∈ segment → Presents (convert N) trivialMeter (table b) τ X (split t) →
    t ∈ sectionSet p τ X

theorem represents {T : (table b).Solver} {L : Merge.LoadOf F C T}
    (W : Merge.Market Line.β L (convert N) trivialMeter p (firstEdges 4)) (he : C.extra=C.width) :
    Represents N b p := by
  refine ⟨W.law.valid,?_,?_⟩
  · rintro τ X t ⟨ht,hp⟩
    obtain ⟨u,B,hu⟩ := W.charge_all he (Line.subpeak_of_box (Line.inside ht)) hp
    have hlt : split t 0 < 1 := (Line.subpeak_of_box (Line.inside ht) 0).2.trans Line.space.room
    exact Line.witness_outcome hu (check ..) (Line.boundary ht).2 hlt
  intro τ X t ht hh
  exact ⟨ht,W.set_all he (Line.nonneg ht) hh⟩

namespace Represents
variable (W : Represents N b p)
include W

theorem tagged (h : real (Nat.pair i n) ∈ sectionSet p τ X) :
    ∃ a x, Right N b τ X (real (Nat.pair i n)) (key i n a) x := by
  obtain ⟨j,x,hj⟩ := W.low h
  rcases hj.part with ha|ha
  · have he := Line.eq_of_le ha.universal_of.2.2
    linarith [left j.unpair.2 x,above (Nat.pair i n)]
  exact ⟨_,x,(equality ha) ▸ ha⟩

theorem gives (h : Presents (convert N) trivialMeter (menu b) τ X (split (real n))) :
    real n ∈ sectionSet p τ X :=
  W.high (small _) (h.right _)

theorem non_borel (τ) : ¬MeasurableSet (sectionSet p τ .A) := by
  apply Universal.nonBorel
  intro a z
  rw [← Line.realizes]
  constructor
  · intro h
    obtain ⟨j,x,hj⟩ := W.low h
    exact ⟨_,x,chosen_left hj (by linarith [(embed_mem a z).2])⟩
  rintro ⟨j,x,ha,he⟩
  rw [← he]
  exact W.high (Line.small j x) ((Line.universal_offer _ _ _ ha).presents.left _)

end Represents

end Index

end Attainable
end
