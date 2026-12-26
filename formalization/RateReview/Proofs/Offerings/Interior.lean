module

public import RateReview.Proofs.Offerings.Terminal

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offerings
open Effective Grid Scroll Rhythm Gauge Speed Offer Ledger License Rates

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j k n m : ℕ} {U : Set (Vec d)} {s en : Bool} {D E : RangeData d}
    {τ : Attainable.Row} {X : Kind}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
    {R T : Menu d} {a : ℕ → ℕ} {e : ℕ → Deal d} {f : Tape d} {B : Amount}

theorem nonnegative (hg : Generated β K) (hx : x ∈ K) : 0 ≤ x := by
  obtain ⟨L,_,hl,rfl⟩ := hg
  refine mem_Ici.mp (envelope_min ?_ isClosed_Ici (IsUpperSet.Ici _) (convex_Ici _) hx)
  rintro y ⟨p,hp,rfl⟩
  exact mem_Ici.mpr (fun i => (hl _ hp i).1.le)

theorem open_piece (H : Data h β s D) (en : Bool) (M : Meter I A) (P : Meter J C) :
    ∃ R, Uniform en R ∧ Sound M P R .base h β s D ∧
      ∀ X, ∀ x ∈ subpeak d β ∩ interior D.K, Presents M P R .base X x := by
  obtain ⟨G⟩ := grant H.generated
  have hg : REPred (fun q => ∃ n, PositiveBelow β (point q) ∧ G.accept (q,n)) :=
    Necessity.re_exists (P := fun z => PositiveBelow β (point z.1) ∧ G.accept z)
      (((Necessity.pr_positive d β).comp Primrec.fst).and G.pr).computablePred
  obtain ⟨L,hl⟩ := License.enumerate (License.zero d) hg
  have hh (j) (hj : L.ok j) : PositiveBelow β (point (L.item j)) ∧
      ∃ z ∈ D.K, StrictlyBelow z (point (L.item j)) := by
    obtain ⟨n,hq,hn⟩ := (hl _).mpr ⟨_,hj,rfl⟩
    exact ⟨hq,(G.iff _).mp ⟨_,hn⟩⟩
  let F := Terminal.plain en L (fun j hj i =>
    ⟨((hh j hj).1 i).1.le,(((hh j hj).1 i).2.trans H.small).le⟩)
  refine ⟨_,F.uniform,F.sound H ?_ ?_,?_⟩
  · intro j hj
    obtain ⟨z,hz,he⟩ := (hh _ hj).2
    exact cover_of_member H (H.upper (fun i => (he i).le) hz)
  · intro X hi x hx j hj _ he
    obtain ⟨z,hz,hl'⟩ := (hh _ hj).2
    exact H.inside hi ⟨hx,strict H.upper hz fun i => (hl' i).trans_le (he i)⟩
  intro X x hx
  obtain ⟨z,hz,he⟩ := Necessity.below_interior hx.2
  choose q hq hq' using fun i => fraction_between (he i)
  obtain ⟨n,hn⟩ := G.complete (q := q) hz hq
  have hp : PositiveBelow β (point q) := fun i =>
    ⟨(nonnegative H.generated hz i).trans_lt (hq i),(hq' i).trans (hx.1 i).2⟩
  obtain ⟨j,hj,he'⟩ := (hl q).mp ⟨_,hp,hn⟩
  apply F.presents M P X (fun i => (hx.1 i).1) (j := j) hj (fun _ h => (Bool.false_ne_true h).elim)
  change point (L.item j) ≤ x
  rw [he']; exact fun i => (hq' i).le

theorem reserve_piece (H : Data h β true D) (M : Meter I A) (P : Meter J C)
    (hr : ReserveList h (D.U .S)) : Piece M P false h β true D .S := by
  obtain ⟨Q,hQ,hb,he⟩ := hr
  obtain ⟨L,hl⟩ := License.enumerate (License.zero d) hQ
  have hh (j) (hj : L.ok j) : Q (L.item j) := (hl _).mpr ⟨_,hj,rfl⟩
  let F := Terminal.plain false L (fun j hj i =>
    ⟨(hb _ (hh _ hj) i).1,((hb _ (hh _ hj) i).2.trans (H.below.trans H.small).le)⟩)
  have hm (j) (hj : L.ok j) : point (L.item j) ∈ D.U .S := by
    rw [he]; exact ⟨hb _ (hh _ hj),_,hh _ hj,le_rfl⟩
  refine ⟨_,F.uniform,F.sound H ?_ ?_,?_⟩
  · intro j hj
    exact cover_of_member H (H.boxed (.inl rfl) (hm j hj)).2
  · intro X _ x hx j hj _ hq
    exact H.ofS rfl (he.symm ▸ (show x ∈ {x | x ∈ box d h ∧ ∃ q, Q q ∧ point q ≤ x}
      from ⟨hx,_,hh _ hj,hq⟩))
  rw [he]
  rintro x ⟨hx,q,hq,hq'⟩
  obtain ⟨j,hj,rfl⟩ := (hl q).mp hq
  exact F.presents M P .S (fun i => (hx i).1) (j := j) hj (fun _ h => (Bool.false_ne_true h).elim) hq'

end Offerings

end Attainable
end
