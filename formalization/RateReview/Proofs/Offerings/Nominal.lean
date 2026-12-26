module

public import RateReview.Proofs.Offerings.Support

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

theorem nominal_piece (H : Data h β true D) (N : Score.Machine I A (1/4)) {internal : Bool}
    (Q : Support h β D.K internal P) (hl : NominalList h D internal) :
    Piece (convert N) P true h β true D .S := by
  obtain ⟨L,hL,hq,he⟩ := hl
  obtain ⟨V,hV⟩ := License.enumerate (License.zero d,0) hL
  have hh (j) (hj : V.ok j) : L (V.item j) := (hV _).mpr ⟨_,hj,rfl⟩
  have hb (j) (hj : V.ok j) := (hq _ (hh j hj)).1
  have hc := Computable.fst.comp V.pi.to_comp
  let F : Terminal d true := {
    ok := V.ok
    bid j := (V.item j).1
    active := true
    debt j := ((V.item j).2,Q.code (V.item j).1,Q.fee (V.item j).1)
    ca := V.po.computablePred
    cb := hc
    cd := (Computable.snd.comp V.pi.to_comp).pair
      ((Q.cc.comp hc).pair (Q.cf.comp hc))
    enabled := fun _ => rfl
    unit := fun j hj i => ⟨(hb j hj i).1,(H.location (hb j hj) i).le.trans H.small.le⟩ }
  refine ⟨_,F.uniform,F.sound H ?_ ?_,?_⟩
  · intro j hj n hn hp
    obtain ⟨z,hz,hz'⟩ := Q.valid _ (hb j hj) (hq _ (hh j hj)).2 n hn (hp rfl).2
    exact ⟨z,in_extend hz,hz'⟩
  · intro X _ x hx j hj hp hle
    have hn := (Gauge.halting N (V.item j).2).mp (fun t => (hp t rfl).1)
    apply H.ofS rfl
    rw [he]
    exact ⟨hx,_,hh j hj,hn,hle⟩
  rw [he]
  rintro x ⟨hx,z,hz,hn,hle⟩
  obtain ⟨j,hj,rfl⟩ := (hV z).mp hz
  have hu : point (V.item j).1 ∈ D.U .S := by
    rw [he]
    exact ⟨hb j hj,_,hz,hn,le_rfl⟩
  have hk := (H.boxed (.inl rfl) hu).2
  refine F.presents (convert N) P .S (fun i => (hx i).1) (j := j) hj (fun t _ => ?_) hle
  exact ⟨(Gauge.halting N _).mpr hn t,Q.complete _ (hb _ hj) hk t⟩

theorem nominal (H : Data h β true D) (N : Score.Machine I A (1/4))
    (hl : NominalList h D true ∨
      (NominalList h D false ∧ (RationalPolyhedral D.K ∨ FastDistance h D.K))) :
    ∃ J C : Type, ∃ _ : Fintype J, ∃ _ : Fintype C, ∃ P : Meter J C,
      Piece (convert N) P true h β true D .S := by
  rcases hl with hi|⟨he,hp|hf⟩
  · exact ⟨Unit,Unit,inferInstance,inferInstance,trivialMeter,nominal_piece H N (basic ..) hi⟩
  · exact ⟨Unit,Unit,inferInstance,inferInstance,trivialMeter,
      nominal_piece H N (basic ..) (prune H hp he)⟩
  obtain ⟨Q⟩ := detector hf
  obtain ⟨hr⟩ := external H hf.1 Q
  exact ⟨Q.I,Q.A,inferInstance,inferInstance,Q.meter,nominal_piece H N hr he⟩

end Offerings

end Attainable
end
