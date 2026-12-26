module

public import RateReview.Proofs.Offerings.Interior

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

open Necessity QE

theorem product_sum (b : RatVec d) (F : Finset (Fin d)) :
    ∃ w : RatVec d → Fraction, Primrec w ∧
      ∀ q, (rat (w q) : ℝ) = ∑ i ∈ F, point b i * point q i := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => natF 0,.const _,by intro q; simp [natF,rat]⟩
  | @insert i F hi ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨fun q => addF (mulF (b i) (get i q)) (w q),?_,fun q => ?_⟩
    · exact pr_addF.comp ((pr_mulF.comp ((Primrec.const _).pair (pr_get i))).pair hw)
    rw [Finset.sum_insert hi,rat_addF,Rat.cast_add,he,rat_mulF,Rat.cast_mul]
    rfl

theorem pr_polyhedron (hK : RationalPolyhedral K) :
    PrimrecPred fun q : RatVec d => point q ∈ K := by
  obtain ⟨F,rfl⟩ := hK
  induction F with
  | nil => exact (PR.propConst True).of_eq fun _ => by simp
  | cons b F ih =>
    obtain ⟨w,hw,he⟩ := product_sum b.1 Finset.univ
    exact ((pr_rat_le.comp (hw.pair (Primrec.const b.2))).and ih).of_eq fun q => by
      rw [he]; simp only [mem_ofPred_eq,List.forall_mem_cons]

theorem filter_list {Y : Type} [Primcodable Y] (y : Y)
    {Q W : Y → Prop} (hQ : REPred Q) (hW : PrimrecPred W) : REPred fun z => Q z ∧ W z := by
  obtain ⟨L,hL⟩ := License.enumerate y hQ
  have hh : PrimrecPred fun z : Y × ℕ => L.ok z.2 ∧ L.item z.2 = z.1 ∧ W z.1 :=
    (L.po.comp .snd).and ((Primrec.eq.comp (L.pi.comp .snd) .fst).and (hW.comp .fst))
  exact (re_exists (P := fun z : Y × ℕ => L.ok z.2 ∧ L.item z.2 = z.1 ∧ W z.1)
    hh.computablePred).of_eq fun z => by
      simp only [hL,← and_assoc,exists_and_right]

theorem prune (H : Data h β true D) (hK : RationalPolyhedral D.K)
    (hl : NominalList h D false) : NominalList h D true := by
  obtain ⟨L,hL,hq,he⟩ := hl
  have hx : REPred fun z => L z ∧ point z.1 ∈ D.K :=
    filter_list (License.zero d,0) hL ((pr_polyhedron hK).comp .fst)
  refine ⟨_,hx,fun z hz => ⟨(hq _ hz.1).1,fun _ => hz.2⟩,?_⟩
  rw [he]
  ext x; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hx,z,hz,hn,hl⟩
    have hu : point z.1 ∈ D.U .S := by
      rw [he]; exact ⟨(hq _ hz).1,z,hz,hn,le_rfl⟩
    exact ⟨hx,z,⟨hz,(H.boxed (.inl rfl) hu).2⟩,hn,hl⟩
  rintro ⟨hx,z,hz,hn,hl⟩
  exact ⟨hx,z,hz.1,hn,hl⟩

end Offerings

end Attainable
end
