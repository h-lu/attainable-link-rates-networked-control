module

public import RateReview.Proofs.Guard.Cost

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Guard
open Design Effective Signal Storage Wire


open Score Geometry

variable {I A : Type} [Fintype I] [Fintype A]
  {P n : ℕ} {c : LogCode} {p : Plant} {Y : Kind}
  (D : Machine I A (1/4))

def nominal : Program (Option Unit) (Option A) I :=
  fun x => sweep D (decide (x=none))

omit [Fintype A] in
theorem nominal_pass {u : ℕ → Option Unit} (h : Single u) :
    (nominal D).Pass n u 0 ↔ NeverHalts n := by
  have he (i) : decide (u i = none) = pulse i := by
    cases i <;> simp [h.1,h.2,pulse]
  have hx (f i) : (nominal D).high n u f i = (sweep D).high n pulse f i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Program.high,Program.high,ih,nominal,he]
  simpa only [Program.Pass,hx] using (sweep_iff D (n := n))

variable (R : Rates (logValue c))
omit [Fintype A] in
theorem nominal_iff (hc : 0 ≤ logValue c)
    (hw : Implements (test Unit).watch (impose (nominal D)) key P n p) :
    price p R ∈ burstRegion p .base Y (.fixed c) ↔ NeverHalts n := by
  constructor
  · intro h
    obtain ⟨u,d,hu,hd,hp⟩ := extract hw R h
    exact (nominal_pass D hu).mp (fun f i => (hp f i).trans (sub_le_sub_left hd.1 _))
  · intro h
    let u (i : ℕ) : Option Unit := if i=0 then none else some ()
    have hu : Single u := ⟨rfl,by simp [u]⟩
    exact realize hw R hc hu ⟨1,fun i hi => by simp [u,show i ≠ 0 by omega]⟩
      (fun _ _ _ => rfl) (show Gap .base 0 from ⟨le_rfl,zero_le_one,by simp⟩)
      ((nominal_pass D hu).mpr h)

theorem reserve_iff (hc : 0 ≤ logValue c)
    (hw : Implements (test (Option A)).watch (impose (attempt D)) key P n p) :
    price p R ∈ burstRegion p .reserve Y (.fixed c) ↔ Halts n := by
  constructor
  · intro h
    obtain ⟨u,d,hu,hd,hp⟩ := extract hw R h
    exact attempt_sound D hu.1 hu.2 (hd.2.2 rfl) hp
  · intro h
    obtain ⟨l,d,hd,hd',hp⟩ := attempt_complete D h
    have hu : Single (Storage.witness l) := ⟨rfl,by simp [Storage.witness]⟩
    refine realize hw R hc hu ⟨l.length+1,?_⟩ (fun _ _ _ => rfl)
      ⟨hd.le,hd',fun _ => hd⟩ hp
    rintro (_|i) hi
    · omega
    · simp [Storage.witness,List.getElem?_eq_none (by omega : l.length ≤ i)]

variable {shape : Plant → Prop}

def question : Attainable.Row → ℕ → Prop
  | .base => NeverHalts
  | .reserve => halts

theorem negative (τ) : ¬ ComputablePred (question τ) := by
  cases τ
  · exact undecidable_never
  · exact undecidable_halts

theorem instances (ha : Available shape) (hP : 2 ≤ P) (hc : 0 ≤ logValue c) (τ Y) :
    ∃ p : ℕ → Plant, Primrec p ∧ ∀ n, Valid (p n) ∧ CommonPeak (p n) P ∧
      shape (p n) ∧ (p n).links.length = 2 ∧
      (price (p n) R ∈ burstRegion (p n) τ Y (.fixed c) ↔ question τ n) := by
  obtain ⟨I,A,_,_,_,⟨D⟩⟩ := exists_machine (by norm_num : (0:ℚ) < 1/4)
  cases τ with
  | base =>
    obtain ⟨p,hp,h⟩ := assemble ha graph (test Unit).watch (impose (nominal D)) key hP
    refine ⟨p,hp,fun n => ?_⟩
    obtain ⟨hs,hw⟩ := h n
    exact ⟨hw.valid,hw.common,hs,by rw [hw.graph]; rfl,nominal_iff D R hc hw⟩
  | reserve =>
    obtain ⟨p,hp,h⟩ := assemble ha graph (test (Option A)).watch (impose (attempt D)) key hP
    refine ⟨p,hp,fun n => ?_⟩
    obtain ⟨hs,hw⟩ := h n
    exact ⟨hw.valid,hw.common,hs,by rw [hw.graph]; rfl,reserve_iff D R hc hw⟩

theorem nonuniform {goal : Plant → Prop} (ha : Available shape)
    (hm : ∀ p, Valid p → shape p → goal p) : NoUniformBases goal := by
  intro P c hP hc hg τ Y
  rintro ⟨f,hf,hf'⟩
  obtain ⟨R⟩ := exists_rates hc (hg.trans_le (gap_le_one hP))
  obtain ⟨l,hl⟩ := Transfer.price_codes 2 (fun i => R.q (decide (i=1))) (fun i => R.pos _)
  obtain ⟨p,hp,h⟩ := instances R ha hP hc.le τ Y
  apply negative τ
  have hi := hf.comp (Primrec.encode.comp hp).to_comp
  apply (preimage pr_accepts.computablePred
    (hi.pair (.const (2,c,l)))).of_eq
  intro i
  obtain ⟨hv,hpeak,hs,he,hq⟩ := h i
  have hf'' := hf' (Encodable.encode (p i))
  rw [read_encode] at hf''
  have ha' := accepts_iff (hf'' hv hpeak (hm _ hv hs)) l
  rw [he,and_iff_right (hl _ he).1,(hl _ he).2] at ha'
  exact ha'.trans hq

end Guard

end Attainable
end
