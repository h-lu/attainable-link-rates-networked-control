module

public import RateReview.Proofs.Duo.Reduction

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Duo
open Effective Grid Wire Design Signal Rhythm

variable {g : Net} {K U : Type} [Fintype K] [Fintype U] {p : Plant} {s : Protocol p}
    {j : Bool → Link g} {i : Fin 2} {e : Link g} {t l m n a b : ℕ} {X : Kind}
    {f : Tape 2} {B : Amount} {S A : Type} {E : Screen S} {R : Law S A E}
    {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop} {shape : Plant → Prop}

open Merge Attainable.Frame
variable {F : Join g} {C : Clock}

theorem distinct (F : Join g) : F.port false ≠ F.port true :=
  fun h => F.diff (congrArg (src F.hg) h)

def load (F : Join g) (out : A → Token.Symbol) (hl : C.width = width E)
    (he : C.extra = C.width) : Load F C E A where
  len := hl
  ask y e := ask F.port (y.bind (Queue.shows out)) e
  bounds _ _ := bound ..
  active z hz e hu := by
    obtain ⟨b,rfl⟩ := hu
    have hb : z.bill = none := by
      cases z with
      | wait => rfl
      | row i a y =>
        simp only [Tick.fires,Merge.slot] at hz
        rw [Tick.bill,ite_eq_left (by have := C.positive; omega)]
    rw [hb,at_port (distinct F)]
    rfl

variable [Fintype A] {hl : C.width = width E} {he : C.extra = C.width}
    (W : Model (load F out hl he) R (Token.timer out) n p)

include W in
theorem join_low (h : Queue.Represents T R out) (ht : Space C (3/4))
    (ha : budget F.port p ∈ region p .reserve X) : Ternary.Branch T n := by
  obtain ⟨s,hs⟩ := ha
  have hw := Merge.works W hs.1
  let z := Merge.trace W.toChannel F s
  have hc : Achieves X (Frame.bill (Queue.shows out) z) Token.three := by
    apply window_price W.toChannel hs
    intro i t
    have hh := Merge.bound W.toChannel hw hs.1.legal (F.port (side i)) t
    change ask F.port ((z t).bill.bind (Queue.shows out)) (F.port (side i)) ≤ _ at hh
    rw [at_port (distinct F),ix_side] at hh
    rw [charge,← Realize.bits]
    exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (Realize.bound _ _).1)
      (Nat.cast_le.mpr hh)
  obtain ⟨hl',u,B,hu,hb⟩ := Queue.low he ht (Merge.obeys_time _ hw) hc
  obtain ⟨ho,⟨δ,hg,hp⟩,_⟩ := necessary W (Token.suitable out) hs.1 hl' hu
  exact Queue.recover h ho (Token.exact_of hp (hg.2.2 rfl)) hb

include W in
theorem join_safe {v : ℕ → A} (hv : R.Plays v) (ht : Token.Timed n (out ∘ v)) :
    Safe p .reserve ((load F out hl he).protocol R v W.toChannel) := by
  let L := load F out hl he
  refine W.secure (L.scheme.legal ..) (Token.gap C n)
    (fun r => L.lawful R v r W.toChannel hv) (Merge.clears W v) ?_
  intro r u t
  change (Merge.machine g C (Token.timer out)).high n
    (fun i => L.run R v r W.toChannel i F.key) u (t+1) none ≤ _
  rw [Merge.machine_high]
  have hh : (fun i => (L.run R v r W.toChannel i F.key).z) = stream C v :=
    funext fun i => L.sync R v r W.toChannel i _
  rw [hh]
  exact Token.pass C ht u t

include W in
theorem join_high (h : Queue.Represents T R out) (hx : X ≠ .S) (d : Ternary.Samples T X n) :
    budget F.port p ∈ region p .reserve X := by
  obtain ⟨V,hv,ho,hc⟩ := h.produce _ (Token.legal d)
  have hout : out ∘ V 0 = Token.write n d.data := funext fun i => by
    rw [Function.comp_apply,ho,zero_add]
  have ht : Token.Timed n (out ∘ V 0) := by rw [hout]; exact Token.timed n d.data
  have hh : Achieves X (Token.bill (out ∘ V 0)) Token.half := by
    rw [hout]; exact Token.affordable d
  refine attain W.toChannel (distinct F) hx ?_ (join_safe W (hv 0) ht) ?_ (Queue.high he hh)
  · intro e t
    change ask F.port _ (W.toChannel.link (W.toChannel.link.symm e)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  intro hx'
  exact Merge.algorithm W (hv _) ((hc (Token.effective n (d.effective hx'))).comp
    (.pair (.const 0) .id))

theorem shared_sink (ha : Geometry.Available shape) (F : Join g) : Realizes F.port shape := by
  intro S A _ _ E R out T hr
  obtain ⟨C,hl,he,⟨ht⟩⟩ := provision (by norm_num : (3/4:ℚ) < 1) (width E) _ (Nat.succ_pos _) le_rfl
  let L := load F out hl (he.trans hl.symm)
  obtain ⟨p,hp,hw⟩ := Merge.compile ha L R (Token.timer out)
  refine ⟨p,hp,fun n => ?_⟩
  obtain ⟨hs,hw⟩ := hw n
  exact ⟨⟨hw.valid,hw.common,hw.net⟩,hs,fun _ hx =>
    ⟨join_high hw hr hx,join_low hw hr ht⟩⟩

end Duo

end Attainable
end
