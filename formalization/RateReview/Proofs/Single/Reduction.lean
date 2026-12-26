module

public import RateReview.Proofs.Single.Safe
public import RateReview.Proofs.Range.Lists
public import RateReview.Proofs.Transfer.Graph

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score

open Cell

variable {I A : Type} [Fintype I] [Fintype A] {g : Net}
  {D : Machine I A (1/4)} {B : Body I} {L : Link g}
  {p : Plant} {P n : ℕ} (h : Compiled (plan D B L) P n p) {s : Protocol p}

open Transfer Necessity

theorem halts_of_rate {τ : Row} {X : Kind} {R : Budget p}
    (hp : P = 2) (hr : R (paid h) < 1) (ha : R ∈ region p τ X) : Halts n := by
  obtain ⟨s,⟨r,hr',hs⟩,hm,_⟩ := ha
  by_contra hn
  have he (t : ℕ) (_ : 0 ≤ t) : s.clock (paid h) t = 2 := by
    have h₁ := demand_size h (hs.mono hr'.one_le) hn t
    exact le_antisymm ((hs.1.1 _ _).2.trans_eq ((h.common.2 _).trans hp)) h₁
  have hh := hm.2 (paid h)
  rw [rate_eq_of_constant hs.1 _ _ _ he] at hh
  norm_num at hh
  exact hr.not_ge hh

include h in
theorem feasible_of_halts (hn : Halts n) (X : Kind) {R : Budget p} (hr : 0 ≤ R) :
    R ∈ region p .reserve X := by
  obtain ⟨l,hl⟩ := D.minus_neg _ hn
  have hm : Meets (witness h l) R := ⟨hr,fun e => by rw [rate_zero]; exact hr e⟩
  exact ⟨_,safe_word h hl,hm,(finite h l).allKinds h.valid (legal h l) hm X⟩

def Available (shape : Plant → Prop) :=
  ∀ (I : Type) [Fintype I], ∃ B : Body I, ∀ {A : Type} [Fintype A] {g : Net}
    {D : Machine I A (1/4)} {L : Link g} {n : ℕ} {p : Plant},
      Compiled (plan D B L) 2 n p → shape p

theorem valid_body : Available Valid := by
  intro I _
  exact ⟨polyBody I,fun h => h.valid⟩

theorem poly_body : Available Polytope := by
  intro I _
  refine ⟨polyBody I,?_⟩
  intro A _ g D L n p h
  exact h.polytope poly_interior poly_hull

theorem ell_body : Available Ellipsoid := by
  intro I _
  refine ⟨roundBody I,?_⟩
  intro A _ g D L n p h
  have hp : 0 < (limit I : ℝ) := lt_of_lt_of_le (by norm_num) (limit_range I).1
  exact h.ellipsoid (energy_quad I) energy_pos (Rat.cast_pos.mp hp) (fun _ => Iff.rfl)

theorem halt_reduction {T : ℕ → Prop} (hT : Sigma1 T) :
    ∃ f, Primrec f ∧ ∀ n, T n ↔ Halts (f n) := by
  obtain ⟨r,hr,h⟩ := hT
  obtain ⟨f,hf,he⟩ := halts_index ((re_exists hr).of_eq fun n => (h n).symm)
  refine ⟨_,hf,fun n => ?_⟩
  exact not_iff_not.mp (he n).symm

variable {shape : Plant → Prop}

theorem reduce {V : Plant → Prop} (L : Link g) (hb : Available shape)
    (R : ∀ p, Budget p) (hr : ∀ p, 0 ≤ R p) (X : Kind)
    (hR : ∀ p : Plant, OnGraph g p → ∀ e : Edge p, e.val = L.e.val → R p e < 1)
    (hV : ∀ p, OnGraph g p → V p) :
    Hard Sigma1 (fun n => V (readPlant n)) (fun n => R (readPlant n) ∈
      region (readPlant n) .reserve X) (fun n => shape (readPlant n)) := by
  obtain ⟨I,A,_,_,_,⟨M⟩⟩ := exists_machine (by norm_num : (0:ℚ) < 1/4)
  obtain ⟨B,hB⟩ := hb I
  obtain ⟨p,hp,he⟩ := Design.compile (ready M B L) (le_refl 2)
  intro T hT
  obtain ⟨f,hf,hf'⟩ := halt_reduction hT
  refine ⟨fun i => Encodable.encode (p (f i)),(Primrec.encode.comp (hp.comp hf)).to_comp,fun i => ?_⟩
  dsimp only
  rw [Effective.read_encode,hf']
  have h := he (f i)
  have hg : OnGraph g (p (f i)) := ⟨h.valid,h.common,h.net⟩
  exact ⟨hV _ hg,hB h,fun ha => feasible_of_halts h ha X (hr _),
    halts_of_rate h rfl (hR _ hg _ rfl)⟩

theorem one (hb : Available shape) : OneEdge shape := by
  intro g hg hne hns
  let e : Fin g.links.length := ⟨0,List.length_pos_iff.mpr hne⟩
  have hu (i : Fin g.links.length) (he : g.links.get i = g.links.get e) : i = e := by
    by_contra hn
    apply hns
    refine ⟨i.val,e.val,⟨i.isLt,e.isLt,fun h => hn (Fin.ext h)⟩,.inl ?_⟩
    rw [ends,ends,Effective.getD_fin _ _ i,Effective.getD_fin _ _ e,he]
  exact reduce ⟨e,hg,hu⟩ hb (fun _ => 0) (fun _ => le_rfl) .S
    (fun _ _ _ _ => zero_lt_one) (fun _ h => h)

theorem independent (hb : Available shape) : IndependentLevels shape :=
  independent_of_one (one hb)

theorem pair_finite (hb : Available shape) (hg : GraphOK g)
    (hne : g.links ≠ []) (hnd : g.links.Nodup) (a b : ℕ) :
    Hard Sigma1 (fun n => OnGraph g (readPlant n))
      (fun n => (fun e : Edge (readPlant n) => (pairPrice a b e.val : ℝ)) ∈
        region (readPlant n) .reserve .S) (fun n => shape (readPlant n)) := by
  let e : Fin g.links.length := ⟨0,List.length_pos_iff.mpr hne⟩
  refine reduce ⟨e,hg,fun _ h => hnd.get_inj_iff.mp h⟩ hb
    (fun p e => (pairPrice a b e.val : ℝ)) ?_ .S ?_ (fun _ h => h)
  · intro p i
    change (0:ℝ) ≤ (pairPrice a b i.val : ℝ)
    unfold pairPrice
    split <;> norm_num
  · intro p _ i _
    unfold pairPrice
    split <;> norm_num

end Single

end Attainable
end
