module

public import RateReview.Proofs.Frame.Emission

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Frame
open Effective Grid Wire Library Branch

variable {S A : Type} {E : Screen S} {D : Law S A E}
  {C : Clock} {z : ℕ → Tick C A} {u : ℕ → Option A}
  {t j k i m n N : ℕ} {a b : A} {x y : Option A} {f : ℕ → A}


def last (C : Clock) : Fin C.span := ⟨C.span-1,by have := C.pos; omega⟩

theorem end_eq (C : Clock) : (last C).val+1=C.span := Nat.sub_add_cancel C.pos

def Block (z : ℕ → Tick C A) (t : ℕ) (a : A) (x : Option A) :=
  ∀ i : Fin C.span, z (t+i.val) = .row i a x

theorem Block.final (h : Block z t a x) :
    z (t+(last C).val) = .row (last C) a x := h _

theorem Block.close (h : Block z t a x) : (z (t+(last C).val)).close := by
  rw [h.final]; exact end_eq _

theorem Block.count_eq (h : Block z t a x) (hi : i < C.span) :
    count z (t+i) = count z t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hc : ¬(z (t+i)).close := by
      rw [h ⟨i,by omega⟩]
      exact hi.ne
    rw [← Nat.add_assoc,count,ite_eq_right hc,Nat.add_zero,ih (by omega)]

theorem Block.next_count (h : Block z t a x) :
    count z (t+C.span) = count z t + 1 := by
  rw [show t+C.span=t+(last C).val+1 by have := end_eq C; omega,
    count,ite_eq_left h.close,h.count_eq (last C).isLt]

theorem prior_tick (hv : Valid z) {l : Fin C.span} (h : z t = .row l a x) :
    0 < t ∧ Follows (z (t-1)) (.row l a x) := by
  cases t with
  | zero => rw [hv.first] at h; cases h
  | succ t => exact ⟨Nat.succ_pos _,by rw [← h]; exact hv.step _⟩

theorem earlier (hv : Valid z) {l : Fin C.span} (h : z t = .row l a x) (hi : 0 < l.val) :
    ∃ (s : ℕ) (i : Fin C.span), t=s+1 ∧ i.val+1 = l.val ∧ z s = .row i a x := by
  obtain ⟨ht,hf⟩ := prior_tick hv h
  cases he : z (t-1) with
  | wait j => rw [he,Follows] at hf; omega
  | row i b y =>
    rw [he,Follows] at hf
    obtain ⟨h1,rfl,rfl⟩ := hf.resolve_left (by omega)
    exact ⟨_,_,(Nat.sub_add_cancel ht).symm,h1.symm,he⟩

theorem row_prefix (hv : Valid z) {l : Fin C.span} (h : z t = .row l a x) :
    ∃ s, t=s+l.val ∧ ∀ i : Fin C.span, i.val ≤ l.val → z (s+i.val) = .row i a x := by
  induction t using Nat.strong_induction_on generalizing l with
  | ind t ih =>
    by_cases hl : l.val=0
    · refine ⟨t,by omega,fun i hi => ?_⟩
      rw [show i=l from Fin.ext (by omega),hl,Nat.add_zero,h]
    obtain ⟨s,j,rfl,hj,he⟩ := earlier hv h (by omega)
    obtain ⟨k,hk,hh⟩ := ih _ (by omega) he
    refine ⟨k,by omega,fun i hi => ?_⟩
    rcases hi.eq_or_lt with he'|hi
    · rw [show i=l from Fin.ext he',show k+l.val=s+1 by omega,h]
    exact hh _ (by omega)

theorem closing (hv : Valid z) (hc : (z t).close) :
    ∃ s a x, Block z s a x ∧ t=s+(last C).val := by
  cases he : z t with
  | wait j => rw [he] at hc; cases hc
  | row i a x =>
    rw [he] at hc
    change i.val+1=C.span at hc
    obtain ⟨s,hs,hh⟩ := row_prefix hv he
    exact ⟨s,a,x,fun l => hh _ (by omega),by have := end_eq C; omega⟩

theorem get_block (hv : Valid z) (hl : Live z) (he : Emits z u) (k) :
    ∃ s a, Block z s a (u k) ∧ count z s = k := by
  obtain ⟨t,ht,rfl⟩ := at_count hl k
  obtain ⟨s,a,x,hb,rfl⟩ := closing hv ht
  have hh := he _ ht
  rw [hb.final] at hh
  exact ⟨s,a,hh.symm ▸ hb,(hb.count_eq (last C).isLt).symm⟩

theorem Block.prior (hb : Block z t a (some b)) (hv : Valid z) :
    ∃ s x, Block z s b x ∧ t=s+C.span := by
  obtain ⟨ht,hf⟩ := prior_tick hv (hb ⟨0,C.pos⟩)
  change Follows (z (t-1)) (.row ⟨0,C.pos⟩ a (some b)) at hf
  cases he : z (t-1) with
  | wait i => rw [he,Follows] at hf; cases hf.2.2
  | row i c x =>
    rw [he,Follows] at hf
    have h := hf.resolve_right (fun h => Nat.succ_ne_zero _ h.1.symm)
    obtain rfl := Option.some.inj h.2.2
    obtain ⟨s,hs,hh⟩ := row_prefix hv he
    change 0 < t at ht
    exact ⟨s,x,fun l => hh _ (by omega),by omega⟩

theorem Block.unique (hb : Block z t a x) (hc : Block z j b y)
    (he : count z t = count z j) : t=j ∧ a=b ∧ x=y := by
  have hh := index_unique hb.close hc.close ((hb.count_eq (last C).isLt).trans
    (he.trans (hc.count_eq (last C).isLt).symm))
  obtain rfl := Nat.add_right_cancel hh
  exact ⟨rfl,(Tick.row.inj (hb.final.symm.trans hc.final)).2⟩

theorem first (hv : Valid z) (hl : Live z) (he : Emits z u) : u 0 = none := by
  obtain ⟨s,a,hb,hs⟩ := get_block hv hl he 0
  cases hh : u 0 with
  | none => rfl
  | some b =>
    rw [hh] at hb
    obtain ⟨t,x,ht,rfl⟩ := hb.prior hv
    rw [ht.next_count] at hs
    contradiction

def Series (z : ℕ → Tick C A) (s N : ℕ) (f : ℕ → A) :=
  ∀ i < N, Block z (s+i*C.span) (f i) (launch f i)

theorem series (hv : Valid z) (hl : Live z) (he : Emits z u)
    (hs : Segment u k N f) : ∃ s, Series z s N f := by
  obtain ⟨s,a,hb,hc⟩ := get_block hv hl he k
  have key (i) (hi : i ≤ N) : ∃ b,
      Block z (s+i*C.span) b (launch f i) ∧ count z (s+i*C.span) = k+i := by
    induction i with
    | zero => rw [hs.1] at hb; simp only [zero_mul,add_zero]; exact ⟨_,hb,hc⟩
    | succ i ih =>
      obtain ⟨b,hb,hc⟩ := ih (by omega)
      obtain ⟨t,c,ht,ht'⟩ := get_block hv hl he (k+(i+1))
      rw [hs.2 _ hi] at ht
      obtain ⟨r,x,hr,rfl⟩ := ht.prior hv
      rw [hr.next_count] at ht'
      obtain ⟨rfl,_,_⟩ := hr.unique hb (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact ⟨_,ht,by rw [hr.next_count]; omega⟩
  refine ⟨s,fun i hi => ?_⟩
  obtain ⟨b,hb,hc⟩ := key i hi.le
  obtain ⟨t,c,ht,ht'⟩ := get_block hv hl he (k+(i+1))
  rw [hs.2 _ hi] at ht
  obtain ⟨r,x,hr,rfl⟩ := ht.prior hv
  rw [hr.next_count] at ht'
  obtain ⟨_,rfl,_⟩ := hr.unique hb (by omega)
  exact hb

end Frame

end Attainable
end
