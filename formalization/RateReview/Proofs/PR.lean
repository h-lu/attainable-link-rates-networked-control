module

public import RateReview.Proofs.LogArithmetic
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace PR
open Primrec


attribute [fun_prop] Primrec PrimrecPred
attribute [fun_prop] Primrec.const Primrec.comp Primrec.fst Primrec.snd Primrec.pair
  Primrec.ite Primrec.list_range Primrec.list_reverse Primrec.list_length Primrec.list_head?
  Primrec.list_tail Primrec.list_flatten Primrec.option_isSome Primrec.option_some
  Primrec.succ Primrec.encode Primrec.decode Primrec.ofNat Primrec.unpair
  PrimrecPred.comp PrimrecPred.decide PrimrecPred.not PrimrecPred.and PrimrecPred.or

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

@[fun_prop] theorem ident : Primrec (fun a : α => a) := Primrec.id

@[fun_prop] theorem propConst (p : Prop) : PrimrecPred (fun _ : α => p) :=
  ⟨fun _ => Classical.propDecidable p, Primrec.const (decide p)⟩

@[fun_prop] theorem nadd : Primrec (fun p : ℕ × ℕ => p.1 + p.2) := nat_add

@[fun_prop] theorem nsub : Primrec (fun p : ℕ × ℕ => p.1 - p.2) := nat_sub

@[fun_prop] theorem nmul : Primrec (fun p : ℕ × ℕ => p.1 * p.2) := nat_mul

@[fun_prop] theorem ndiv : Primrec (fun p : ℕ × ℕ => p.1 / p.2) := nat_div

@[fun_prop] theorem nmod : Primrec (fun p : ℕ × ℕ => p.1 % p.2) := nat_mod

@[fun_prop] theorem npow : Primrec (fun p : ℕ × ℕ => p.1 ^ p.2) := Effective.pr_pow

@[fun_prop] theorem nle : PrimrecPred (fun p : ℕ × ℕ => p.1 ≤ p.2) := nat_le

@[fun_prop] theorem nlt : PrimrecPred (fun p : ℕ × ℕ => p.1 < p.2) := nat_lt

@[fun_prop] theorem equal : PrimrecPred (fun p : α × α => p.1 = p.2) := Primrec.eq

@[fun_prop] theorem neq : PrimrecPred (fun p : α × α => p.1 ≠ p.2) := PrimrecPred.not equal

@[fun_prop] theorem append : Primrec (fun p : List α × List α => p.1 ++ p.2) := list_append

@[fun_prop] theorem cons : Primrec (fun p : α × List α => p.1 :: p.2) := list_cons

@[fun_prop] theorem take : Primrec (fun p : ℕ × List α => p.2.take p.1) := list_take

@[fun_prop] theorem drop : Primrec (fun p : ℕ × List α => p.2.drop p.1) := list_drop

@[fun_prop] theorem getOpt : Primrec (fun p : List α × ℕ => p.1[p.2]?) := list_getElem?

@[fun_prop] theorem getOptD : Primrec (fun p : Option α × α => p.1.getD p.2) := option_getD

@[fun_prop] theorem pairNat : Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := Primrec₂.natPair

@[fun_prop] theorem getD : Primrec (fun p : List α × ℕ × α => p.1.getD p.2.1 p.2.2) := by
  exact option_getD.comp (list_getElem?.comp fst (fst.comp snd)) (snd.comp snd)

@[fun_prop] theorem map {f : α → List β} {g : α → β → γ} (hf : Primrec f)
    (hg : Primrec (fun p : α × β => g p.1 p.2)) :
    Primrec (fun a => (f a).map (g a)) := list_map hf hg

@[fun_prop] theorem flatMap {f : α → List β} {g : α → β → List γ} (hf : Primrec f)
    (hg : Primrec (fun p : α × β => g p.1 p.2)) :
    Primrec (fun a => (f a).flatMap (g a)) := list_flatMap hf hg

@[fun_prop] theorem foldr {f : α → List β} {g : α → γ} {h : α → β → γ → γ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec (fun p : α × β × γ => h p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (f a).foldr (h a) (g a)) :=
  list_foldr (h := fun a t => h a t.1 t.2) hf hg hh


@[fun_prop] theorem foldl {f : α → List β} {g : α → γ} {h : α → γ → β → γ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec (fun p : α × γ × β => h p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (f a).foldl (h a) (g a)) :=
  list_foldl (h := fun a t => h a t.1 t.2) hf hg hh

@[fun_prop] theorem iterate {f : α → ℕ} {g : α → β} {h : α → β → β}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec (fun p : α × β => h p.1 p.2)) :
    Primrec (fun a => (h a)^[f a] (g a)) := nat_iterate hf hg hh

@[fun_prop] theorem forall_mem {f : α → List β} {g : α → β → Prop} (hf : Primrec f)
    (hg : PrimrecPred (fun p : α × β => g p.1 p.2)) :
    PrimrecPred (fun a => ∀ b ∈ f a, g a b) := by
  have h : PrimrecRel (fun b a => g a b) := hg.comp (snd.pair fst)
  exact h.forall_mem_list.comp hf .id

@[fun_prop] theorem exists_mem {f : α → List β} {g : α → β → Prop} (hf : Primrec f)
    (hg : PrimrecPred (fun p : α × β => g p.1 p.2)) :
    PrimrecPred (fun a => ∃ b ∈ f a, g a b) := by
  have h : PrimrecRel (fun b a => g a b) := hg.comp (snd.pair fst)
  exact h.exists_mem_list.comp hf .id

@[fun_prop] theorem forall_lt {f : α → ℕ} {g : α → ℕ → Prop} (hf : Primrec f)
    (hg : PrimrecPred (fun p : α × ℕ => g p.1 p.2)) :
    PrimrecPred (fun a => ∀ b < f a, g a b) :=
  (forall_mem (list_range.comp hf) hg).of_eq fun _ => by simp

@[fun_prop] theorem exists_lt {f : α → ℕ} {g : α → ℕ → Prop} (hf : Primrec f)
    (hg : PrimrecPred (fun p : α × ℕ => g p.1 p.2)) :
    PrimrecPred (fun a => ∃ b < f a, g a b) :=
  (exists_mem (list_range.comp hf) hg).of_eq fun _ => by simp

@[fun_prop] theorem pr_ofNat : Primrec Int.ofNat := by
  apply Primrec.encode_iff.mp
  exact nat_double

@[fun_prop] theorem pr_negSucc : Primrec Int.negSucc := by
  apply Primrec.encode_iff.mp
  exact nat_double_succ

@[fun_prop] theorem castNat : Primrec (fun x : ℕ => (x : ℤ)) := pr_ofNat

attribute [fun_prop] Effective.pr_pos

@[fun_prop] theorem castSub : Primrec (fun t : ℕ × ℕ => (t.1 : ℤ) - (t.2 : ℤ)) := by
  have h : Primrec (fun t : ℕ × ℕ => if t.2 ≤ t.1 then Int.ofNat (t.1 - t.2)
      else Int.negSucc (t.2-t.1-1)) := by fun_prop
  exact h.of_eq fun t => by split <;> simp only [Int.ofNat_eq_natCast,Int.negSucc_eq] <;> omega

@[fun_prop] theorem ineg : Primrec (fun x : ℤ => -x) :=
  (castSub.comp (Effective.pr_neg.pair Effective.pr_pos)).of_eq fun x => by omega

@[fun_prop] theorem iadd : Primrec (fun t : ℤ × ℤ => t.1 + t.2) := by
  have h : Primrec (fun t : ℤ × ℤ =>
      ((t.1.toNat + t.2.toNat : ℕ) : ℤ) - (((-t.1).toNat + (-t.2).toNat : ℕ) : ℤ)) :=
    castSub.comp (g := fun t : ℤ × ℤ => (t.1.toNat + t.2.toNat,(-t.1).toNat + (-t.2).toNat)) (by fun_prop)
  exact h.of_eq fun t => by omega

@[fun_prop] theorem isub : Primrec (fun t : ℤ × ℤ => t.1 - t.2) :=
  (iadd.comp (fst.pair (ineg.comp snd))).of_eq fun _ => (sub_eq_add_neg _ _).symm

@[fun_prop] theorem imul : Primrec (fun t : ℤ × ℤ => t.1 * t.2) := by
  have h : Primrec (fun t : ℤ × ℤ =>
      ((t.1.toNat * t.2.toNat + (-t.1).toNat * (-t.2).toNat : ℕ) : ℤ) -
        ((t.1.toNat * (-t.2).toNat + (-t.1).toNat * t.2.toNat : ℕ) : ℤ)) := by fun_prop
  apply h.of_eq
  intro t
  push_cast
  convert show _ = ((t.1.toNat : ℤ) - (-t.1).toNat) * ((t.2.toNat : ℤ) - (-t.2).toNat)
    from ?_ using 1
  · simp
  · ring

@[fun_prop] theorem ile : PrimrecPred (fun t : ℤ × ℤ => t.1 ≤ t.2) :=
  (show PrimrecPred (fun t : ℤ × ℤ => (t.1 - t.2).toNat = 0) by fun_prop).of_eq
    fun t => by omega

@[fun_prop] theorem ilt : PrimrecPred (fun t : ℤ × ℤ => t.1 < t.2) :=
  (show PrimrecPred (fun t : ℤ × ℤ => ¬ t.2 ≤ t.1) by fun_prop).of_eq fun _ => not_le



end PR

end Attainable
end
