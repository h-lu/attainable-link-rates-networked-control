module

public import RateReview.Proofs.Finite.Periods

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Automata
open Effective


open QE

def bill (p : Plant) (z : Devices × Window) :=
  costCode (p,formalTable p (z.1,z.2.2.1+z.2.2.2)) z.2

def passes (i : ℕ) (z : Loop) :=
  repeats (plantPart i) z ∧ ∀ j ∈ List.range (plantPart i).links.length,
    under (bill (plantPart i) (z.1,j,z.2))
      (oneLog (mulF (natF z.2.2) ((pricePart i).getD j (0,0))))

def passesCap (i : ℕ) (z : Loop × LogCode) :=
  passes i z.1 ∧ ∀ j ∈ List.range (plantPart i).links.length,
    ∀ u < z.1.2.1+z.1.2.2, ∀ n < z.1.2.1+z.1.2.2+1, n = 0 ∨
      under (bill (plantPart i) (z.1.1,j,u,n))
        (oneLog (mulF (natF n) ((pricePart i).getD j (0,0))) ++ z.2)

@[fun_prop] theorem pr_bill : Primrec (fun t : Plant × Devices × Window => bill t.1 t.2) := by
  unfold bill; fun_prop

@[fun_prop] theorem pr_passes :
    PrimrecPred (fun t : ℕ × Loop => passes t.1 t.2) := by unfold passes; fun_prop

@[fun_prop] theorem pr_passesCap :
    PrimrecPred (fun t : ℕ × Loop × LogCode => passesCap t.1 t.2) := by unfold passesCap; fun_prop

variable {p : Plant} {D : Devices} {a m i : ℕ} {c : LogCode}

theorem bill_eq (hp : Valid p) (D : Devices) (e : Edge p) (u n : ℕ) :
    logValue (bill p (D,e.val,u,n)) = blockCost (cost (protocol p D) e) u n :=
  (agree_initial p (u+n) (output p D)).costCode hp e le_rfl

theorem passes_iff (hi : Input i) :
    passes i (D,a,m) ↔ repeats (plantPart i) (D,a,m) ∧
      Meets (protocol (plantPart i) D) (inputRate i) := by
  refine and_congr_right fun h => ?_
  rw [Meets,and_iff_right hi.2.2]
  apply forall_range
  intro e
  rw [under,bill_eq hi.1,oneLog_val,rat_mulF,Rat.cast_mul,natF_val,h.rate hi.1,
    average,div_le_iff₀ (Nat.cast_pos.mpr h.1 : (0 : ℝ) < m),mul_comm (m : ℝ)]
  rfl

theorem passesCap_iff (hi : Input i) :
    passesCap i ((D,a,m),c) ↔
      (repeats (plantPart i) (D,a,m) ∧ Meets (protocol (plantPart i) D) (inputRate i)) ∧
      Bucket (protocol (plantPart i) D) (inputRate i) (logValue c) := by
  dsimp only [passesCap]
  rw [passes_iff hi]
  refine and_congr_right fun h => ?_
  unfold Bucket
  apply forall_range
  intro e
  simp only [under,bill_eq hi.1,Burst.log_append,oneLog_val,rat_mulF,Rat.cast_mul,natF_val]
  constructor
  · intro ht
    have hr := h.2.2 e
    rw [h.1.rate hi.1] at hr
    exact periodic_cap h.1.1 (h.1.periodic e) hr (fun u hu n hn hp =>
      (ht _ hu _ hn).resolve_left hp.ne')
  · intro h u _ n _
    rcases Nat.eq_zero_or_pos n with hz | hn
    · exact Or.inl hz
    exact Or.inr (h _ _ hn)

theorem Simulates.meets {s : Protocol p} (h : Simulates D s) {R : Budget p} (hm : Meets s R) :
    Meets (protocol p D) R := by simpa only [Meets,h.cost] using hm

theorem Simulates.bucket {s : Protocol p} (h : Simulates D s) {R : Budget p} {B : ℝ}
    (hb : Bucket s R B) : Bucket (protocol p D) R B := by
  simpa only [Bucket,h.cost] using hb

theorem ordinary_device (hi : Input i) (τ : Row) :
    FeasibleInput τ .S i ↔
      ∃ z : Loop, passes i z ∧ Safe (plantPart i) τ (protocol (plantPart i) z.1) := by
  constructor
  · rintro ⟨s,⟨r,hr,hs⟩,hm,hk⟩
    obtain ⟨D,hD⟩ := complete hi.1 hk hs.1
    obtain ⟨a,m,ht⟩ := repeats_exists (plantPart i) D
    exact ⟨(D,a,m),(passes_iff hi).mpr ⟨ht,hD.meets hm⟩,r,hr,hD.safe hi.1 hs⟩
  · rintro ⟨⟨D,a,m⟩,ht,hs⟩
    exact ⟨_,hs,((passes_iff hi).mp ht).2,finite _ _⟩

theorem burst_device (hi : Input i) (τ : Row) (b : Excess) :
    burstYes τ .S b i ↔ ∃ z : Loop × LogCode, allowedCode b z.2 ∧ passesCap i z ∧
      Safe (plantPart i) τ (protocol (plantPart i) z.1.1) := by
  constructor
  · rintro ⟨s,B,hB,⟨⟨r,hr,hs⟩,hm,hk⟩,hb⟩
    obtain ⟨c,hc,hb⟩ := chooseBound hB hb
    obtain ⟨D,hD⟩ := complete hi.1 hk hs.1
    obtain ⟨a,m,ht⟩ := repeats_exists (plantPart i) D
    exact ⟨((D,a,m),c),hc,(passesCap_iff hi).mpr ⟨⟨ht,hD.meets hm⟩,hD.bucket hb⟩,
      r,hr,hD.safe hi.1 hs⟩
  · rintro ⟨⟨⟨D,a,m⟩,c⟩,hc,ht,hs⟩
    obtain ⟨⟨_,hm⟩,hb⟩ := (passesCap_iff hi).mp ht
    exact ⟨_,_,hc,⟨hs,hm,finite _ _⟩,hb⟩

end Automata

end Attainable
end
