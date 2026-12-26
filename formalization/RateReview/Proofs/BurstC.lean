module

public import RateReview.Proofs.Programs

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


open Nat.Partrec

abbrev CappedProgram := Fraction × LogCode × Code

def readCapped (n : ℕ) := Denumerable.ofNat CappedProgram n

def capCheck (n : ℕ) (u : CappedProgram) :=
  validate (limit (plantPart n)) (capTest (capData n (u.1,u.2.1))) u.2.2

def certCheck (τ : Row) (b : Excess) (P : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let u := readCapped t.2.1
  domain P t.1 ∧ goodRadius τ u.1 ∧ allowedCode b u.2.1 ∧ capCheck t.1 u t.2.2.1 t.2.2.2

@[fun_prop] theorem pr_readCapped : Primrec readCapped := Primrec.ofNat _

@[fun_prop] theorem pr_capCheck :
    PrimrecPred (fun z : ℕ × CappedProgram × ℕ × ℕ => capCheck z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold capCheck validate; fun_prop

theorem pr_certCheck (τ : Row) (b : Excess) (P : ℕ) :
    PrimrecPred (certCheck τ b P) := by
  unfold certCheck; fun_prop

theorem capCheck_iff {n : ℕ} (hn : Input n) (u : CappedProgram) :
    (∀ m, ∃ s, capCheck n u m s) ↔
    ∃ f, Computes u.2.2 f ∧
      SafeAt (plantPart n) (coded (plantPart n) f) (rat u.1) ∧
      Bucket (coded (plantPart n) f) (inputRate n) (logValue u.2.1) := by
  rw [capCheck,validate_iff]
  apply exists_congr
  intro f
  exact and_congr_right fun _ => capTests_iff hn.1

theorem burst_C (P : ℕ) (τ : Row) (b : Excess) : BurstUpper τ .C b P := by
  refine ⟨certCheck τ b P,(pr_certCheck τ b P).computablePred,fun n => ?_⟩
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨⟨r,c⟩,s,hr,hc,hs,hk,hb⟩ := burst_witness h
    obtain ⟨d,hd⟩ := (computes_iff _).mp (serial_computable hk)
    have hcheck : ∀ m, ∃ a, capCheck n (r,c,d) m a := by
      apply (capCheck_iff hn.1 _).mpr
      exact ⟨_,hd,⟨coded_legal hn.1.1 _,fun m => (serial_safe hs.1 _ _).mpr (hs.2 m)⟩,
        (serial_bucket hs.1 _ _).mpr hb⟩
    refine ⟨Encodable.encode (r,c,d),fun m => ?_⟩
    obtain ⟨a,ha⟩ := hcheck m
    refine ⟨a,?_⟩
    simp only [certCheck,readCapped,Denumerable.ofNat_encode]
    exact ⟨hn,hr,hc,ha⟩
  · rintro ⟨j,h⟩
    obtain ⟨_,hn,hr,hc,_⟩ := h 0
    obtain ⟨f,hf,hs,hb⟩ := (capCheck_iff hn.1 (readCapped j)).mp (fun m => by
      obtain ⟨a,_,_,_,ha⟩ := h m
      exact ⟨a,ha⟩)
    exact ⟨hn,burst_of_witness hn.1 hr hc hs (coded_computable _ hf.computable) hb⟩

theorem burst_D (P : ℕ) (τ : Row) (b : Excess) : BurstUpper τ .D b P := by
  have he : (fun n => domain P n ∧ burstYes τ .C b n) =
      (fun n => domain P n ∧ burstYes τ .D b n) := by
    funext n
    apply propext
    refine and_congr_right fun h => ?_
    rw [burstYes,burstYes,same_computable _ P h.1.1 h.2]
  have h : Sigma3 (fun n => domain P n ∧ burstYes τ .C b n) := burst_C P τ b
  rw [he] at h
  exact h

end Effective

end Attainable
end
