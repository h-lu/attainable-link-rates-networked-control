module

public import RateReview.Proofs.WindowTests

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


/-- A prefix test with any effective use function can be synchronized to its input length. -/
theorem sigma11_of_witness {P : ℕ → Prop} {u : ℕ × ℕ → ℕ}
    {T : ℕ × ℕ × List ℕ → Prop} (hu : Primrec u) (hT : PrimrecPred T)
    (he : ∀ i, P i ↔ ∃ f : Stream, ∀ m, T (i,m,initial f (u (i,m)))) : Sigma11 P := by
  let S (z : ℕ × List ℕ) := ∀ m < z.2.length,
    ¬u (z.1,m) ≤ z.2.length ∨ T (z.1,m,initial (table z.2) (u (z.1,m)))
  have hS : PrimrecPred S := by unfold S; fun_prop
  refine ⟨S,hS.computablePred,fun i => ?_⟩
  rw [he]
  apply exists_congr
  intro f
  have hf (m n : ℕ) (h : u (i,m) ≤ n) :
      initial (table (initial f n)) (u (i,m)) = initial f (u (i,m)) :=
    initial_congr fun _ hi => getD_initial (hi.trans_le h) 0
  simp only [S,length_initial]
  constructor
  · intro h n m _
    by_cases hu : u (i,m) ≤ n
    · exact Or.inr (by rw [hf m n hu]; exact h m)
    exact Or.inl hu
  · intro h m
    have hs := (h (u (i,m)+m+1) m (by omega)).resolve_left (by omega)
    rwa [hf _ _ (by omega)] at hs

abbrev RecordDigit := Fraction × ℕ × ℕ

def digit (k : ℕ) := Denumerable.ofNat RecordDigit k

def nameRadius (f : Stream) := (digit (f 0)).1
def nameProtocol (f : Stream) : Stream := fun i => (digit (f i)).2.1
def nameModulus (f : Stream) : Stream := fun i => (digit (f i)).2.2

def combine (r : Fraction) (f N : Stream) : Stream :=
  fun i => Encodable.encode (r,f i,N i)

@[simp] theorem combine_radius (r : Fraction) (f N : Stream) : nameRadius (combine r f N) = r := by
  simp only [nameRadius,digit,combine,Denumerable.ofNat_encode]

@[simp] theorem combine_protocol (r : Fraction) (f N : Stream) : nameProtocol (combine r f N) = f := by
  funext; simp [nameProtocol,digit,combine]

@[simp] theorem combine_modulus (r : Fraction) (f N : Stream) : nameModulus (combine r f N) = N := by
  funext; simp [nameModulus,digit,combine]

def pathUse (z : ℕ × ℕ) := limit (plantPart z.1) z.2 + z.2 + 1

def pathTest (τ : Row) (z : ℕ × ℕ × List ℕ) :=
  let f := table z.2.2
  let r := nameRadius f
  let l := initial (nameProtocol f) (limit (plantPart z.1) z.2.1)
  let N := initial (nameModulus f) (z.2.1+1)
  Input z.1 ∧ goodRadius τ r ∧ safeAtBound (plantPart z.1,l,z.2.1,r) ∧
    requireWindows z.1 (z.2.1,l,N)

@[fun_prop] theorem pr_digit : Primrec digit := Primrec.ofNat _
@[fun_prop] theorem pr_pathUse : Primrec pathUse := by unfold pathUse; fun_prop

theorem pr_pathTest (τ : Row) : PrimrecPred (pathTest τ) := by
  unfold pathTest
  dsimp only [nameRadius]
  unfold nameProtocol nameModulus
  fun_prop

variable {τ : Row} {i : ℕ}

theorem pathTest_iff (f : Stream) :
    (∀ m, pathTest τ (i,m,initial f (pathUse (i,m)))) ↔
    Input i ∧ goodRadius τ (nameRadius f) ∧
    SafeAt (plantPart i) (coded (plantPart i) (nameProtocol f)) (rat (nameRadius f)) ∧
    WindowBound (coded (plantPart i) (nameProtocol f)) (inputRate i) (nameModulus f) := by
  have hr (m : ℕ) :
      nameRadius (table (initial f (pathUse (i,m)))) = nameRadius f := by
    rw [nameRadius,table,getD_initial (by simp [pathUse] : 0 < pathUse (i,m))]
    rfl
  have hf (m : ℕ) :
      initial (nameProtocol (table (initial f (pathUse (i,m))))) (limit (plantPart i) m) =
        initial (nameProtocol f) (limit (plantPart i) m) := by
    apply initial_congr
    intro j hj
    unfold nameProtocol table
    rw [getD_initial (by dsimp [pathUse]; omega : j < pathUse (i,m))]
  have hN (m : ℕ) :
      initial (nameModulus (table (initial f (pathUse (i,m))))) (m+1) =
        initial (nameModulus f) (m+1) := by
    apply initial_congr
    intro j hj
    unfold nameModulus table
    rw [getD_initial (by dsimp [pathUse]; omega : j < pathUse (i,m))]
  simp only [pathTest,hr,hf,hN,forall_and,forall_const]
  refine and_congr_right fun hi => ?_
  simp only [safeAtBound,windows_iff hi,SafeAt,(agree_initial _ _ _).safe hi.1,
    coded_legal hi.1,true_and]

def OrdinaryUpper (τ : Row) (X : Kind) :=
  ordinaryLevel τ X (fun n => Input n ∧ FeasibleInput τ X n)

theorem ordinary_A (τ : Row) : OrdinaryUpper τ .A := by
  apply sigma11_of_witness pr_pathUse (pr_pathTest τ)
  intro i
  simp_rw [pathTest_iff]
  constructor
  · rintro ⟨hi,s,hs,hm,_⟩
    obtain ⟨q,hq,hl⟩ := hs.rational
    obtain ⟨r,rfl⟩ := fraction_surj q
    obtain ⟨N,hN⟩ := modulus_of_meets hl.1 hm
    refine ⟨combine r (serial s) N,?_⟩
    rw [combine_radius,combine_protocol,combine_modulus]
    exact ⟨hi,hq,⟨coded_legal hi.1 _,fun m => (serial_safe hl.1 _ _).mpr (hl.2 m)⟩,
      (serial_modulus hl.1 _ _).mpr hN⟩
  · rintro ⟨f,hi,hr,hs,hw⟩
    exact ⟨hi,_,⟨_,hr,hs⟩,meets_of_modulus hs.1 hi.2.2 hw,trivial⟩

end Effective

end Attainable
end
