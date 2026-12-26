module

public import RateReview.Proofs.Storage.Mix

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Storage
open Design Effective Signal Score


variable {I H U : Type} [Fintype I]

namespace Step

def high (n : ℕ) (x : Vector I) (z : Step I) := fun i => run n x z i + 1

def Clears (z : Step I) := ∀ n x, run n x z = run n 0 z

theorem clears_start (V : I → Value) : Clears (start V) := fun _ _ => rfl
theorem clears_off : Clears (off : Step I) := fun _ _ => rfl
theorem clears_boundary : Clears (boundary : Step I) := by
  intro n x
  simp [run,boundary]

@[simp] theorem high_start (V : I → Value) (n) (x : Vector I) :
    high n x (start V) = pair 1 (fun i => (V i).val n) := by
  funext i; cases i <;> simp [high,run,pair]

@[simp] theorem high_update (M : I → Row I) (n) (x : Vector I) :
    high n x (update M) = pair 1 (fun i => (M i).act (data x)) := by
  funext i; cases i <;> simp [high,run,pair]

@[simp] theorem high_centered (M : I → Row I) (n) (x : Vector I) :
    high n x (centered M) =
      pair 1 (fun i => (M i).act (fun j => data x j - 1/2) + 1/2) := by
  funext i; cases i <;> simp [high,run,pair]; ring

@[simp] theorem high_read (w : Row I) (b : Value) (n) (x : Vector I) :
    high n x (read w b) = pair (7 + w.act (data x) - (b.val n : ℝ)) 0 := by
  funext i; cases i <;> simp [high,run,pair]; ring

@[simp] theorem high_charge (n) (x : Vector I) :
    high n x charge = pair (x none / 2 + 7/2) 0 := by
  funext i; cases i <;> simp [high,run,pair]; ring

@[simp] theorem high_off (n) (x : Vector I) : high n x off = pair 1 0 := by
  simp [off,zero,Pi.zero_def]

@[simp] theorem high_boundary (n) (x : Vector I) : high n x boundary = pair 7 0 := by
  simp [boundary,zero]

theorem high_pause (n) (x : Vector I) :
    high n x pause = pair 1 (fun i => x (some i)/4) := by simp [pause,data]

variable {x y : Vector I} {n : ℕ} {z : Step I} {δ s : ℝ}

theorem offset (hd : 0 ≤ δ) (h : ∀ i, x i ≤ y i + 2*δ) (i) :
    run n x z i ≤ run n y z i + δ := by
  have he (w : Row I) := w.offset (x := data x) (y := data y) (d := 2*δ)
    (by positivity) (fun j => h (some j))
  cases z with
  | update M =>
    cases i with
    | none => simp [run,pair,hd]
    | some i => simp only [run,pair]; linarith [he (M i)]
  | centered M =>
    cases i with
    | none => simp [run,pair,hd]
    | some i =>
      have hm := (M i).offset (x := fun j => data x j - 1/2)
        (y := fun j => data y j - 1/2) (d := 2*δ) (by positivity)
        (fun j => by unfold data; linarith [h (some j)])
      simp only [run,pair]; linarith
  | read w b => cases i <;> simp only [run,pair] <;> linarith [he w]
  | start V | charge => cases i <;> simp only [run,pair] <;> linarith [h none]

theorem permitted (hd : 0 ≤ δ) (hs : s+2*δ ≤ 1)
    (hx : ∀ i, |x i| ≤ 10) (h : ∀ i, x i ≤ y i + 2*δ)
    (hy : high n y z none ≤ 7-(s+2*δ)) :
    Allowed (s+δ) (run n x z) := by
  have hu : run n x z none ≤ 6-0-(s+δ) := by
    unfold high at hy
    linarith [offset (n := n) (z := z) hd h none]
  have he (w : Row I) := w.bound (x := data x) (by norm_num : (0:ℝ) ≤ 10)
    (fun i => hx (some i))
  cases z with
  | start V =>
    refine ⟨1,zero_le_one,le_rfl,fun i => ?_,?_⟩
    · simp only [run,pair,abs_le]
      constructor <;> linarith [(abs_le.mp ((V i).unit n)).1,(abs_le.mp ((V i).unit n)).2]
    · simp only [run,pair,abs_zero]; linarith
  | update M =>
    refine ⟨1,zero_le_one,le_rfl,fun i => ?_,?_⟩
    · simp only [run,pair,abs_le]
      constructor <;> linarith [(abs_le.mp (he (M i))).1,(abs_le.mp (he (M i))).2]
    · simp only [run,pair,abs_zero]; linarith
  | centered M =>
    refine ⟨1,zero_le_one,le_rfl,fun i => ?_,?_⟩
    · have hm := (M i).bound (x := fun j => data x j - 1/2)
        (by norm_num : (0:ℝ) ≤ 11) (fun j => by
          unfold data
          rw [abs_le]
          constructor <;> linarith [(abs_le.mp (hx (some j))).1,(abs_le.mp (hx (some j))).2])
      simp only [run,pair,abs_le]
      constructor <;> linarith [(abs_le.mp hm).1,(abs_le.mp hm).2]
    · simp only [run,pair,abs_zero]; linarith
  | read w b =>
    refine ⟨0,le_rfl,zero_le_one,fun i => by simp [run,pair],abs_le.mpr ⟨?_,hu⟩⟩
    simp only [run,pair]
    linarith [(abs_le.mp (he w)).1,(abs_le.mp (b.unit n)).2]
  | charge =>
    refine ⟨0,le_rfl,zero_le_one,fun i => by simp [run,pair],abs_le.mpr ⟨?_,hu⟩⟩
    simp only [run,pair]
    linarith [(abs_le.mp (hx none)).1]

omit [Fintype I] in
theorem bounded (hs : 0 ≤ s) (hs' : s+2*δ ≤ 1)
    (hz : Allowed (s+δ) x) (hc : Cube (1+δ) x y) (i) : |y i| ≤ 10 := by
  obtain ⟨a,ha,ha',h,h'⟩ := hz
  have he : |y i| ≤ 1+δ+|x i| := sub_le_iff_le_add.mp
    ((abs_sub_abs_le_abs_sub (y i) (x i)).trans (hc i))
  cases i with
  | none => linarith
  | some i => linarith [h i]

end Step

abbrev Program (U H I : Type) [Fintype I] := U → H → Step I

namespace Program
variable (C : Program U H I) (n : ℕ) (u : ℕ → U)

def high (h : ℕ → H) : ℕ → Vector I
  | 0 => 0
  | t+1 => Step.high n (high h t) (C (u t) (h t))

def Pass (d : ℝ) := ∀ h t, high C n u h (t+1) none ≤ 7-d
def Clears := ∀ h, (C (u 0) h).Clears

end Program

end Storage

end Attainable
end
