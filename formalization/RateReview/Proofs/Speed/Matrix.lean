module

public import RateReview.Proofs.Speed.Trace

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

variable {X I A : Type} [Fintype I] {V : X → I → ℤ}
  {P Q : X → Prop} {u v : X → ℤ}

namespace Reader
variable (C : Reader X A I)

abbrev Index (I) := Option (I × I)

theorem matrices :
    ∃ (b : Index I → ℤ) (M : Option A → Mat (Index I) ℤ) (w : Index I → ℤ),
      ∀ n t, C.Solves n t ↔ ∃ l : List A, l.length = t ∧ 0 < signedScore b M w n l := by
  have hl := C.legal
  unfold Guarded at hl
  choose c hc h using hl
  obtain ⟨f,hf,hf',hd⟩ := C.endTest
  have hm := C.encoded hc
  unfold Form at hm
  choose M hM using hm
  obtain ⟨w,hw⟩ := C.output hf
  have h₁ (n) : feed M (C.codes (C.start 0,0)) (List.replicate n none) =
      C.codes (C.start n,0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ',feed_append,ih,← C.initial]
      exact funext fun i => hM none i _
  have h₂ (l : List A) (x : Point X) : feed M (C.codes x) (l.map some) =
      C.codes (l.foldl (C.move c) x) := by
    induction l generalizing x with
    | nil => rfl
    | cons a l ih =>
      have he : applyMat (M (some a)) (C.codes x) = C.codes (C.move c x a) :=
        funext fun i => hM _ i _
      rw [List.map_cons,feed,List.foldl_cons,he,← feed,List.foldl_cons,ih]
  refine ⟨C.codes (C.start 0,0),M,w,fun n t => ?_⟩
  rw [C.accept (fun a => (h a).1) (fun a => (h a).2) hf' hd]
  simp only [signedScore,tape,feed_append,h₁,h₂,hw]

end Reader

structure Meter (I A : Type) [Fintype I] where
  V : I → ℚ
  M : Option A → Mat I ℚ
  w : Storage.Row I
  bounded : ∀ i, |V i| ≤ 1
  mono : ∀ a i j, 0 ≤ M a i j
  rows : ∀ a i, ∑ j, M a i j ≤ 1/4

namespace Meter

variable (D : Meter I A)

def column (n : ℕ) (l : List A) (i : I) : ℝ := (feed D.M D.V (tape n l) i : ℚ)
def SafeFor (n t : ℕ) := ∀ l : List A, l.length ≤ t → D.w.act (D.column n l) ≤ 0
def update (a : Option A) (i : I) : Storage.Row I := ⟨D.M a i,D.mono a i,D.rows a i⟩
def init (i : I) : Storage.Value :=
  ⟨fun _ => D.V i,coded_const _,fun _ => by exact_mod_cast D.bounded i⟩

theorem column_init (i : I) (n) : ((D.init i).val n : ℝ) = D.column 0 [] i := rfl

theorem append (n) (l : List A) (a) (i) :
    (D.update (some a) i).act (D.column n l) = D.column n (l++[a]) i := by
  unfold column
  simp only [Storage.Row.act,update,tape,List.map_append,← List.append_assoc,feed_append,
    dot_real]
  rfl

theorem load (n) (i) : (D.update none i).act (D.column n []) = D.column (n+1) [] i := by
  unfold column
  simp only [Storage.Row.act,update,tape,List.map_nil,List.append_nil,
    List.replicate_succ',feed_append,dot_real]
  rfl
end Meter

theorem Reader.meter [Fintype A] (C : Reader X A I) :
    ∃ D : Meter (Reader.Index I ⊕ Reader.Index I) A,
      ∀ n t, D.SafeFor n t ↔ ∀ s ≤ t, ¬C.Solves n s := by
  obtain ⟨b,M,h,he⟩ := C.matrices
  let J := Reader.Index I ⊕ Reader.Index I
  obtain ⟨u,hu,hu'⟩ := small (fun z : Option A × J => ∑ j, block (M z.1) z.2 j)
    (by norm_num : (0:ℚ) < 1/4)
  obtain ⟨v,hv,hv'⟩ := small (fun i => |doubled b i|) (show (0 : ℚ) < 1 from zero_lt_one)
  obtain ⟨w,hw,hw'⟩ := small (fun _ : Unit => ∑ j, expand h j) (by norm_num : (0:ℚ) < 1/4)
  let D : Meter J A := {
    V := scale v (doubled b)
    M := fun a => scaleMat u (block (M a))
    w := ⟨scale w (expand h),fun j => mul_nonneg hw.le (expand_nonneg ..),
      by simpa only [Score.scale,Finset.mul_sum] using hw' ()⟩
    bounded := fun i => by unfold Score.scale; rw [abs_mul,abs_of_pos hv]; exact hv' i
    mono := fun a i j => mul_nonneg hu.le (block_nonneg ..)
    rows := fun a i => by simpa only [scaleMat,Score.scale,Finset.mul_sum] using hu' (a,i) }
  have hh (n) (l : List A) : D.w.act (D.column n l) ≤ 0 ↔ signedScore b M h n l ≤ 0 := by
    unfold Storage.Row.act Meter.column
    rw [dot_real,Rat.cast_nonpos]
    dsimp only [D]
    apply not_iff_not.mp
    rw [score_scaled,not_le,not_le,mul_pos_iff_of_pos_left (by positivity),Int.cast_pos]
    rfl
  refine ⟨D,fun n t => ?_⟩
  simp only [Meter.SafeFor,hh,he]
  constructor
  · rintro hs s ht ⟨l,rfl,hl⟩
    exact (hs l ht).not_gt hl
  intro h l hl
  exact le_of_not_gt fun ht => h _ hl ⟨l,rfl,ht⟩

end Speed

end Attainable
end
