module

public import RateReview.Proofs.Score.Lift

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


variable {I A : Type} [Fintype I]

abbrev Mat (I : Type) (R : Type) := I → I → R

def applyMat {R : Type} [Semiring R] (M : Mat I R) (x : I → R) (i : I) := eval (M i) x

def feed {R : Type} [Semiring R] (M : A → Mat I R) (x : I → R) (w : List A) :=
  w.foldl (fun y a => applyMat (M a) y) x

theorem feed_append {R : Type} [Semiring R] (M : A → Mat I R) (x : I → R) (l k : List A) :
    feed M x (l ++ k) = feed M (feed M x l) k := List.foldl_append ..

def tape (n : ℕ) (l : List A) : List (Option A) := List.replicate n none ++ l.map some

def signedScore (V : I → ℤ) (M : Option A → Mat I ℤ) (h : I → ℤ)
    (n : ℕ) (l : List A) := eval h (feed M V (tape n l))

theorem represents (C : Chart) :
    ∃ (V : Entry C → ℤ) (M : Option C.A → Mat (Entry C) ℤ) (h : Entry C → ℤ),
      ∀ n l, signedScore V M h n l = result (l.foldl tick (start C n)) := by
  obtain ⟨h,hh⟩ := form_result C
  have hM (a : Option C.A) (i : Entry C) :
      Form lift (fun x : Data C => lift (a.elim (load x) (tick x)) i) := by
    cases a with
    | none => exact lift_load i
    | some a => exact lift_tick a i
  unfold Form at hM
  choose M hM using hM
  have load_word (n : ℕ) : feed M (lift (start C 0)) (List.replicate n none) = lift (start C n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ',feed_append,ih]
      exact (funext (fun i => hM none i _)).trans (congrArg lift (load_start C n))
  have steps (l : List C.A) (x : Data C) : feed M (lift x) (l.map some) = lift (l.foldl tick x) := by
    induction l generalizing x with
    | nil => rfl
    | cons a l ih =>
      have hm : applyMat (M (some a)) (lift x) = lift (tick x a) := funext fun i => hM _ i _
      rw [List.map_cons,feed,List.foldl_cons,hm,← feed,List.foldl_cons,ih]
  refine ⟨lift (start C 0),M,h,fun n l => ?_⟩
  unfold signedScore tape
  rw [feed_append,load_word,steps]
  exact hh _

open Nat.Partrec

def Halts (i : ℕ) := ((Denumerable.ofNat Code i).eval 0).Dom

structure Integral where
  I : Type
  A : Type
  [finI : Fintype I]
  [finA : Fintype A]
  hasLetter : Nonempty A
  V : I → ℤ
  M : Option A → Mat I ℤ
  h : I → ℤ
  strict : ∀ n l, signedScore V M h n l ≠ 0
  correct : ∀ n, (∃ l, 0 < signedScore V M h n l) ↔ Halts n

attribute [instance] Integral.finI Integral.finA

theorem exists_integral : Nonempty Integral := by
  obtain ⟨C,ha,hC⟩ := halting_chart
  obtain ⟨V,M,h,he⟩ := represents C
  refine ⟨⟨Entry C,C.A,ha,V,M,h,fun n l => ?_,fun n => ?_⟩⟩
  · rw [he]
    exact result_ne _
  · simp only [he,result_iff,hC,Halts]

end Score

end Attainable
end
