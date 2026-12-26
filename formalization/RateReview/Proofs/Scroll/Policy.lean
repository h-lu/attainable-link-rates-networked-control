module

public import RateReview.Proofs.Scroll.Order

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Scroll
open Effective Grid Relay Reel Script

variable {A : Type} [Primcodable A]

namespace Book

variable {B : Book A} {j i k m : ℕ} {f : ℕ → Button A} {a c : ℕ → ℕ}

def pick (a : ℕ → ℕ) (x : State A) : Button A :=
  if x.2.2.2.1 = [] then
    if x.2.2.2.2 then stop else if x.2.2.1 = a x.2.1.length then send else more
  else some (some x.2.2.2.1.head?)

variable (B j a) in
theorem policy : ∃ f, (∀ i, f i = pick a (B.game.state j f i)) ∧
    (Finite A → Computable a → Regular f) := by
  let x : ℕ → State A := Nat.rec (B.game.start j) fun _ s => B.act (pick a s) s
  let f i := pick a (x i)
  have he (i) : B.game.state j f i = x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Game.state,ih]; rfl
  refine ⟨f,fun i => by rw [he],fun hA ha => ?_⟩
  let := Fintype.ofFinite A
  have hc : Computable (pick (A := A) a) := by
    have hh := ha.comp (by fun_prop : Computable fun s : State A => s.2.1.length)
    have ht := preimage (Primrec.eq (α := ℕ)).computablePred
      ((by fun_prop : Computable fun s : State A => s.2.2.1).pair hh)
    exact c_ite (by fun_prop) (c_ite (by fun_prop) (.const _)
      (c_ite ht (.const _) (.const _))) (by fun_prop)
  have hx : Computable x := by
    have hb : Computable fun s : State A => B.act (pick a s) s :=
      c_cases (g := B.act) (regular hc) B.game.step
    exact c_rec (hb.comp .snd) (fun _ => rfl)
  exact regular (hc.comp hx)

def openAt (B : Book A) (j : ℕ) (a : ℕ → ℕ) (k : ℕ) :=
  ∀ i < k, B.last (note j a i) = false

def proper (B : Book A) (j : ℕ) (a : ℕ → ℕ) :=
  ∀ k, B.openAt j a k → B.accept (note j a k)

def Inv (B : Book A) (j : ℕ) (a : ℕ → ℕ) (x : State A) :=
  x.1 = j ∧ x.2.1 = initial a x.2.1.length ∧
    (x.2.2.2.2 = false → B.openAt j a x.2.1.length)

theorem invar {x : State A} (h : B.Inv j a x) (ha : B.proper j a) :
    B.allow (pick a x) x ∧ B.Inv j a (B.act (pick a x) x) := by
  rcases x with ⟨s,l,m,w,b⟩
  obtain ⟨rfl,he,ho⟩ := h
  change l = initial a l.length at he
  change b = false → B.openAt s a l.length at ho
  cases w with
  | cons v w =>
    simp only [pick,List.cons_ne_nil,ite_false,List.head?_cons,act,allow]
    exact ⟨trivial,rfl,he,ho⟩
  | nil =>
    cases b with
    | true => exact ⟨rfl,rfl,he,ho⟩
    | false =>
      by_cases hm : m = a l.length
      · have hp : page (s,l,m,([] : List A),false) = note s a l.length := by
          rw [page,note,initial_succ]
          exact Prod.ext rfl (congrArg₂ List.append he (congrArg (fun n => [n]) hm))
        simp only [pick,ite_true,Bool.false_eq_true,ite_false,hm,send,allow,act]
        subst m
        rw [hp]
        refine ⟨⟨trivial,ha _ (ho rfl)⟩,rfl,?_,?_⟩
        · simp only [note,length_initial]
        change B.last _ = false → B.openAt s a (initial a (l.length+1)).length
        rw [length_initial]
        intro ht i hi
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
        · exact ht
        exact ho rfl _ hi
      · simp only [pick,ite_true,Bool.false_eq_true,ite_false,hm,more,allow,act]
        exact ⟨trivial,rfl,he,ho⟩

theorem follows (hf : ∀ i, f i = pick a (B.game.state j f i)) (ha : B.proper j a) :
    B.game.Path j f := by
  have hh (i) : B.Inv j a (B.game.state j f i) := by
    induction i with
    | zero => exact ⟨rfl,rfl,by intro _ i hi; exact False.elim (Nat.not_lt_zero _ hi)⟩
    | succ i ih => rw [Game.state,hf i]; exact (invar ih ha).2
  intro i
  rw [hf i]; exact (invar (hh i) ha).1

end Book

end Scroll

end Attainable
end
