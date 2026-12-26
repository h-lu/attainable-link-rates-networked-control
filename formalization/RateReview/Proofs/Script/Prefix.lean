module

public import RateReview.Proofs.Script.Game

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Script
open Effective Grid Relay Reel

variable {A X Y : Type} [Primcodable X]


structure Prefix (Y : Type) [Primcodable Y] where
  list : ℕ → List Y
  compute : Computable list

def join (l : List Y) (f : ℕ → A) (i : ℕ) : Y ⊕ A :=
  if h : i < l.length then .inl l[i] else .inr (f (i-l.length))

variable {l : List Y} {f : ℕ → A} {j i : ℕ}

@[simp] theorem initial_join (h : i < l.length) : join l f i = .inl l[i] := by
  simp [join,h]

@[simp] theorem after_join (l : List Y) (f : ℕ → A) (i) :
    join l f (l.length+i) = .inr (f i) := by simp [join]

theorem regular_join [Fintype Y] [Fintype A] (l : List Y) (h : Regular f) :
    Regular (join l f) := by
  let := finCode A
  let := finCode (Y ⊕ A)
  let g (i) := if hi : i < l.length then Sum.inl l[i] else Sum.inr (f 0)
  have hg : Primrec g := by
    let b (i : ℕ) := min i l.length
    have hr : (range b).Finite := (finite_Iic l.length).subset
      (by rintro _ ⟨a,rfl⟩; exact min_le_right a _)
    exact (primrec_lookup (by unfold b; fun_prop) hr g).of_eq fun i => by
      rcases lt_or_ge i l.length with hi|hi
      · rw [show b i = i from min_eq_left hi.le]
      · simp [g,b,min_eq_right hi,hi.not_gt]
  apply regular
  apply (c_ite (P := fun i => i < l.length) (by fun_prop) hg.to_comp
    ((Primrec.dom_finite (Sum.inr (α := Y) (β := A))).to_comp.comp
      (h.code.comp (by fun_prop : Computable fun i : ℕ => i-l.length)))).of_eq
  intro i
  by_cases hi : i < l.length <;> simp [hi,join,g]

theorem regular_part [Fintype Y] [Fintype A] (h : Regular (join l f)) : Regular f := by
  let g : Y ⊕ A → A := Sum.elim (fun _ => f 0) id
  have he : (fun i => g (join l f (l.length+i))) = f := by funext i; rw [after_join]; rfl
  rw [← he]
  exact (h.comp (by fun_prop : Computable fun i => l.length + i)).map g

namespace Prefix
variable [Primcodable Y]

variable (B : Prefix Y) (G : Game A X)

def allow : Y ⊕ A → List Y × X → Prop
  | .inl b, s => s.1.head? = some b
  | .inr a, s => s.1 = [] ∧ G.allow a s.2

def act : Y ⊕ A → List Y × X → List Y × X
  | .inl _, s => (s.1.tail,s.2)
  | .inr a, s => ([],G.act a s.2)

def game : Game (Y ⊕ A) (List Y × X) where
  start n := (B.list n,G.start n)
  allow := allow G
  act := act G
  stop := Sum.elim (fun _ => false) G.stop
  init := B.compute.pair G.init
  test := by
    rintro (b|a)
    · change ComputablePred (fun s : List Y × X => s.1.head? = some b); fun_prop
    · exact conjunction (by fun_prop) (preimage (G.test a) .snd)
  step := by
    rintro (b|a)
    · change Computable (fun s : List Y × X => (s.1.tail,s.2)); fun_prop
    · exact .pair (.const _) ((G.step a).comp .snd)
  final := by
    rintro (b|a) s h hs (c|d)
    · contradiction
    · contradiction
    · simp [allow,act]
    · simp only [allow,act,true_and,Sum.inr.injEq]
      exact G.final _ _ h.2 hs _

end Prefix

end Script

end Attainable
end
