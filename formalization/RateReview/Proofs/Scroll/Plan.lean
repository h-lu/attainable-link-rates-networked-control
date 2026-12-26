module

public import RateReview.Proofs.Scroll.Produce

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Scroll
open Effective Grid Relay Reel Script

variable {Y : Type} [Primcodable Y] [Fintype Y]

abbrev Token := Bool × Bool
abbrev Glyph (Y : Type) := Option Token ⊕ Mark Y ⊕ Bool
abbrev Key (Y : Type) := Button (Glyph Y)
abbrev Start (x : Token) : Glyph Y := .inl (some x)
abbrev Draw (x : Mark Y) : Glyph Y := .inr (.inl x)
abbrev Flip (b : Bool) : Glyph Y := .inr (.inr b)
abbrev Rest : Glyph Y := .inl none

def update : Key Y → Edit Y
  | some (some (some (.inr (.inl x)))) => .write x
  | some (some (some (.inr (.inr _)))) => .install
  | _ => .idle

structure Plan (Y : Type) [Primcodable Y] where
  accept : Page → Prop
  last : Page → Bool
  prelude : Page → List Token
  strip : Page → Word Y
  arm : Page → Bool
  hold : Page → ℕ
  ca : ComputablePred accept
  cl : Computable last
  cp : Computable prelude
  cs : Computable strip
  cm : Computable arm
  ch : Computable hold

namespace Plan

variable (R : Plan Y) (x : Page)

def setup := (R.prelude x).map (Start (Y := Y))
def writes := (R.strip x).reverse.map Draw
def pos := (R.prelude x).length + (R.strip x).length
def line := R.setup x ++ R.writes x ++
    Flip (R.arm x) :: List.replicate (R.hold x) Rest

def book : Book (Glyph Y) where
  accept := R.accept
  last := R.last
  word := R.line
  test := R.ca
  closes := R.cl
  write := by
    let f (z : List Token × Word Y × Bool × ℕ) : List (Glyph Y) :=
      z.1.map Start ++ z.2.1.reverse.map Draw ++ Flip z.2.2.1 :: List.replicate z.2.2.2 Rest
    have h : Primrec f := by
      have h₁ : Primrec (Start (Y := Y)) := .dom_finite _
      have h₂ : Primrec (Draw (Y := Y)) := .dom_finite _
      have h₃ : Primrec (Flip (Y := Y)) := .dom_finite _
      unfold f
      exact PR.append.comp ((PR.append.comp ((PR.map (g := fun _ => Start) .fst (h₁.comp .snd)).pair
          (PR.map (g := fun _ => Draw) (by fun_prop) (h₂.comp .snd)))).pair
        (PR.cons.comp ((h₃.comp (by fun_prop)).pair (by fun_prop))))
    exact h.to_comp.comp (R.cp.pair (R.cs.pair (R.cm.pair R.ch)))

omit [Fintype Y]

@[simp] theorem length_setup : (R.setup x).length = (R.prelude x).length := by simp [setup]
@[simp] theorem length_writes : (R.writes x).length = (R.strip x).length := by simp [writes]
@[simp] theorem length_line : (R.line x).length = R.pos x+1+R.hold x := by
  simp [line,pos]; omega

theorem pos_lt : R.pos x < (R.line x).length := by rw [length_line]; omega

theorem at_setup {i} (hi : i < (R.prelude x).length) :
    (R.line x)[i]'(by rw [length_line,pos]; omega) = Start (R.prelude x)[i] := by
  have hs : i < (R.setup x).length := by simpa only [length_setup]
  simp only [line]
  rw [List.getElem_append_left (by simp; omega),List.getElem_append_left hs]
  simp [setup]

theorem at_write {i} (hi : i < (R.strip x).reverse.length) :
    (R.line x)[(R.prelude x).length+i]'(by rw [List.length_reverse] at hi; rw [length_line,pos]; omega) =
      Draw (R.strip x).reverse[i] := by
  simp only [line]
  rw [List.getElem_append_left (by simp; simpa using hi),
    List.getElem_append_right (by simp)]
  simp [writes]

theorem at_flip :
    (R.line x)[R.pos x]'(R.pos_lt x) = Flip (R.arm x) := by
  simp only [line]
  rw [List.getElem_append_right (by simp [pos])]
  simp [pos]

theorem at_rest {i} (hi : i < (R.line x).length) (hp : R.pos x < i) :
    (R.line x)[i] = Rest := by
  have he : (R.setup x ++ R.writes x).length = R.pos x := by simp [pos]
  simp only [line]
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show i-R.pos x ≠ 0 by omega)
  simp only [List.getElem_append_right (he.trans_le hp.le),he,hr,List.getElem_cons_succ,List.getElem_replicate]

end Plan

end Scroll

end Attainable
end
