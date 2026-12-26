module

public import RateReview.Proofs.Script.Game
public import RateReview.Proofs.Reel.Prefix

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Scroll
open Effective Grid Relay Reel Script

variable {A : Type} [Primcodable A]

abbrev Page := ℕ × List ℕ

structure Book (A : Type) [Primcodable A] where
  accept : Page → Prop
  word : Page → List A
  last : Page → Bool
  test : ComputablePred accept
  write : Computable word
  closes : Computable last

abbrev Button (A : Type) := Option (Option (Option A))
abbrev more : Button A := none
abbrev send : Button A := some none
abbrev stop : Button A := some (some none)
abbrev press (a : A) : Button A := some (some (some a))

abbrev State (A : Type) := ℕ × List ℕ × ℕ × List A × Bool

abbrev ready (j : ℕ) (l : List ℕ) (m : ℕ) : State A := (j,l,m,[],false)

def page (x : State A) : Page := (x.1,x.2.1 ++ [x.2.2.1])

def note (j : ℕ) (a : ℕ → ℕ) (k : ℕ) : Page := (j,initial a (k+1))

namespace Book
variable (B : Book A)

def allow : Button A → State A → Prop
  | none, x => x.2.2.2 = ([],false)
  | some none, x => x.2.2.2 = ([],false) ∧ B.accept (page x)
  | some (some none), x => x.2.2.2 = ([],true)
  | some (some (some a)), x => x.2.2.2.1.head? = some a

def act : Button A → State A → State A
  | none, x => ready x.1 x.2.1 (x.2.2.1+1)
  | some none, x => (x.1,(page x).2,0,B.word (page x),B.last (page x))
  | some (some none), x => x
  | some (some (some _)), x => (x.1,x.2.1,x.2.2.1,x.2.2.2.1.tail,x.2.2.2.2)

def game : Game (Button A) (State A) where
  start j := ready j [] 0
  allow := B.allow
  act := B.act
  stop b := decide (b = stop)
  init := by unfold ready; fun_prop
  test := by
    rintro (_|(_|(_|a))) <;> unfold allow
    · fun_prop
    · exact conjunction (by fun_prop) (preimage B.test (by unfold page; fun_prop))
    · fun_prop
    · fun_prop
  step := by
    rintro (_|(_|(_|a))) <;> unfold act
    · unfold ready; fun_prop
    · have h : Primrec (page (A := A)) := by unfold page; fun_prop
      exact Computable.fst.pair (((Primrec.snd.comp h).to_comp).pair <|
        (Computable.const _).pair ((B.write.comp h.to_comp).pair (B.closes.comp h.to_comp)))
    · exact .id
    · fun_prop
  final := by
    intro a x ha hs b
    have he : a = stop := of_decide_eq_true hs
    subst a
    change x.2.2.2 = ([],true) at ha
    rcases b with (_|(_|(_|b))) <;> simp [stop,act,allow,ha]

theorem total (m) : ∃ a, B.game.mission.good a m := by
  cases m with
  | inr b => exact ⟨b,rfl⟩
  | inl n =>
    let x := B.game.get n
    suffices ∃ a, B.allow a x by
      obtain ⟨a,ha⟩ := this
      exact ⟨a,(Game.equivalent (G := B.game) (m := .inl n) (x := x) rfl _).mpr ha⟩
    cases h : x.2.2.2 with
    | mk l b =>
      cases l with
      | nil => cases b
               · exact ⟨more,h⟩
               · exact ⟨stop,h⟩
      | cons a l => exact ⟨press a,by simp [allow,h]⟩

end Book

end Scroll

end Attainable
end
