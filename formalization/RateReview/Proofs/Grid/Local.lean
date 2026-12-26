module

public import RateReview.Proofs.Counter.Total
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Grid
open Effective Score


variable {S T X Y A : Type}

structure View (X : Type) where
  first : Bool
  left : X
  here : X
  right : X
  deriving Fintype

def solid (x : X) : View X := ⟨false,x,x,x⟩

def window (z : X) (x : ℕ → X) (i : ℕ) : View X :=
  ⟨decide (i=0),if i = 0 then z else x (i-1),x i,x (i+1)⟩

def View.map (f : X → Y) (w : View X) : View Y :=
  ⟨w.first,f w.left,f w.here,f w.right⟩

theorem view_map (f : X → Y) (z : X) (x : ℕ → X) (i) :
    (window z x i).map f = window (f z) (fun j => f (x j)) i := by
  simp [window,View.map,apply_ite f]

/-- A presentation of an abstract state as a one-sided row. The first
cell may differ from the remaining blank cells in the initial state. -/
structure Screen (S : Type) where
  X : Type
  [fin : Fintype X]
  blank : X
  init : S
  render : S → ℕ → X
  start : ∀ i, 0 < i → render init i = blank

attribute [instance] Screen.fin

namespace Screen

variable (E : Screen S)

def view (s : S) (i) := window E.blank (E.render s) i

def Fits (t : ℕ) (s : S) := ∀ j, t < j → E.render s j = E.blank

def Tests (P : S → Prop) :=
  ∃ f : View E.X → Prop, f (solid E.blank) ∧
    ∀ s, P s ↔ ∀ i, f (E.view s i)

def Shows {Y : Type} (z : Y) (P : S → Prop) (F : S → ℕ → Y) :=
  ∃ f : View E.X → Y, f (solid E.blank) = z ∧
    ∀ s, P s → ∀ i, f (E.view s i) = F s i

def Writes (P : S → Prop) (f : S → S) :=
  E.Shows E.blank P (fun s => E.render (f s))

variable {E} {P Q : S → Prop}

theorem Tests.and (h : E.Tests P) (h' : E.Tests Q) :
    E.Tests fun s => P s ∧ Q s := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,h'⟩ := h'
  exact ⟨fun x => f x ∧ g x,⟨hf,hg⟩,fun s => by simp only [h,h',forall_and]⟩

theorem Tests.iff (h : E.Tests P) (he : ∀ s, P s ↔ Q s) : E.Tests Q :=
  (show P = Q from funext (fun s => propext (he s))) ▸ h

theorem constant (E : Screen S) (H : Prop) : E.Tests (fun _ => H) := by
  refine ⟨fun w => w.first = true → H,by simp [solid],fun s =>
    ⟨fun h _ _ => h,fun h => h 0 rfl⟩⟩

theorem Shows.imp {F : S → ℕ → Y} {z : Y} (h : E.Shows z P F)
    (h' : ∀ s, Q s → P s) : E.Shows z Q F := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun s hs => he s (h' s hs)⟩

theorem Writes.imp {F : S → S} (h : E.Writes P F) (h' : ∀ s, Q s → P s) :
    E.Writes Q F := Shows.imp h h'

theorem Writes.eq {f g : S → S} (h : E.Writes P f) (he : ∀ s, P s → f s = g s) :
    E.Writes P g := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,fun s hs i => by simp only [h s hs,he s hs]⟩

theorem Writes.identity (E : Screen S) (P) : E.Writes P id :=
  ⟨View.here,rfl,fun _ _ _ => rfl⟩

theorem clear (E : Screen S) (P) : E.Writes P (fun _ => E.init) := by
  refine ⟨fun w => if w.first then E.render E.init 0 else E.blank,rfl,fun s _ i => ?_⟩
  cases i with
  | zero => rfl
  | succ i => exact (E.start _ (Nat.succ_pos _)).symm

theorem Fits.tail {s t} (h : E.Fits t s) {i} (hi : t+1 < i) :
    E.view s i = solid E.blank := by
  simp [view,window,solid,show i ≠ 0 by omega,h _ (show t < i by omega),
    h _ (show t < i+1 by omega),h _ (show t < i-1 by omega)]

theorem Writes.fits {f} (h : E.Writes P f) {s t} (hs : E.Fits t s) (hp : P s) :
    E.Fits (t+1) (f s) := by
  obtain ⟨x,hx,he⟩ := h
  intro i hi
  dsimp only at he
  rw [← he _ hp,hs.tail hi,hx]

end Screen

/-- An infinite alphabet of abstract states is allowed. A finite command
has to justify its action using the three adjacent cells at each position. -/
structure Law (S A : Type) (E : Screen S) where
  valid : A → S → Prop
  apply : A → S → S
  tests : ∀ a, E.Tests (valid a)
  writes : ∀ a, E.Writes (valid a) (apply a)

end Grid

end Attainable
end
