module

public import RateReview.Proofs.Index.Key

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Index
open Effective Grid Rhythm Offer Offerings Ledger

variable {x y : ℕ → ℕ} {j k i n m a l : ℕ} {b : Bool} {L : ℕ → Prop}
    {τ : Attainable.Row} {X : Kind} {t : ℝ} {v : Vec 4}
    {I A : Type} [Fintype I] {N : Score.Machine I A (1/4)}
    {B : Amount} {f : Tape 4}


open Scroll

def branch (j : ℕ) (l : List ℕ) :=
  Contest.done (node (instanceOf j) ((l.take (l.length-1)).map (fun n => n.unpair.1)))
    (Rates.Name.last l).unpair.2

def row (j : ℕ) (l : List ℕ) :=
  Contest.done (Contest.slice (instanceOf j) (Nat.pair (witness j) (l.length-1)))
    (Rates.Name.last l)

def test (b : Bool) (j : ℕ) (l : List ℕ) :=
  (family j = 0 ∧ branch j l) ∨ family j = 1 ∨ (family j = 2 ∧ row j l) ∨
  (family j = 3 ∧ Contest.done (instanceOf j) (witness j) ∧ l.length = 1) ∨
  (family j = 4 ∧ b = true ∧ l.length = 1)

def quote (j k : ℕ) : Deal 4 :=
  if family j = 3 then final false (bid j) false (0,0,0)
  else if family j = 4 then
    final true (bid j) true (Contest.slice (instanceOf j) (witness j),0,0)
  else (steady (stage j k),false,false,false,0,0,0)

@[fun_prop] theorem pr_test (b : Bool) : PrimrecPred fun w : Page => test b w.1 w.2 := by
  unfold test branch row Rates.Name.last instanceOf family witness tag
  fun_prop

@[fun_prop] theorem pr_delay : Primrec (fun z : ℕ × ℕ => delay z.1 z.2) := by
  unfold delay instanceOf family witness tag; fun_prop

@[fun_prop] theorem pr_bid : Primrec bid := by unfold bid tag; fun_prop

@[fun_prop] theorem pr_quote : Primrec fun z : ℕ × ℕ => quote z.1 z.2 := by
  unfold quote final steady stage family instanceOf witness tag; fun_prop

theorem shaped {x' : List ℕ} (h : test b j x') :
    WellFormed b x'.length (quote j (x'.length-1)) := by
  have ht : Good (steady (bid j)) := ⟨bid_unit _,bid_unit _,le_rfl⟩
  have hv (k) : Good (steady (stage j k)) := ⟨stage_unit j k,stage_unit j k,le_rfl⟩
  unfold quote
  split
  · exact ⟨ht,fun h => (Bool.false_ne_true h).elim,fun h => (Bool.false_ne_true h).elim⟩
  split
  · next hh =>
    have hx : b = true ∧ x'.length = 1 := by unfold test at h; grind
    exact ⟨ht,fun _ => hx.1,fun _ => ⟨rfl,rfl,hx.2⟩⟩
  exact ⟨hv _,fun h => (Bool.false_ne_true h).elim,fun h => (Bool.false_ne_true h).elim⟩

def menu (b : Bool) : Menu 4 where
  en := b
  accept w := test b w.1 w.2
  item w := quote w.1 (w.2.length-1)
  ca := (pr_test b).computablePred
  ci := (pr_quote.to_comp.comp (show Computable (fun w : Page => (w.1,w.2.length-1)) by fun_prop)).of_eq fun _ => rfl
  good w := shaped (j := w.1) (x' := w.2) (b := b)

@[simp] theorem page (b j x k) : (menu b).item (note j x k) = quote j k := by
  simp [menu,note]

theorem stage_eq (h₃ : family j ≠ 3) (h₄ : family j ≠ 4) (k) :
    quote j k = (steady (stage j k),false,false,false,0,0,0) := by simp [quote,h₃,h₄]

theorem reserve_eq (n a k) :
    quote (key 3 n a) k = final false (bid (key 3 n a)) false (0,0,0) := by simp [quote]

theorem base_eq (n a k) :
    quote (key 4 n a) k = final true (bid (key 4 n a)) true (Contest.slice n a,0,0) := by
  simp [quote]

end Index

end Attainable
end
