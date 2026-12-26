module

public import RateReview.Proofs.Line.Approx

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Line
open Effective Grid Rhythm Offer Offerings Ledger Universal

variable {a b c z : Bits} {x y : ℕ → ℕ} {k m n i j : ℕ} {s t r : ℝ}
    {p : Plant} {τ : Attainable.Row} {X : Kind} {v : Vec 4}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J C}
    {R T : Menu 4} {f : Tape 4} {B : Amount}


open Scroll

def side (j : ℕ) := decide (j ≠ 0)
def answer (j : ℕ) := decide (j ≠ 1)
def test (j : ℕ) : Node → Prop := if j=0 then exactTest else compareTest (answer j)

def value (n : ℕ) := decide (n.unpair.2.unpair.2.unpair.1 ≠ 0)
def output (n : ℕ) := n.unpair.2.unpair.2.unpair.2

def accept (w : Page) := test w.1 (w.2.map value,w.2.map output) ∧
  Ledger.test (w.2.map Rates.Name.head) (Rates.Name.checkIndex (Rates.Name.last w.2))

theorem pr_test : PrimrecPred fun z : ℕ × Node => test z.1 z.2 := by
  have h₀ : PrimrecPred fun z : ℕ × Node => z.1 = 0 := by fun_prop
  have h₁ : PrimrecPred fun z : ℕ × Node => z.1 = 1 := by fun_prop
  have hp := pr_exactTest.comp (Primrec.snd (α := ℕ))
  have hs (b) := (pr_compareTest b).comp (Primrec.snd (α := ℕ))
  refine ((h₀.and hp).or (h₀.not.and ((h₁.and (hs false)).or (h₁.not.and (hs true))))).of_eq
    fun z => ?_
  by_cases h : z.1 = 0
  · simp [test,h]
  by_cases he : z.1 = 1 <;> simp [test,h,answer,he]

@[fun_prop] theorem pr_value : Primrec value := by unfold value; fun_prop
@[fun_prop] theorem pr_output : Primrec output := by unfold output; fun_prop

theorem pr_accept : PrimrecPred accept := by
  unfold accept
  apply PrimrecPred.and
  · exact pr_test.comp (by fun_prop : Primrec fun w : Page => (w.1,w.2.map value,w.2.map output))
  unfold Rates.Name.head Rates.Name.checkIndex Rates.Name.last; fun_prop

def series : Series 4 where
  accept := accept
  band w := steady (rates (side w.1) (w.2.map value))
  ca := pr_accept.computablePred
  cb := by
    have hc (b) : Primrec (fun w : Page => steady (rates b (w.2.map value))) := by
      unfold steady; fun_prop
    exact (Primrec.ite (by fun_prop : PrimrecPred fun w : Page => w.1 = 0) (hc false)
      (hc true)).to_comp.of_eq fun w => by by_cases h : w.1 = 0 <;> simp [side,h]
  good _ := good ..

def letters (x : ℕ → ℕ) := value ∘ x
def replies (x : ℕ → ℕ) := output ∘ x
def Admits (j : ℕ) (x : ℕ → ℕ) := ∀ k, accept (note j x k)

theorem tested_of (ha : Admits j x) : tested (test j) (letters x) (replies x) := by
  intro k
  have hh := (ha k).1
  simp only [note,map_initial] at hh
  exact hh

theorem immune (ha : Admits j x) : ¬ Dominated x := by
  apply Ledger.diagonal (y := Rates.Name.head ∘ x) _ (fun k => Nat.unpair_left_le _)
  intro k
  have hh := (ha k).2
  simp only [note,map_initial] at hh
  exact ⟨_,hh⟩

structure Prefix where
  delay : ℕ → ℕ
  bound : ℕ → ℕ
  valid : ∀ n, Ledger.test (initial delay n) (bound n)

theorem prefix_exists : Nonempty Prefix := by
  obtain ⟨u,h⟩ := diagonal_exists
  choose v hv using h
  exact ⟨u,v,hv⟩

namespace Prefix

variable (D : Prefix)

def pack (c : Bits) (y : ℕ → ℕ) (i : ℕ) :=
  Nat.pair (D.delay i) (Nat.pair (D.bound (i+1)) (Nat.pair (if c i then 1 else 0) (y i)))

@[simp] theorem letters_pack (c y) : letters (D.pack c y) = c := by
  funext i; cases hi : c i <;> simp [letters,value,pack,hi,Nat.unpair_pair]

@[simp] theorem replies_pack (c y) : replies (D.pack c y) = y := by
  funext i; simp [replies,output,pack,Nat.unpair_pair]

theorem admits (ht : tested (test j) c y) : Admits j (D.pack c y) := by
  intro k
  constructor
  · simp only [note,map_initial]
    change test j (node (letters (D.pack c y)) (replies (D.pack c y)) (k+1))
    rw [letters_pack,replies_pack]; exact ht k
  simp only [note,map_initial,Rates.Name.last_eq,Rates.Name.head,Rates.Name.checkIndex,
    pack,Nat.unpair_pair]
  exact D.valid _

end Prefix

end Line

end Attainable
end
