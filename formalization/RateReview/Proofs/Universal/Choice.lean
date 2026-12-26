module

public import RateReview.Proofs.Universal.Simulation

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Universal
open Effective Grid

open MeasureTheory PolishSpace
open scoped Topology

variable {a b c z : Bits} {x y : ℕ → ℕ} {k m n i j : ℕ}

def side (b : Bool) : ℕ := if b then 1 else 0

def tree (z : Bits) (b : Bool) : Tree := fun p =>
  z (2*index (initial z p.length,p) + side b) = true

def permitted (z : Bits) (b : Bool) := result (tree z b) (tree z (!b))

theorem cover (z) : ∃ b, permitted z b := by
  rcases total (tree z false) (tree z true) with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

theorem branch_iff (a b) :
    (branch (tree (weave a b) false) ↔ V a (weave a b)) ∧
    (branch (tree (weave a b) true) ↔ V b (weave a b)) := by
  simp only [branch,tree,length_initial,side,Bool.false_eq_true,ite_false,ite_true,
    Nat.add_zero,even,odd,V,Has,and_self,iff_self]

theorem no_choice {f : Bits → Bool} (hf : Measurable f) (hp : ∀ z, permitted z (f z)) :
    False := by
  have hm : MeasurableSet {z | f z = true} :=
    (measurableSet_singleton true).preimage hf
  obtain ⟨a,ha⟩ := representation hm.compl
  obtain ⟨b,hb⟩ := representation hm
  let z := weave a b
  obtain ⟨h₀,h₁⟩ := branch_iff a b
  have hv := hp z
  change branch (tree z false) ↔ V a z at h₀
  change branch (tree z true) ↔ V b z at h₁
  cases he : f z <;> rw [he] at hv
  · exact Bool.false_ne_true (he.symm.trans
      ((hb z).mp (h₁.mp (transfers hv (h₀.mpr ((ha z).mpr (by simp [he])))))))
  exact (ha z).mp (h₀.mp (transfers hv (h₁.mpr ((hb z).mpr he)))) he

abbrev Move := List ℕ × List ℕ × ℕ
def record (p q : List ℕ) (i : ℕ) := Encodable.encode (p,q,i)
def related (y : ℕ → ℕ) (p q : List ℕ) := y (record p q 0) = 1
def reply (y : ℕ → ℕ) (p q : List ℕ) (i : ℕ) := y (record p q (i+1))

def proofOf (T U : Tree) (y : ℕ → ℕ) :=
  related y [] [] ∧
  ∀ p q i, related y p q → T p → U q ∧ related y (p++[i]) (q++[reply y p q i])

theorem enough {T U : Tree} (h : proofOf T U y) : result T U :=
  ⟨related y,fun p q hp ht =>
    ⟨(h.2 p q 0 hp ht).1,fun i => ⟨_,(h.2 p q i hp ht).2⟩⟩,h.1⟩

theorem code_exists {T U : Tree} (h : result T U) : ∃ y, proofOf T U y := by
  obtain ⟨R,hR,hr⟩ := h
  have h (p q i) : ∃ j, R p q → T p → R (p++[i]) (q++[j]) := by
    by_cases hh : R p q ∧ T p
    · obtain ⟨j,hj⟩ := (hR _ _ hh.1 hh.2).2 i
      exact ⟨j,fun _ _ => hj⟩
    exact ⟨0,fun hp ht => (hh ⟨hp,ht⟩).elim⟩
  choose g hg using h
  let enc (t : Move) := if t.2.2 = 0 then (if R t.1 t.2.1 then 1 else 0) else
    g t.1 t.2.1 (t.2.2-1)
  let y n := enc (License.decode ([],[],0) n)
  have he (p q) : related y p q ↔ R p q := by
    simp only [related,record,y,License.decode_encode]; simp [enc]
  have hc (p q i) : reply y p q i = g p q i := by
    simp only [reply,record,y,License.decode_encode]; simp [enc]
  refine ⟨y,(he ..).mpr hr,fun p q i hp ht => ?_⟩
  rw [hc,he]
  exact ⟨(hR _ _ ((he ..).mp hp) ht).1,hg p q i ((he ..).mp hp) ht⟩

end Universal

end Attainable
end
