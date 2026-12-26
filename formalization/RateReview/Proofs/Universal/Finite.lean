module

public import RateReview.Proofs.Universal.Choice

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

def data (c : Bits) (i : ℕ) := c (2*i)

@[simp] theorem data_pad (z) : data (pad z) = z := funext fun i => even z marker i

def address (c : Bits) (b : Bool) (l : List ℕ) :=
  2*(2*index (initial (data c) l.length,l)+side b)

def slot (l : List ℕ) (t : Move) :=
  record (t.1++[t.2.2]) (t.2.1++[l.getD (record t.1 t.2.1 (t.2.2+1)) 0]) 0

def ask (u : List Bool) (b : Bool) (l : List ℕ) :=
  2*(2*index (initial (fun i => u.getD (2*i) false) l.length,l)+side b)

def fits (b : Bool) (p : Node) (t : Move) :=
  2*t.1.length ≤ p.1.length ∧ 2*t.2.1.length ≤ p.1.length ∧
  ask p.1 b t.1 < p.1.length ∧ ask p.1 (!b) t.2.1 < p.1.length ∧
  record t.1 t.2.1 0 < p.2.length ∧ record t.1 t.2.1 (t.2.2+1) < p.2.length ∧
  slot p.2 t < p.2.length

def holds (b : Bool) (p : Node) (t : Move) :=
  p.2.getD (record t.1 t.2.1 0) 0 ≠ 1 ∨ p.1.getD (ask p.1 b t.1) false ≠ true ∨
    (p.1.getD (ask p.1 (!b) t.2.1) false = true ∧ p.2.getD (slot p.2 t) 0 = 1)

def read (k : ℕ) : Move := License.decode ([],[],0) k

def compareTest (b : Bool) (p : Node) :=
  (record [] [] 0 ≥ p.2.length ∨ p.2.getD (record [] [] 0) 0 = 1) ∧
  ∀ k < p.2.length, ¬fits b p (read k) ∨ holds b p (read k)

@[fun_prop] theorem pr_rec : Primrec fun z : Move => record z.1 z.2.1 z.2.2 :=
  Primrec.encode

@[fun_prop] theorem pr_slot : Primrec fun z : List ℕ × Move => slot z.1 z.2 := by
  unfold slot; fun_prop

@[fun_prop] theorem pr_ask (b : Bool) : Primrec fun z : List Bool × List ℕ => ask z.1 b z.2 := by
  unfold ask; fun_prop

@[fun_prop] theorem pr_fits (b) : PrimrecPred fun z : Node × Move => fits b z.1 z.2 := by
  unfold fits; fun_prop

@[fun_prop] theorem pr_holds (b) : PrimrecPred fun z : Node × Move => holds b z.1 z.2 := by
  unfold holds; fun_prop

theorem pr_compareTest (b) : PrimrecPred (compareTest b) := by
  unfold compareTest read; fun_prop

theorem ask_eq (l : List ℕ) (b) (h : 2*l.length ≤ n) :
    ask (initial c n) b l = address c b l := by
  have he : initial (fun i => (initial c n).getD (2*i) false) l.length =
      initial (data c) l.length :=
    initial_congr fun i hi => getD_initial (by omega : 2*i < n) false
  rw [ask,he]; rfl

theorem slot_eq (t : Move) (h : record t.1 t.2.1 (t.2.2+1) < n) :
    slot (initial y n) t = record (t.1 ++ [t.2.2])
      (t.2.1 ++ [reply y t.1 t.2.1 t.2.2]) 0 := by
  rw [slot,getD_initial h]; rfl

def correct (c : Bits) (y : ℕ → ℕ) (b : Bool) (t : Move) :=
  related y t.1 t.2.1 → tree (data c) b t.1 → tree (data c) (!b) t.2.1 ∧
    related y (t.1 ++ [t.2.2]) (t.2.1 ++ [reply y t.1 t.2.1 t.2.2])

theorem local_iff {b : Bool} {t} (h : fits b (node c y n) t) :
    holds b (node c y n) t ↔ correct c y b t := by
  simp only [fits,node,length_initial] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  simp only [holds,node,getD_initial h₅,getD_initial h₃,getD_initial h₄,getD_initial h₇]
  rw [ask_eq _ _ h₁,ask_eq _ _ h₂,slot_eq _ h₆]
  simp only [correct,tree,related,imp_iff_not_or,ne_eq]
  rfl

theorem eventually_fits (c y b t) :
    ∀ᶠ n : ℕ in atTop, fits b (node c y n) t := by
  filter_upwards [eventually_ge_atTop (2*t.1.length),
    eventually_ge_atTop (2*t.2.1.length),eventually_gt_atTop (address c b t.1),
    eventually_gt_atTop (address c (!b) t.2.1),eventually_gt_atTop (record t.1 t.2.1 0),
    eventually_gt_atTop (record t.1 t.2.1 (t.2.2+1)),
    eventually_gt_atTop (record (t.1 ++ [t.2.2])
      (t.2.1 ++ [reply y t.1 t.2.1 t.2.2]) 0)] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [fits,node,length_initial,ask_eq _ _ h₁,ask_eq _ _ h₂,slot_eq _ h₆]
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

theorem compare_iff {b : Bool} :
    tested (compareTest b) c y ↔ proofOf (tree (data c) b) (tree (data c) (!b)) y := by
  constructor
  · intro h
    constructor
    · let i := record [] [] 0
      have hh := (h i).1
      simp only [node,length_initial] at hh
      exact (getD_initial (f := y) (Nat.lt_succ_self i) 0).symm.trans
        (hh.resolve_left (Nat.not_succ_le_self _))
    intro p q i
    let t : Move := (p,q,i)
    let k := Encodable.encode t
    obtain ⟨n,hn,hk⟩ := ((eventually_fits c y b t).and (eventually_gt_atTop k)).exists
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hu := (h m).2 k (by simpa using hk)
    have he : read k = t := License.decode_encode _ t
    rw [he] at hu
    exact (local_iff hn).mp (hu.resolve_left (not_not.mpr hn))
  intro h k
  constructor
  · by_cases hi : record [] [] 0 < k+1
    · exact .inr ((getD_initial hi _).trans h.1)
    exact .inl (by simpa only [node_right] using le_of_not_gt hi)
  intro j _
  by_cases hn : fits b (node c y (k+1)) (read j)
  · exact .inr ((local_iff hn).mpr (h.2 _ _ _))
  exact .inl hn

theorem allowed {b : Bool} :
    (∃ y, tested (compareTest b) c y) ↔ permitted (data c) b :=
  ⟨fun ⟨_,h⟩ => enough (compare_iff.mp h),fun h =>
    (code_exists h).imp (fun _ h' => compare_iff.mpr h')⟩

end Universal

end Attainable
end
