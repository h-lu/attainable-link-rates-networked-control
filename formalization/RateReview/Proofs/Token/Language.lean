module

public import RateReview.Proofs.Token.Delay

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Token
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}
    {T : ℕ × List ℕ → Prop} {X : Kind}

variable {A : Type} {p : A → Symbol} {u : ℕ → Option A} {v : ℕ → A}
    {w : Trace} {e d : Bool} {δ : ℝ}

def next : Symbol → Symbol → Prop
  | some x,some y => if x.2=finish then y.2=birth else y.2 ≠ birth ∧ y.1=x.1
  | _,_ => True

def sign (x : Symbol) := (x.getD (false,rest)).1

def scan (w : Trace) (a r : ℕ) := fun j => sign (w (a+(r+2)*j))

def good (T : ℕ × List ℕ → Prop) (w : Trace) :=
  (∀ t, next (w t) (w (t+1))) ∧
  ∀ a r k d, Block w a r d → (∀ i < (r+2)*k, w (a+i) ≠ none) →
    Ternary.passes T r (initial (scan w a r) k)

def padded (l : List Symbol) : Trace := fun i => l.getD i none

def visible (l : List Symbol) (a r k : ℕ) :=
  a+r+1 < l.length ∧ a+(r+2)*k ≤ l.length ∧
    (∀ i < (r+2)*k, padded l (a+i) ≠ none) ∧
    Block (padded l) a r (sign (padded l a))

def test (T : ℕ × List ℕ → Prop) (l : List Symbol) :=
  (∀ i < l.length-1, next (padded l i) (padded l (i+1))) ∧
  ∀ a < l.length, ∀ r < l.length, ∀ k < l.length,
    ¬ visible l a r k ∨ Ternary.passes T r (initial (scan (padded l) a r) k)

@[fun_prop] theorem pr_padded : Primrec (fun z : List Symbol × ℕ => padded z.1 z.2) :=
  by unfold padded; fun_prop

@[fun_prop] theorem pr_sign : Primrec sign := Primrec.dom_finite _
@[fun_prop] theorem pr_next : PrimrecPred (fun z : Symbol × Symbol => next z.1 z.2) :=
  ⟨inferInstance,Primrec.dom_finite _⟩

theorem block_iff : Block w a r d ↔ w a = some (d,birth) ∧
    (∀ i < r, w (a+i+1) = some (d,rest)) ∧ w (a+r+1) = some (d,finish) :=
  ⟨fun h => ⟨h.first,h.body,h.last⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

@[fun_prop] theorem pr_visible :
    PrimrecPred (fun z : List Symbol × ℕ × ℕ × ℕ => visible z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  simp only [visible,block_iff]; fun_prop

theorem pr_test (ht : PrimrecPred T) : PrimrecPred (test T) := by
  have hp := Ternary.pr_passes ht
  unfold test scan; fun_prop

theorem mode {z z' : Trace} (he : ∀ j < N, z j = z' j) (hl : a+r+1<N)
    (h : Block z a r d) : Block z' a r d :=
  ⟨(he _ (by omega)).symm.trans h.first,fun i hi =>
    (he _ (by omega)).symm.trans (h.body _ hi),(he _ hl).symm.trans h.last⟩

theorem index_lt (hi : i < k) : (r+2)*i < (r+2)*k :=
  Nat.mul_lt_mul_of_pos_left hi (by omega)

theorem scans {z z' : Trace} (he : ∀ j < N, z j = z' j) (hl : a+(r+2)*k ≤ N) :
    initial (scan z a r) k = initial (scan z' a r) k :=
  initial_congr fun j hj => congrArg sign (he _ (by have := index_lt (r := r) hj; omega))

theorem checked : good T w ↔ ∀ t, test T (initial w t) := by
  have he (t j) (hj : j < t) : padded (initial w t) j = w j := getD_initial hj _
  constructor
  · intro hw t
    simp only [test,length_initial]
    refine ⟨fun i hi => ?_,fun a _ r _ k _ => or_iff_not_imp_left.mpr (fun h => ?_)⟩
    · rw [he _ _ (by omega),he _ _ (by omega)]; exact hw.1 _
    obtain ⟨hl,hm,hv,hb⟩ := not_not.mp h
    rw [length_initial] at hl hm
    rw [scans (he t) hm]
    apply hw.2 a r k _ (mode (he t) hl hb)
    intro i hi
    rw [← he t _ (by omega : a+i<t)]; exact hv i hi
  intro hw
  simp only [test,length_initial] at hw
  refine ⟨fun i => ?_,fun a r k d hb hv => ?_⟩
  · simpa only [he _ _ (by omega : i < i+2),he _ _ (by omega : i+1 < i+2)] using
      (hw (i+2)).1 i (by omega)
  let t := a+r+k+(r+2)*k+2
  have hl : a+r+1<t := by omega
  have hm : a+(r+2)*k ≤ t := by omega
  rw [← scans (he t) hm]
  apply ((hw t).2 a (by omega) r (by omega) k (by omega)).resolve_left
  apply not_not.mpr
  simp only [visible,length_initial]
  refine ⟨hl,hm,fun i hi => ?_,?_⟩
  · rw [he t _ (by omega)]; exact hv i hi
  rw [he t a (by omega),hb.first]
  exact mode (fun j hj => (he t j hj).symm) hl hb

theorem shift {v : Trace} (hw : good T w) (h : ∀ i, v i = w (a+i)) : good T v := by
  constructor
  · intro t
    rw [h,h,← Nat.add_assoc]; exact hw.1 _
  intro b r k d hb hv
  have hs : scan v b r = scan w (a+b) r := by funext; simp only [scan,h,Nat.add_assoc]
  rw [hs]
  apply hw.2 (a+b) r k d
  · simpa only [block_iff,h,Nat.add_assoc] using hb
  simpa only [h,Nat.add_assoc] using hv

theorem shift_test (hw : good T w) (a t) :
    test T (initial (fun j => w (a+j)) t) :=
  checked.mp (shift hw (a := a) (fun _ => rfl)) t

end Token

end Attainable
end
