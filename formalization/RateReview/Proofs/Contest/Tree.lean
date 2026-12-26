module

public import RateReview.Proofs.Contest.Levels

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Contest
open Effective Grid Relay Reel Script Nat.Partrec


def attempt (i t : ℕ) := Code.evaln t (Denumerable.ofNat Code i) i
def value (b : Bool) : ℕ := if b then 1 else 0

def Tree (l : List Bool) :=
  ∀ i < l.length, attempt i l.length ≠ some (value (l.getD i false))

def key (n i : ℕ) := decide (attempt i n = some 0)

@[fun_prop] theorem pr_value : Primrec value := Primrec.dom_finite _
@[fun_prop] theorem pr_attempt : Primrec (fun z : ℕ × ℕ => attempt z.1 z.2) := by
  unfold attempt; fun_prop

@[fun_prop] theorem pr_key : Primrec (fun z : ℕ × ℕ => key z.1 z.2) := by unfold key; fun_prop
@[fun_prop] theorem pr_tree : PrimrecPred Tree := by unfold Tree; fun_prop

theorem key_works {i n} (hi : i ≤ n) : Tree (initial (key n) i) := by
  intro j hj he
  rw [length_initial] at hj he
  simp only [initial,List.getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,
    Option.getD_some] at he
  have hn : attempt j n = some (value (key n j)) := Code.evaln_mono hi he
  by_cases h : attempt j n = some 0
  · rw [h,show key n j = true from decide_eq_true h] at hn
    contradiction
  · apply h
    rwa [show key n j = false from decide_eq_false h] at hn

theorem escape {b : ℕ → Bool} (hb : Computable b)
    (h : ∀ i, Tree (initial b (i+1))) : False := by
  obtain ⟨c,hc⟩ := (computes_iff _).mp (pr_value.to_comp.comp hb)
  let i := Encodable.encode c
  obtain ⟨t,ht⟩ := Code.evaln_complete.mp (hc i)
  let j := i+t
  have hi : i < j+1 := by unfold j; omega
  apply h j i (by rwa [length_initial])
  rw [length_initial,attempt,show Denumerable.ofNat Code i = c from Denumerable.ofNat_encode _]
  simp only [initial,List.getD,List.getElem?_map,List.getElem?_range hi,Option.map_some,
    Option.getD_some]
  exact Code.evaln_mono (by unfold j; omega) ht

end Contest

end Attainable
end
