module

public import RateReview.Proofs.Ternary.Samples

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ternary
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}

variable {T : ℕ × List ℕ → Prop} {w : List Bool} {z : List ℕ}

open Contest Index

def slow (v : ℕ × List ℕ) :=
  ∀ i < v.2.length-1, ∀ t < v.2.length,
    ¬done (failure v.1 (v.2.getD 0 0) i (v.2.getD (i+1) 0)) t

theorem slow_iff (x : ℕ → ℕ) (n j) :
    slow (n,initial x j) ↔
      ∀ i < j-1, ∀ t < j, ¬done (failure n (x 0) i (x (i+1))) t := by
  simp only [slow,length_initial]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [getD_initial (by omega : 0<j),getD_initial (by omega : i+1<j)]

def viable (n a i s m : ℕ) := ∀ t < s, ¬done (failure n a i m) t

theorem least {v : ℕ → ℕ → ℕ}
    (ha : ∀ i, ∃ m, NeverHalts (failure n a i m))
    (hv : ∀ i s m, viable n a i s m → v s i ≤ m)
    (hh : ∀ i s, viable n a i s (v s i)) (i) :
    ∀ᶠ s in atTop, v s i = Nat.find (ha i) := by
  let u := Nat.find (ha i)
  have ht (j) (hj : j ∈ Finset.range u) : ∀ᶠ s in atTop, ¬viable n a i s j := by
    have hn : ¬NeverHalts (failure n a i j) := Nat.find_min (ha i) (Finset.mem_range.mp hj)
    rw [never_iff,not_forall] at hn
    obtain ⟨k,hk⟩ := hn
    filter_upwards [eventually_gt_atTop k] with s hs
    exact fun h => hk (h k hs)
  filter_upwards [(eventually_all_finset _).mpr ht] with s hs
  apply le_antisymm (hv _ _ _ (fun t _ => (never_iff _).mp (Nat.find_spec (ha i)) t))
  exact le_of_not_gt fun h => hs _ (Finset.mem_range.mpr h) (hh i s)

theorem fourth_level : Encodes slow .C Fourth := by
  refine ⟨by unfold slow; fun_prop,fun n h => ?_,fun n h => ?_⟩
  · obtain ⟨x,hx⟩ := h
    refine ⟨x 0,fun i => ⟨x (i+1),(never_iff _).mpr fun t => ?_⟩⟩
    exact (slow_iff ..).mp (hx (i+t+2)) _ (by omega) t (by omega)
  obtain ⟨a,ha⟩ := h
  have hex (i s) : ∃ m, viable n a i s m := by
    obtain ⟨m,hm⟩ := ha i
    exact ⟨m,fun t _ => (never_iff _).mp hm t⟩
  let v (s i) := Nat.find (hex i s)
  have hv (i s m) (h : viable n a i s m) : v s i ≤ m := Nat.find_min' _ h
  have hh (i s) : viable n a i s (v s i) := Nat.find_spec _
  have hc : Computable (fun z : ℕ × ℕ => v z.1 z.2) :=
    c_min (P := fun z : ℕ × ℕ => fun m => viable n a z.2 z.1 m)
      (f := fun z => v z.1 z.2) (by unfold viable; fun_prop)
      (fun z => hh z.2 z.1) (fun z m hi h => hi.not_ge (hv z.2 z.1 m h))
  let d (s i : ℕ) := if i=0 then a else v s (i-1)
  let y (i : ℕ) := if i=0 then a else Nat.find (ha (i-1))
  apply approximations (x := y) (d := d)
  · intro s j hj
    rw [slow_iff]
    intro i _ t ht
    simpa [d] using hh i s t (ht.trans_le hj)
  · have hpre : Primrec (fun z : ℕ × ℕ => (z.1,z.2-1)) := by fun_prop
    exact (c_ite (P := fun z : ℕ × ℕ => z.2=0) (by fun_prop) (.const a)
      (hc.comp hpre.to_comp)).of_eq fun _ => rfl
  rintro (_|i)
  · exact .of_forall fun _ => rfl
  simpa [d,y] using least ha hv hh i

end Ternary

end Attainable
end
