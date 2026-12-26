module

public import RateReview.Proofs.Rhythm.Beats

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rhythm
open Effective QE Grid Necessity Reel

variable {d : ℕ} {i : Fin d} {k m t n a : ℕ} {q : RatVec d}

abbrev Band (d : ℕ) := RatVec d × RatVec d × ℕ
def steady (q : RatVec d) : Band d := (q,q,0)
def Good (r : Band d) := unit r.1 ∧ unit r.2.1 ∧ point r.1 ≤ point r.2.1

def strip (r : Band d) : Word (Column d) :=
  once (initial (letter r.2.1) r.2.2) ++ cycle (initial (letter r.1) (period r.1))

@[fun_prop] theorem pr_strip : Primrec (strip (d := d)) := by
  unfold strip once cycle initial
  fun_prop

theorem block_eq {f g : ℕ → ℝ} {b : ℕ} (h : ∀ t < n, f (a+t) = g (b+t)) :
    blockCost f a n = blockCost g b n :=
  Finset.sum_congr rfl fun t ht => h t (Finset.mem_range.mp ht)

def price (r : Band d) (i : Fin d) (t : ℕ) := cost i (front (strip r) t)

variable {r : Band d}

theorem at_pulse (ht : t < r.2.2) : price r i t = bits r.2.1 i t := by
  rw [price,strip,first _ _ (by simpa using ht)]
  simp only [initial,List.getElem_map,List.getElem_range]
  rfl

theorem at_tail (r : Band d) (i t) : price r i (r.2.2+t) = bits r.1 i t := by
  have he := past (initial (letter r.2.1) r.2.2)
    (cycle (initial (letter r.1) (period r.1))) t
  rw [length_initial,lap] at he
  rw [price,strip,he]; rfl

theorem pulse (i : Fin d) (h : a + n ≤ r.2.2) :
    blockCost (price r i) a n = blockCost (bits r.2.1 i) a n :=
  block_eq (fun _ ht => at_pulse (by omega))

theorem tail (r : Band d) (i a n) :
    blockCost (price r i) (r.2.2+a) n = blockCost (bits r.1 i) a n :=
  block_eq (fun t _ => by rw [Nat.add_assoc,at_tail])

theorem lower_pulse (h : Good r) (i) :
    r.2.2 * point r.2.1 i ≤ blockCost (price r i) 0 r.2.2 := by
  rw [pulse _ (by omega)]
  exact lower h.2.1 i _

theorem lower_price (h : Good r) (i n) :
    n * point r.1 i ≤ blockCost (price r i) 0 n := by
  rcases le_or_gt n r.2.2 with h'|h'
  · rw [pulse _ (by omega)]
    exact (mul_le_mul_of_nonneg_left (h.2.2 i) (Nat.cast_nonneg _)).trans (lower h.2.1 i _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h'.le
  rw [blockCost_add,zero_add,← Nat.add_zero r.2.2,tail,Nat.add_zero,Nat.cast_add,add_mul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (h.2.2 i) (Nat.cast_nonneg _)).trans (lower_pulse h i))
    (lower h.1 i k)

theorem upper_price (h : Good r) (i a n) {x B : ℝ} (hx : point r.1 i ≤ x)
    (hb : 0 ≤ B) (hh : point r.2.1 i ≤ x ∨ r.2.2 ≤ B) :
    blockCost (price r i) a n ≤ n * x + B + 2 := by
  have hp (m : ℕ) (hm : m ≤ r.2.2) :
      m * point r.2.1 i ≤ m * x + B := by
    rcases hh with ht|ht
    · exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right hb)
    have he : (m : ℝ) ≤ B := (Nat.cast_le.mpr hm).trans ht
    have ht' := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ((h.1 i).1.trans hx)
    linarith [mul_le_mul_of_nonneg_left (h.2.1 i).2 (Nat.cast_nonneg (α := ℝ) m)]
  rcases le_or_gt (a+n) r.2.2 with hh'|hh'
  · rw [pulse _ hh']
    linarith [upper h.2.1 i a n,hp n (by omega)]
  rcases le_or_gt r.2.2 a with ha|ha
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [tail]
    linarith [upper h.1 i s n,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ha.le
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  rw [blockCost_add,pulse _ (by omega),← hk,← Nat.add_zero r.2.2,tail,Nat.cast_add]
  linarith [upper h.2.1 i a k,hp k (by omega),upper h.1 i 0 s,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) s)]

end Rhythm

end Attainable
end
