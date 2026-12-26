module

public import RateReview.Proofs.Flow.Trail

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Flow
open Effective QE


variable {g : TestGraph} {b : List Fraction}

variable {u v : ℕ} {l p : List (Arc g)} {w : ℕ → Arc g}

theorem integral_multiple (f : Arc g → ℚ) (hf : ∀ a, 0 ≤ f a) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : Arc g → ℕ, ∀ a, (c a : ℚ) = N * f a := by
  let N := ∏ a, (f a).den
  have hN : 0 < N := Finset.prod_pos fun _ _ => Rat.den_pos _
  have hc (a : Arc g) : ∃ m : ℕ, (m : ℚ) = N * f a := by
    have hd : (f a).den ∣ N :=
      Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ a)
    obtain ⟨k,hk⟩ := hd
    refine ⟨(f a).num.toNat * k,?_⟩
    have h : ((f a).num.toNat : ℚ) = (f a).num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hf a))
    rw [hk,Nat.cast_mul,Nat.cast_mul,h]
    have hn : ((f a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f a).den_pos.ne'
    rw [(div_eq_iff hn).mp (Rat.num_div_den (f a))]; ring
  exact ⟨N,hN,Classical.axiomOfChoice hc⟩

theorem tour (hg : TestOK b.length g) (hc : Circulation g b) :
    ∃ u v p l, u ∈ g.2.1 ∧ Path g u p v ∧ Path g v l v ∧ 0 < l.length ∧
      ∀ e : Fin b.length,
        (l.map fun a => (arcCost g a e.val : ℝ)).sum ≤ rat (b.get e) * (l.length : ℝ) := by
  obtain ⟨f,hf,hs,hv,hle,ht⟩ := hc
  obtain ⟨N,hN,c,he⟩ := integral_multiple f hf
  have hp : (0:ℚ) < N := Nat.cast_pos.mpr hN
  have hb : Balanced g c := by
    intro v
    have h := congrArg (fun x : ℚ => N*x) (hv v)
    simp only [Finset.mul_sum,mul_ite,mul_zero,← he] at h
    unfold outgoing incoming degree
    exact Nat.cast_injective (R := ℚ) (by simpa only [Nat.cast_sum,apply_ite (Nat.cast : ℕ → ℚ),
      Nat.cast_zero] using h)
  have hpos : (fun a => 0 < c a) = (fun a => 0 < f a) := by
    funext a
    exact propext (by rw [← Nat.cast_pos (α := ℚ),he,mul_pos_iff_of_pos_left hp])
  obtain ⟨u,v,p,l,hu,hp',hl,hn,hu'⟩ := euler hg hb
    (by rw [hpos]; exact (connected_iff _).mp ht)
  refine ⟨u,v,p,l,hu,hp',hl,hn,fun e => ?_⟩
  have he' (a) : (l.count a : ℚ) = N*f a := by rw [← he,← hu']; rfl
  have hlen : (l.length : ℚ) = N := by rw [← count_sum,Nat.cast_sum]; simp_rw [he',← Finset.mul_sum,hs,mul_one]
  rw [list_sum_count]
  simp only [nsmul_eq_mul]
  have h : (∑ a, (l.count a : ℚ) * (arcCost g a e.val : ℚ)) ≤ rat (b.get e) * l.length := by
    simp_rw [he',mul_assoc,← Finset.mul_sum,hlen,mul_comm (rat _)]
    exact mul_le_mul_of_nonneg_left (hle e) hp.le
  exact_mod_cast h

def Follows (g : TestGraph) (w : ℕ → Arc g) (u : ℕ) :=
  (endpoints g (w 0)).1 = u ∧ ∀ t, (endpoints g (w t)).2 = (endpoints g (w (t+1))).1

theorem prepend (hp : Path g u p v) (hw : Follows g w v) :
    ∃ z, Follows g z u ∧ ∀ i, z (p.length+i) = w i := by
  induction hp with
  | nil => exact ⟨w,hw,by simp⟩
  | @cons u v z a p he hp ih =>
    obtain ⟨y,hy,he'⟩ := ih hw
    let z' : ℕ → Arc g := fun n => Nat.casesOn (motive := fun _ => Arc g) n a y
    refine ⟨z',⟨by change (endpoints g a).1 = _; rw [he],?_⟩,fun i => ?_⟩
    · intro t
      cases t with
      | zero => change (endpoints g a).2 = (endpoints g (y 0)).1; rw [he,hy.1]
      | succ t => exact hy.2 t
    · rw [List.length_cons,Nat.succ_add]
      exact he' i

theorem Path.start (h : Path g u l v) (hn : 0 < l.length) :
    (endpoints g l[0]).1 = u := by
  cases h with
  | nil => simp at hn
  | cons he _ => simp only [List.getElem_cons_zero,he]

theorem Path.adjacent (h : Path g u l v) (i : ℕ) (hi : i+1 < l.length) :
    (endpoints g l[i]).2 = (endpoints g l[i+1]).1 := by
  induction h generalizing i with
  | nil => simp at hi
  | cons he h ih =>
    cases i with
    | zero =>
      rw [List.getElem_cons_zero,List.getElem_cons_succ,he,h.start]
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

def loop (l : List (Arc g)) (h : 0 < l.length) (i : ℕ) : Arc g :=
  l[i % l.length]'(Nat.mod_lt _ h)

theorem loop_follows (hl : Path g v l v) (hn : 0 < l.length) : Follows g (loop l hn) v := by
  refine ⟨by simpa [loop] using hl.start hn,fun i => ?_⟩
  let j := i % l.length
  have hj : j < l.length := Nat.mod_lt _ hn
  have h' := (hl.append hl).adjacent j (by rw [List.length_append]; omega)
  rw [List.getElem_append_left hj] at h'
  have heq : loop l hn (i+1) = loop l hn (j+1) := by
    unfold loop
    simp only [j,Nat.mod_add_mod]
  rw [heq]
  unfold loop
  by_cases h : j+1 < l.length
  · rw [List.getElem_append_left h] at h'
    simpa only [Nat.mod_eq_of_lt h] using h'
  · have he : j+1 = l.length := by omega
    rw [List.getElem_append_right (by omega)] at h'
    simpa only [he,Nat.sub_self,Nat.mod_self] using h'

theorem periodic_walk (hg : TestOK b.length g) (hc : Circulation g b) :
    ∃ w, Walk g w ∧ ∃ k n, 0 < n ∧ (∀ t ≥ k, w (t+n) = w t) ∧
      ∀ e : Fin b.length, average (fun i => arcCost g (w i) e.val) k n ≤ rat (b.get e) := by
  obtain ⟨u,v,p,l,hu,hp,hl,hn,hc⟩ := tour hg hc
  obtain ⟨w,hw,he⟩ := prepend hp (loop_follows hl hn)
  refine ⟨w,⟨hw.1.symm ▸ hu,hw.2⟩,p.length,l.length,hn,fun t ht => ?_,fun e => ?_⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_assoc,he,he]
    simp [loop]
  · rw [average,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    apply le_trans (le_of_eq _) (hc e)
    have h : initial (fun i => w (p.length+i)) l.length = l := by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      simp [initial,he,loop,Nat.mod_eq_of_lt hi']
    conv_rhs => rw [← h]
    simp only [initial,List.map_map,Function.comp_def]
    rw [map_range_ofFn _ (fun i : Fin l.length => (arcCost g (w (p.length+i.val)) e.val : ℝ))
      (fun i => rfl),List.sum_ofFn]
    exact (Fin.sum_univ_eq_sum_range _ _).symm

end Flow

end Attainable
end
