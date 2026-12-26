module

public import RateReview.Proofs.Score.Builder

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


open List.Vector

theorem run_test {i j : ℕ} {s t : Store} :
    Run (single (.test i j)) s t ↔ s i = s j ∧ t = s := run_single _

theorem run_n {C : Chart} {k : ℕ} (ht : Total C)
    (hi : ∀ s t, Run C s t → t k = s k + 1) (s : Store) (n : ℕ) :
    ∃ t, ReflTransGen (Run C) s t ∧ t k = s k + n := by
  induction n with
  | zero => exact ⟨_,.refl,rfl⟩
  | succ n ih =>
    obtain ⟨t,h,hk⟩ := ih
    obtain ⟨u,hu⟩ := ht t
    exact ⟨u,h.tail hu,(hi _ _ hu).trans (by rw [hk]; rfl)⟩

theorem run_invariant {C : Chart} {s t : Store} (I : Store → Prop)
    (h : ReflTransGen (Run C) s t) (h₀ : I s)
    (hi : ∀ s t, Run C s t → I s → I t) : I t := by
  induction h with
  | refl => exact h₀
  | tail _ ha ih => exact hi _ _ ha ih

def counted (k j : ℕ) (C D : Chart) :=
  seq (seq C (put (k+1) none 0)) (seq (repeatable D) (single (.test (k+1) j)))

theorem counted_write {k j : ℕ} {C D : Chart} {F : Store → ℕ → ℕ} (hj : j < k)
    (hc : Write C k (fun s => F s 0)) (hd : Total D)
    (hi : ∀ s t, Run D s t → t (k+1) = s (k+1)+1)
    (hs : ∀ s u v, Run D u v → Preserves k s u → u k = F s (u (k+1)) →
      Preserves k s v ∧ v k = F s (v (k+1))) :
    Write (counted k j C D) k fun s => F s (s j) := by
  let E := seq C (put (k+1) none 0)
  have he (s u) (h : Run E s u) : Preserves k s u ∧ u k = F s 0 ∧ u (k+1) = 0 := by
    obtain ⟨t,ht,hu⟩ := run_seq.mp h
    obtain ⟨hp,hk⟩ := hc.2 _ _ ht
    obtain ⟨hp',hk'⟩ := (write_put ..).2 _ _ hu
    exact ⟨hp.trans (hp'.mono (by omega)),(hp' _ (by omega : k < k+1)).trans hk,hk'⟩
  have he' (s u t) (h : Run E s u) (h' : ReflTransGen (Run D) u t) :
      Preserves k s t ∧ t k = F s (t (k+1)) := by
    obtain ⟨hu,hk,hk'⟩ := he s u h
    exact run_invariant (fun v => Preserves k s v ∧ v k = F s (v (k+1)))
      h' ⟨hu,by rwa [hk']⟩ fun u v h₁ h₂ => hs s u v h₁ h₂.1 h₂.2
  constructor
  · intro s
    obtain ⟨u,h⟩ := hc.1.seq (total_put _ none 0) s
    obtain ⟨t,h',hk⟩ := run_n hd hi u (s j)
    have hj' := (he' s u t h h').1 j hj
    rw [(he s u h).2.2,zero_add,← hj'] at hk
    exact ⟨t,run_seq.mpr ⟨_,h,run_seq.mpr ⟨_,run_repeatable.mpr h',run_test.mpr ⟨hk,rfl⟩⟩⟩⟩
  · intro s t h
    obtain ⟨u,hu,h'⟩ := run_seq.mp h
    obtain ⟨v,hv,ht⟩ := run_seq.mp h'
    obtain ⟨hi,rfl⟩ := run_test.mp ht
    obtain ⟨hp,hk⟩ := he' _ _ _ hu (run_repeatable.mp hv)
    exact ⟨hp,hk.trans (by rw [hi,hp _ hj])⟩

theorem recursive {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Builds f) (hg : Builds g) :
    Builds (fun v : List.Vector ℕ (n+1) =>
      v.head.rec (f v.tail) fun y z => g (y ::ᵥ z ::ᵥ v.tail)) := by
  intro k a ha
  let b (i : Fin n) := a i.succ
  let F (s : Store) (m : ℕ) : ℕ := m.rec (f (read s b)) fun i z => g (i ::ᵥ z ::ᵥ read s b)
  obtain ⟨C,hc⟩ := hf k b fun i => ha _
  let d : Fin (n+2) → ℕ := Fin.cons (k+1) (Fin.cons k b)
  have hd : ∀ i, d i < k+2 := by
    intro i
    cases i using Fin.cases with
    | zero => simp [d]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [d]
      | succ i => simp [d,b]; have := ha i.succ; omega
  obtain ⟨D,ht,hD⟩ := hg (k+2) d hd
  let D' := seq (seq D (put k (some (k+2)) 0)) (put (k+1) (some (k+1)) 1)
  have hD' (s t : Store) (h : Run D' s t) :
      t (k+1) = s (k+1) + 1 ∧ Preserves k s t ∧
        t k = g (s (k+1) ::ᵥ s k ::ᵥ read s b) := by
    obtain ⟨v,hv,h'⟩ := run_seq.mp h
    obtain ⟨u,hu,hv'⟩ := run_seq.mp hv
    obtain ⟨hp,he⟩ := hD _ _ hu
    rw [run_put.mp hv'] at h'
    rw [run_put.mp h']
    change u (k+2) = g (read s (Fin.cons (k+1) (Fin.cons k b))) at he
    rw [read_cons,read_cons] at he
    refine ⟨?_,fun i hi => ?_,?_⟩
    · simp [val,hp (k+1) (by omega)]
    · simp [Function.update_of_ne hi.ne,Function.update_of_ne (show i ≠ k+1 by omega),
        hp i (by omega)]
    · simp [val,he]
  refine ⟨counted k (a 0) C D',?_⟩
  have hc' := counted_write (F := F) (D := D') (ha 0) hc
    ((ht.seq (total_put _ _ _)).seq (total_put _ _ _)) (fun s t h => (hD' s t h).1)
  have he : (fun s : Store => (read s a).head.rec (motive := fun _ => ℕ) (f (read s a).tail)
      (fun i z => g (i ::ᵥ z ::ᵥ (read s a).tail))) = (fun s => F s (s (a 0))) := by
    funext s
    rw [read_head,read_tail]
  rw [he]
  apply hc'
  intro s u v h hu hk
  obtain ⟨hi,hp,hv⟩ := hD' _ _ h
  refine ⟨hu.trans hp,?_⟩
  rw [hv,hi,hk,hu.read_eq (a := b) (fun _ => ha _)]

theorem builds {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) : Builds f := by
  induction hf with
  | zero =>
    intro k a _
    exact ⟨_,write_put k none 0⟩
  | succ =>
    intro k a _
    simp only [read_head]
    exact ⟨_,write_put k (some (a 0)) 1⟩
  | get i =>
    intro k a _
    simp only [read_get]
    exact ⟨_,write_put k (some (a i)) 0⟩
  | comp g _ _ ih ihg => exact compose g ih ihg
  | prec _ _ ih ihg => exact recursive ih ihg

end Score

end Attainable
end
