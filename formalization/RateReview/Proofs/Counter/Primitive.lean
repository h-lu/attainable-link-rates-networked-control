module

public import RateReview.Proofs.Counter.Builder

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Counter
open Effective Score


open List.Vector

theorem recursive {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Builds f) (hg : Builds g) :
    Builds (fun v : List.Vector ℕ (n+1) =>
      v.head.rec (f v.tail) fun y z => g (y ::ᵥ z ::ᵥ v.tail)) := by
  intro k a ha
  let b (i : Fin n) := a i.succ
  let F (s : Store) (m : ℕ) : ℕ := m.rec (f (read s b)) fun i z => g (i ::ᵥ z ::ᵥ read s b)
  let d : Fin (n+2) → ℕ := Fin.cons (k+1) (Fin.cons k b)
  have hd : ∀ i, d i < k+2 := by
    intro i
    cases i using Fin.cases with
    | zero => simp [d]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [d]
      | succ i => simp [d,b]; have := ha i.succ; omega
  obtain ⟨C,hC⟩ := hg (k+2) d hd
  let D := chain (chain C (put k (some (k+2)) false)) (put (k+1) (some (k+1)) true)
  have he : (fun s : Store => (read s a).head.rec (motive := fun _ => ℕ) (f (read s a).tail)
      (fun i z => g (i ::ᵥ z ::ᵥ (read s a).tail))) = (fun s => F s (s (a 0))) := by
    funext s
    rw [read_head,read_tail]
  rw [he]
  apply bounded (F := F) (D := D) (ha 0) (hf _ b (fun i => ha _))
  intro s
  obtain ⟨u,hu,hp,hw⟩ := hC s
  let v := assign u k (some (k+2)) false
  let t := assign v (k+1) (some (k+1)) true
  have hi : t (k+1) = s (k+1)+1 := by simp [t,v,assign,val,hp (k+1) (by omega)]
  refine ⟨t,(hu.chain (ends_put ..)).chain (ends_put ..),hi,fun w hw' hk => ⟨?_,?_⟩⟩
  · intro i h
    simp [t,v,assign,Function.update_of_ne h.ne,
      Function.update_of_ne (show i ≠ k+1 by omega),hp i (by omega),hw' i h]
  · have ht : t k = u (k+2) := by simp [t,v,assign,val]
    rw [ht,hw,hi]
    dsimp only [d]
    rw [read_cons, read_cons,hk, hw'.read_eq (a := b) (fun _ => ha _)]

theorem builds {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) : Builds f := by
  induction hf with
  | zero =>
    intro k a _
    exact computes_put k none false
  | succ =>
    intro k a _
    simp only [read_head]
    exact computes_put k (some (a 0)) true
  | get i =>
    intro k a _
    simp only [read_get]
    exact computes_put k (some (a i)) false
  | comp g _ _ ih ihg => exact compose g ih ihg
  | prec _ _ ih ihg => exact recursive ih ihg

theorem unary {k i : ℕ} (hi : i < k) {f : ℕ → ℕ} (hf : Primrec f) :
    ComputesAt k (fun s => f (s i)) := by
  have h := builds (Nat.Primrec'.prim_iff₁.mpr hf) k (fun _ => i) (fun _ => hi)
  simpa using h

theorem binary {k i j : ℕ} (hi : i < k) (hj : j < k)
    {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ComputesAt k (fun s => f (s i) (s j)) := by
  have h := builds (Nat.Primrec'.prim_iff₂.mpr hf) k (Fin.cons i (fun _ => j))
    (fun i => by cases i using Fin.cases <;> simp [hi,hj])
  simpa [read_tail] using h

end Counter

end Attainable
end
