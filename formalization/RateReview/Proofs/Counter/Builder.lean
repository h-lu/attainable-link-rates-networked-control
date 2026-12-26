module

public import RateReview.Proofs.Counter.Code

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Counter
open Effective Score


open List.Vector

variable {n m k : ℕ} {C D : Code} {s t : Store}

def ComputesAt (k : ℕ) (F : Store → ℕ) :=
  ∃ C : Code, ∀ s, Completes C s (fun t => Preserves k s t ∧ t k = F s)

def Builds (f : List.Vector ℕ n → ℕ) :=
  ∀ k : ℕ, ∀ a : Fin n → ℕ, (∀ i, a i < k) → ComputesAt k (fun s => f (read s a))

theorem computes_put (k a) (b : Bool) : ComputesAt k (fun s => val s a + b.toNat) :=
  ⟨put k a b,fun _ => ⟨_,ends_put ..,fun _ hi => Function.update_of_ne hi.ne ..,
    Function.update_self ..⟩⟩

theorem batch (g : Fin n → List.Vector ℕ m → ℕ) (hg : ∀ i, Builds (g i))
    {a : Fin m → ℕ} (ha : ∀ i, a i < k) :
    ∃ C, ∀ s, Completes C s (fun t =>
      Preserves k s t ∧ ∀ i, t (k+i.val) = g i (read s a)) := by
  induction n with
  | zero =>
    exact ⟨put k none false,fun s => ⟨_,ends_put ..,fun i hi => Function.update_of_ne hi.ne ..,
      fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨C,hc⟩ := ih (fun i => g i.castSucc) fun _ => hg _
    obtain ⟨D,hd⟩ := hg (Fin.last n) (k+n) a (fun i => by have := ha i; omega)
    refine ⟨chain C D,fun s => ?_⟩
    obtain ⟨t,ht,hp,hw⟩ := hc s
    obtain ⟨u,hu,hp',hw'⟩ := hd t
    refine ⟨u,ht.chain hu,hp.trans (hp'.mono (by omega)),fun i => ?_⟩
    cases i using Fin.lastCases with
    | last => rw [← hp.read_eq ha]; exact hw'
    | cast i => exact (hp' _ (show k+i.val < k+n by omega)).trans (hw i)

theorem compose {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hf : Builds f) (hg : ∀ i, Builds (g i)) : Builds fun a => f (ofFn fun i => g i a) := by
  intro k a ha
  obtain ⟨C,hc⟩ := batch g hg ha
  obtain ⟨D,hd⟩ := hf (k+n) (fun i => k+i.val) (fun i => by omega)
  refine ⟨chain (chain C D) (put k (some (k+n)) false),fun s => ?_⟩
  obtain ⟨u,hu,hp,hw⟩ := hc s
  obtain ⟨v,hv,hp',hw'⟩ := hd u
  refine ⟨_,(hu.chain hv).chain (ends_put ..),fun i hi => ?_,?_⟩
  · exact (Function.update_of_ne hi.ne ..).trans ((hp' i (by omega)).trans (hp i hi))
  rw [assign,Function.update_self]
  change v (k+n) = _
  exact hw'.trans (congrArg (fun t => f (ofFn t)) (funext hw))

/-- The guard is checked before every iteration. An infinite loop is
impossible when the counter reaches its limit in the body. -/
theorem bounded {k j : ℕ} {F : Store → ℕ → ℕ} (hj : j < k)
    (hc : ComputesAt k (fun s => F s 0))
    (hd : ∀ s, Completes D s (fun t =>
      t (k+1) = s (k+1)+1 ∧ ∀ u, Preserves k u s → s k = F u (s (k+1)) →
        Preserves k u t ∧ t k = F u (t (k+1)))) :
    ComputesAt k (fun s => F s (s j)) := by
  obtain ⟨C,hc⟩ := hc
  let E := loop (some (k+1)) (some j) D
  refine ⟨chain (chain C (put (k+1) none false)) E,fun s => ?_⟩
  have he (i : ℕ) (t) (ht : Preserves k s t) (hi : t (k+1) + i = s j)
      (hk : t k = F s (t (k+1))) :
      Completes E t (fun v => Preserves k s v ∧ v k = F s (s j)) := by
    induction i generalizing t with
    | zero =>
      have h : t (k+1) = t j := hi.trans (ht _ hj).symm
      exact ⟨_,ends_loop h,ht,hk.trans (congrArg _ hi)⟩
    | succ i ih =>
      obtain ⟨u,hu,hu',hh⟩ := hd t
      obtain ⟨hp,hf⟩ := hh _ ht hk
      obtain ⟨v,hv,hr⟩ := ih u hp (by omega) hf
      have h : t (k+1) ≠ t j := by rw [ht _ hj]; omega
      exact ⟨v,hu.loop h hv,hr⟩
  obtain ⟨u,hu,hp,hf⟩ := hc s
  let t := assign u (k+1) none false
  have ht (i : ℕ) (hi : i ≤ k) : t i = u i := Function.update_of_ne (by omega) ..
  have h₀ : t (k+1) = 0 := Function.update_self ..
  obtain ⟨v,hv,hr⟩ := he (s j) t (fun i hi => (ht i hi.le).trans (hp _ hi))
    (by rw [h₀,zero_add]) (by rw [ht k le_rfl,hf,h₀])
  exact ⟨v,(hu.chain (ends_put ..)).chain hv,hr⟩

end Counter

end Attainable
end
