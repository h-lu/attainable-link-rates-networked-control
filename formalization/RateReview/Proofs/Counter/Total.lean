module

public import RateReview.Proofs.Counter.Primitive

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Counter
open Effective Score


open Nat.Partrec.Code

theorem seek {k j : ℕ} (hj : j < k) (f : ℕ → ℕ) (hf : Computable f) :
    ComputesAt k (fun s => f (s j)) := by
  obtain ⟨c,hc⟩ := (computes_iff f).mp hf
  let test (x i : ℕ) := if (evaln i c x).isSome then 0 else 1
  have ht : Primrec₂ test :=
    Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp
      (primrec_evaln.comp ((Primrec.snd.pair (.const c)).pair .fst))) (.const true))
      (.const _) (.const _)
  obtain ⟨A,hA⟩ := binary (i := j) (j := k) (k := k+1) (by omega) (by omega) ht
  have ha : Primrec₂ (fun x i => answer c (i,x)) :=
    pr_answer.comp ((Primrec.const c).pair (Primrec.snd.pair .fst))
  obtain ⟨D,hD⟩ := binary (i := j) (j := k) (k := k+1) (by omega) (by omega) ha
  let E := loop (some (k+1)) none (chain (put k (some k) true) A)
  let G := chain D (put k (some (k+1)) false)
  refine ⟨chain (chain (put k none false) A) (chain E G),fun s => ?_⟩
  obtain ⟨m,hm⟩ := evaln_complete.mp (hc (s j))
  have he (i : ℕ) (t : Store) (hp : Preserves k s t) (hi : t k + i = m)
      (hh : t (k+1) = test (s j) (t k)) :
      Completes (chain E G) t (fun u => Preserves k s u ∧ u k = f (s j)) := by
    suffices ∃ v, Ends E E.start t v ∧ Preserves k s v ∧
        f (s j) ∈ evaln (v k) c (s j) by
      obtain ⟨v,hv,hv',hf⟩ := this
      obtain ⟨w,hw,hp',ha⟩ := hD v
      refine ⟨_,hv.chain (hw.chain (ends_put ..)),fun i h => ?_,?_⟩
      · exact (Function.update_of_ne h.ne ..).trans ((hp' _ (by omega)).trans (hv' _ h))
      rw [assign,Function.update_self]
      change w (k+1) = _
      change w (k+1) = answer c (v k,v j) at ha
      rw [ha,hv' _ hj]
      simp [answer,Option.mem_def.mp hf]
    induction i generalizing t
    all_goals
      by_cases h : t (k+1) = 0
      · refine ⟨t,ends_loop h,hp,?_⟩
        have h₀ : (evaln (t k) c (s j)).isSome := by
          by_contra h₀
          simp [test,h₀,h] at hh
        obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h₀
        have ho : x = f (s j) := Part.mem_unique (evaln_sound (Option.mem_def.mpr hx)) (hc _)
        exact ho ▸ Option.mem_def.mpr hx
    · have hx : t k = m := hi
      simp [hx,test,Option.mem_def.mp hm] at hh
      contradiction
    · rename_i i ih
      let u := assign t k (some k) true
      obtain ⟨v,hv,hq,hr⟩ := hA u
      have hu : u k = t k+1 := Function.update_self ..
      have hvk : v k = t k+1 := (hq _ (by omega)).trans hu
      have hu' : Preserves k s u :=
        fun i h => (Function.update_of_ne h.ne ..).trans (hp i h)
      obtain ⟨w,hw,hw'⟩ := ih v (hu'.trans (hq.mono (by omega))) (by omega)
        (by rw [hq _ (by omega : k < k+1)] ; exact hr.trans (by dsimp only; rw [hu' _ hj]))
      exact ⟨_,((ends_put ..).chain hv).loop h hw,hw'⟩
  let t := assign s k none false
  obtain ⟨u,hu,hp,hx⟩ := hA t
  have ht : Preserves k s t := fun _ h => Function.update_of_ne h.ne ..
  have ht' : t k = 0 := Function.update_self ..
  obtain ⟨v,hv,hv'⟩ := he m u (ht.trans (hp.mono (by omega))) (by
    rw [hp _ (by omega : k < k+1),ht',zero_add]) (by
    rw [hp _ (by omega : k < k+1)]
    exact hx.trans (by dsimp only; rw [ht _ hj]))
  exact ⟨_,((ends_put ..).chain hu).chain hv,hv'⟩

end Counter

end Attainable
end
