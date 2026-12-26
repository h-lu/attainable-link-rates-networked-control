module

public import RateReview.Proofs.Frame.Timing

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Frame
open Effective Grid Wire Library Branch

variable {S A : Type} {E : Screen S} {D : Law S A E}
  {C : Clock} {z : ℕ → Tick C A} {u : ℕ → Option A}
  {t j k i m n N : ℕ} {a b : A} {x y : Option A} {f : ℕ → A}


theorem regular_count [Fintype A] (hr : Regular z) : Computable (count z) := by
  have hh := hr.read (fun v => if v.close then 1 else (0:ℕ))
  exact c_rec (PR.nadd.to_comp.comp (Computable.snd.pair (hh.comp .fst))) (fun _ => rfl)

theorem regular [Fintype A] (hl : Live z) (he : Emits z u) (hr : Regular z) :
    Regular u := by
  have hc : ComputablePred fun p : ℕ × ℕ => (z p.2).close ∧ count z p.2 = p.1 := by
    have ht := (hr.comp (Computable.snd (α := ℕ))).test Tick.close
    have hh := regular_count hr
    fun_prop
  obtain ⟨g,hg,hs⟩ := c_search (P := fun n t => (z t).close ∧ count z t=n) hc (at_count hl)
  have hu : u = fun i => (z (g i)).prev := by
    funext i
    exact (congrArg u (hs i).2.symm).trans (he _ (hs i).1)
  rw [hu]; exact (hr.comp hg).map Tick.prev

theorem periodic (hl : Live z) (he : Emits z u) (hp : PeriodicTail z) :
    PeriodicTail u := by
  obtain ⟨k,m,hm,hp⟩ := hp
  obtain ⟨l,hc,he'⟩ := at_count hl k
  have hk : k ≤ l := he' ▸ count_le z l
  let b := count z (l+m)-count z l
  have hb : count z l < count z (l+m) := count_strict hc (by omega)
  have hh (t) (ht : l ≤ t) : count z (t+m) = count z t+b := by
    induction t,ht using Nat.le_induction with
    | base => unfold b; omega
    | succ t ht ih =>
      rw [show t+1+m=t+m+1 by omega,count,count,ih,hp _ (by omega)]
      omega
  refine ⟨count z l,b,Nat.sub_pos_of_lt hb,fun i hi => ?_⟩
  obtain ⟨t,ht,he''⟩ := at_count hl i
  have htl : l ≤ t := le_of_not_gt fun h => by have := count_strict ht h; omega
  have hc' : (z (t+m)).close := by rw [hp _ (by omega)]; exact ht
  rw [← he'',← hh _ htl,he _ hc',he t ht,hp _ (by omega)]

end Frame

end Attainable
end
