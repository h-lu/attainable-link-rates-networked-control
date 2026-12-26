module

public import RateReview.Proofs.Scroll.Display

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Scroll
open Effective Grid Relay Reel Script

variable {Y : Type} [Primcodable Y] [Fintype Y]

open Book


namespace Run
variable {R : Plan Y} {b : ℕ → Event (Key Y)} (W : Run R b) {i k t : ℕ}

theorem c_first (ha : Computable W.a) (hb : Regular b) : Computable W.first := by
  have hx : Computable W.x := .pair (.const _)
    (Slow.c_initial (f := fun _ => W.a) (by fun_prop) (ha.comp .snd))
  have hl : Computable fun i => (R.book.word (W.x i)).length :=
    Primrec.list_length.to_comp.comp (R.book.write.comp hx)
  have hc : Computable W.c := by
    have hp : Primrec fun z : ℕ × ℕ × ℕ => z.1+z.2.1+1+z.2.2 := by fun_prop
    exact c_rec (hp.to_comp.comp (Computable.snd.pair ((ha.comp .fst).pair
      (hl.comp .fst)))) W.tale.next
  have hs : Computable fun k => R.pos (W.x k) :=
    (by
      unfold Plan.pos
      exact PR.nadd.to_comp.comp
        ((Primrec.list_length.to_comp.comp (R.cp.comp hx)).pair
          (Primrec.list_length.to_comp.comp (R.cs.comp hx))))
  have hu : Primrec fun z : ℕ × ℕ × ℕ => z.1+z.2.1+1+z.2.2 := by fun_prop
  exact Primrec.succ.to_comp.comp ((W.time.regular hb).1.comp
    (hu.to_comp.comp (hc.pair (ha.pair hs))))

end Run

namespace Plan
variable {R : Plan Y} {D : R.Solver} {u : ℕ → Reel.Key D Y}

theorem periodic
    (hp : PeriodicTail (fun t => (u t,(play D update).state u t))) :
    let v := Guide.label false (step D) u
    PeriodicTail (fun t => (v t,(law D).state v t)) := by
  let s := Guide.state false (step D) u
  have hh : ∃ k, ∀ t ≥ k, s t = s k := by
    by_cases h : ∃ k, s k = true
    · obtain ⟨k,hk⟩ := h
      refine ⟨k,fun t ht => ?_⟩
      induction t,ht using Nat.le_induction with
      | base => rfl
      | succ t _ ih =>
        change watch _ (s t) = _
        rw [ih,hk]; rfl
    push Not at h
    exact ⟨0,fun t _ => by simp [h]⟩
  obtain ⟨k,hk⟩ := hh
  obtain ⟨m,d,hd,h⟩ := hp
  refine ⟨max m k,d,hd,fun i hi => ?_⟩
  obtain ⟨hu,hs⟩ := Prod.mk.inj (h i (by omega))
  simp only [Guide.joint,Guide.label]
  unfold s at hk
  rw [hu,hs,hk (i+d) (by omega),hk i (by omega)]

theorem produce (D : R.Solver) {j a} (ha : R.book.proper j a) :
    ∃ u, (law D).Plays u ∧ ∃ W : Run R (event D ∘ u), W.j = j ∧ W.a = a ∧
      W.E = R.book.openAt j a ∧ (Computable a → Regular u) ∧
      (R.book.game.Stops W.f → PeriodicTail (fun t => (u t,(law D).state u t))) := by
  obtain ⟨f,c,hf,hc,hr⟩ := Book.produce ha
  have hh := Game.path_iff.mpr hf
  obtain ⟨p,hp⟩ := D.runs hh
  let u := showtime D update j f
  refine ⟨Guide.label false (step D) u,Guide.plays _ _ (valid_show D _ hh),
    ⟨j,f,p,a,c,_,hp.time,hf,hc⟩,rfl,rfl,rfl,fun h => Guide.regular _ _ (regular_show D _
      hh (hr h)),fun hs => periodic (periodic_show D _ hh (Game.stops_iff.mpr hs) ?_)⟩
  intro y h
  have he : y = stop := by simpa [Game.mission,Book.game] using h
  subst y; rfl

end Plan

end Scroll

end Attainable
end
