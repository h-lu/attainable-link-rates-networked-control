module

public import RateReview.Proofs.Contest.Conditions
public import RateReview.Proofs.Dial.Bucket
public import RateReview.Proofs.Grid.Guide

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial


abbrev A := Install Dial.Signal Move
variable {P : ℕ}

def headList (R : Prices P) : Script.Prefix (Option (Mark Dial.Signal)) where
  list j := layout (cycle (R.loop j))
  compute := by
    have h : Primrec (fun l : List Dial.Signal => layout (cycle l)) := by
      unfold layout cycle; fun_prop
    exact h.to_comp.comp R.regular_loop

abbrev game (R : Prices P) := (headList R).game combined
abbrev Solver (R : Prices P) := (game R).mission.Solver
variable {R : Prices P}
abbrev Cmd (D : Solver R) := Key D Dial.Signal × Move

def memory : Event A → Move → Move
  | .mark (.inr a),_ => a
  | .wait,x => x
  | _,_ => .work

def step (D : Solver R) (c : Key D Dial.Signal) := memory (tick D c)
abbrev law (D : Solver R) := Guide.law (play D adjust) .work (step D)

def event (D : Solver R) (c : Cmd D) := tick D c.1

structure Run (D : Solver R) (u : ℕ → Cmd D) (j : ℕ) (f : ℕ → Move) (p : ℕ → ℕ) : Prop where
  plays : (law D).Plays u
  time : Timing (event D ∘ u) (2*j) (join ((headList R).list j) f) p
  path : combined.Path j f

variable {D : Solver R} {j n t m k : ℕ} {u : ℕ → Cmd D}
  {f : ℕ → Move} {p : ℕ → ℕ}


theorem recover (h : (law D).Plays u) :
    (∀ t, event D (u t) = .load) ∨ ∃ j f p, Run D u j f p ∧
      (Regular u → Regular f) ∧ (PeriodicTail u → combined.Stops f) := by
  rcases result (Guide.extract h).1 with hl|⟨j,g,p,ht,hv,hr,hs⟩
  · exact .inl hl
  obtain ⟨f,rfl,hf⟩ := Script.Prefix.split (Game.path_iff.mp hv)
  exact .inr ⟨j,f,p,⟨h,ht,hf⟩,fun hi => regular_part (hr (hi.map Prod.fst)),
    fun hi => Script.Prefix.stops.mp (Game.stops_iff.mp (hs (Wire.period_map hi Prod.fst)))⟩

theorem produce (D : Solver R) (hf : combined.Path j f) :
    ∃ u p, Run D u j f p ∧ (Regular f → Regular u) ∧
      (combined.Stops f → PeriodicTail (fun i => (u i,(law D).state u i))) := by
  let g := join ((headList R).list j) f
  have hg : (game R).mission.accepts (2*j) g :=
    Game.path_iff.mpr (((headList R).joins combined).mpr hf)
  let v := showtime D adjust j g
  obtain ⟨p,hp⟩ := D.runs hg
  refine ⟨Guide.label .work (step D) v,p,⟨Guide.plays _ _ (valid_show D _ hg),
    hp.time,hf⟩,fun h => Guide.regular _ _ (regular_show D _ hg (regular_join _ h)),?_⟩
  intro hs
  have hh : (game R).mission.freezes (2*j) g :=
    Game.stops_iff.mpr (Script.Prefix.stops.mpr hs)
  have hper := periodic_show D (adjust (Y := Dial.Signal)) hg hh (by
    rintro (a|a) ha
    · contradiction
    · rfl)
  obtain ⟨k,hk⟩ := D.stops hg hh
  have he (t) (ht : k ≤ t) : tick D (v t) = .mark (g k) := by
    let W := D.produce (2*j) g
    change D.event (W.commands t) = _
    rw [(hk t ht).1,← (hk (p k) (hp.time.strict.id_le _)).1]
    exact hp.time.atTime k
  refine Guide.periodic hper (k := k) (r := memory (.mark (g k)) .work) ?_
  intro t ht x
  rw [step,he _ ht]
  cases g k <;> rfl

end Trial

end Attainable
end
