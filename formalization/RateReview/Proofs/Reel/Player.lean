module

public import RateReview.Proofs.Reel.Even

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Reel
open Effective Score Grid Relay

variable {Y A S : Type} {E : Screen S}

variable [Fintype A] [Fintype Y] {M : Mission A} (D : M.Solver) (e : A → Edit Y)

abbrev Key (D : M.Solver) (Y : Type) := Command D.Command Y

def edit (e : A → Edit Y) : Event A → Edit Y
  | .mark a => e a
  | _ => .idle

abbrev play := law (pair D.law D.event) (edit e ∘ D.event)

def tick (D : M.Solver) (c : Key D Y) := D.event c.1

def output {D : M.Solver} (c : Key D Y) := c.2.map Prod.snd

def project (e : A → Edit Y) (b : ℕ → Event A) (t : ℕ) :=
  (run (edit e ∘ b) t).map Prod.snd

def showtime (j : ℕ) (f : ℕ → A) :=
  emit (edit e ∘ D.event) (D.produce (2*j) f).commands

variable {D e} {u : ℕ → Key D Y} {j} {f : ℕ → A}

theorem project_eq (h : (play D e).Plays u) (i : ℕ) :
    output (u i) = project e (tick D ∘ u) i :=
  congrArg (Option.map Prod.snd) ((valid _ _ u i).mp (h i)).2.symm

theorem result (h : (play D e).Plays u) :
    (∀ t, tick D (u t) = .load) ∨
    ∃ j f p, Timing (tick D ∘ u) (2*j) f p ∧ M.accepts (2*j) f ∧
      (Regular u → Regular f) ∧ (PeriodicTail u → M.freezes (2*j) f) := by
  have hs := (extract h).1
  let z (i) := (u i).1
  have hz : D.law.Plays z := by
    intro i
    rw [← pair_state D.law D.event z]
    exact (hs i).1
  let W := Walk.ofPlays z
  obtain ⟨hw,he⟩ := Walk.recover hz
  have hev : W.event = tick D ∘ u := congrArg (fun g => D.event ∘ g) he
  by_cases ho : ∃ t, W.ask t ≠ none
  · let n := Nat.find ho
    have hn : W.Opens n :=
      ⟨fun _ hi => not_not.mp (Nat.find_min ho hi),Nat.find_spec ho⟩
    obtain ⟨f,p,hp⟩ := Walk.read hn hw
    have ht := hp.time
    rw [show (Walk.ofPlays z).event = _ from hev] at ht
    obtain ⟨j,hj⟩ := ((pair_plays (u := z) (read := D.event) ht).mp hs).2
    refine .inr ⟨j,f,p,hj ▸ ht,hj ▸ hp.valid,fun hr => (ht.regular (hr.map _)).2,fun hr => ?_⟩
    have hper : PeriodicTail W.event := by rw [hev]; exact Wire.period_map hr (tick D)
    exact hj ▸ hp.freezes hper
  · left
    push Not at ho
    intro i
    obtain ⟨s,hs,_⟩ := Walk.input_start (W := W) (i := i) (fun t _ => ho _)
    change (tick D ∘ u) i = _
    rw [← hev,W.label hs,ho i]; rfl

theorem valid_show (D : M.Solver) (e : A → Edit Y) (hf : M.accepts (2*j) f) :
    (play D e).Plays (showtime D e j f) := by
  obtain ⟨p,hp⟩ := D.runs hf
  apply plays
  exact (pair_plays hp.time).mpr ⟨D.plays hf,_,rfl⟩

theorem regular_show (D : M.Solver) (e : A → Edit Y) (hf : M.accepts (2*j) f)
    (hr : Regular f) : Regular (showtime D e j f) := by
  obtain ⟨_,hp⟩ := D.runs hf
  exact regular_emit _ ((pair_plays hp.time).mpr ⟨D.plays hf,_,rfl⟩) (D.produces hf hr)

omit [Fintype A] in
theorem finishes {n i : ℕ} {b} (h : M.state n f i = .inr b) : M.final b = true := by
  induction i with
  | zero => contradiction
  | succ i ih =>
    rw [Mission.state] at h
    cases he : M.state n f i with
    | inl m =>
      rw [he,Mission.act] at h
      split at h
      · next hh => exact Sum.inr.inj h ▸ hh
      contradiction
    | inr a => rw [he] at h; exact ih (he.trans h)

theorem periodic_show (D : M.Solver) (e : A → Edit Y) (hf : M.accepts (2*j) f)
    (hs : M.freezes (2*j) f) (he : ∀ a, M.final a = true → e a = .idle) :
    PeriodicTail (fun t => (showtime D e j f t,
      (play D e).state (showtime D e j f) t)) := by
  obtain ⟨k,hk⟩ := D.stops hf hs
  obtain ⟨p,hp⟩ := D.runs hf
  obtain ⟨i,b,hi⟩ := hs
  let W := D.produce (2*j) f
  have ha (t) (ht : i ≤ t) : M.state (2*j) f t = .inr b := by
    induction t,ht using Nat.le_induction with
    | base => exact hi
    | succ t _ ih => rw [Mission.state,ih]; rfl
  let r := max k (2*j)
  have hx (t) (ht : r ≤ t) : W.commands t = W.commands r ∧ W.pos t = W.pos r :=
    ⟨(hk _ (le_trans (le_max_left ..) ht)).1.trans (hk _ (le_max_left ..)).1.symm,
      (hk _ (le_trans (le_max_left ..) ht)).2.trans (hk _ (le_max_left ..)).2.symm⟩
  have hr : W.event r = .mark b := by
    let l := i+r
    have hb := hf l
    rw [ha l (Nat.le_add_right ..)] at hb
    change b = f l at hb
    rw [Walk.event,← (hx (p l) ((Nat.le_add_left ..).trans (hp.time.strict.id_le _))).1,
      ← Walk.event,show W.event (p l) = _ from hp.time.atTime l,← hb]
  apply frozen (k := r)
  intro t ht
  refine ⟨(hx t ht).1,Prod.ext ?_ ?_,?_⟩
  · rw [pair_state,pair_state,W.state,W.state]
    exact (hx t ht).2
  · rw [parity D.law hp.time,parity D.law hp.time,
      min_eq_right ((le_max_right ..).trans ht),min_eq_right (le_max_right ..)]
  · change edit e (D.event (W.commands _)) = _
    rw [(hx t ht).1,← Walk.event,hr,edit]
    exact he _ (finishes hi)

end Reel

end Attainable
end
