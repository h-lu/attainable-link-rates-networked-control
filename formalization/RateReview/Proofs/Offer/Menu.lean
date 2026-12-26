module

public import RateReview.Proofs.Offer.Deal

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offer
open Effective Grid Relay Scroll Rhythm Gauge Speed

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}

abbrev Action (d : ℕ) := Scroll.Key (Column d)
abbrev Events (d : ℕ) := ℕ → Event (Action d)

structure Menu (d : ℕ) where
  en : Bool
  accept : Page → Prop
  item : Page → Deal d
  ca : ComputablePred accept
  ci : Computable item
  good : ∀ x, accept x → WellFormed en x.2.length (item x)

namespace Menu

variable (R : Menu d)

def plan : Plan (Column d) where
  accept := R.accept
  last x := done (R.item x)
  prelude x := setup (R.item x)
  strip x := strip (R.item x).1
  arm x := arm (R.item x)
  hold x := (R.item x).1.2.2+x.2.length
  ca := R.ca
  cl := (show Primrec (done (d := d)) by unfold done; fun_prop).to_comp.comp R.ci
  cp := pr_setup.to_comp.comp R.ci
  cs := pr_strip.to_comp.comp (Computable.fst.comp R.ci)
  cm := (show Primrec (arm (d := d)) by unfold arm; fun_prop).to_comp.comp R.ci
  ch := (show Primrec fun z : Deal d × Page => z.1.1.2.2 + z.2.2.length by
    fun_prop).to_comp.comp (R.ci.pair .id)

abbrev Solver := R.plan.Solver
abbrev Cmd (D : R.Solver) := Plan.Cmd D
abbrev law (D : R.Solver) := Plan.law D
abbrev tape (D : R.Solver) (u : ℕ → R.Cmd D) := Plan.shows D ∘ u

end Menu

abbrev Play (R : Menu d) (b : Events d) := Run R.plan b
def output (b : Events d) : Tape d := Reel.project Scroll.update b

namespace Play

variable {R : Menu d} {b : Events d} (W : Play R b)

abbrev deal (k : ℕ) := R.item (W.x k)

theorem accepted (hk : W.E k) : R.accept (W.x k) := W.chose hk

theorem proper (hk : W.E k) : WellFormed R.en (k+1) (W.deal k) := by
  have he := R.good _ (W.accepted hk)
  rwa [Run.x,note,length_initial] at he

theorem armed (hk : W.E k) (h : arm (W.deal k) = true) :
    nom (W.deal k) = true ∧ done (W.deal k) = true ∧ k = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := (W.proper hk).2.2 h
  exact ⟨h₁,h₂,by omega⟩

theorem alone (hk : W.E k) (h : done (W.deal k) = true) :
    ∀ i, W.E i ↔ i ≤ k := W.last_iff hk h

def scene : Scene (output b) where
  E := W.E
  band k := (W.deal k).1
  first := W.first
  pos := W.first_pos 0
  up := W.increasing
  prev := W.tale.previous
  space k _ := by
    have h := W.wait (show k < k+1 by omega)
    change W.first k + ((W.deal k).1.2.2+(W.x k).2.length) ≤ _ at h
    rw [Run.x,note,length_initial] at h
    simpa only [Nat.add_assoc] using h
  good _ h := (W.proper h).1
  blind _ h := W.blank h
  read _ hk _ ht hh := W.visible hk ht hh

theorem prepay (k : ℕ) : fee (W.deal k) < W.first k := by
  have hx := W.prior_lt (k := k) (i := fee (W.deal k)) (by
    change _ < (setup (W.deal k)).length
    rw [length,offset]; omega)
  exact lt_of_le_of_lt ((Nat.le_add_left ..).trans (W.time.strict.id_le _)) hx

end Play

end Offer

end Attainable
end
