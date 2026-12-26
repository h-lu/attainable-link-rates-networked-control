module

public import RateReview.Proofs.Branch.Tree

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Branch
open Effective Grid Wire Design Signal Storage Library Probe Guard

variable {g : Net} {S A : Type} {E : Screen S} {P n : ℕ} {p : Plant}

namespace Plan
variable {T : Tree g} (L : Plan T A P) (D : Law S A E)

def Report (r : Site g → Letter (K P)) (x : Actions g A E P) :=
  ∀ e, ((x (dst T.hg e)).mail e).val = need (L.size (x T.key).z e) (r (src T.hg e))

variable [Fintype A]

def test : Check g (K P) (U g A E P) (Option (U g A E P)) where
  init _ := none
  clear _ a := decide (a.z.1 = none)
  step _ a _ _ := some a
  depth := some 1
  accept y :=
    let x := fun v => (y v).1
    L.Report (fun v => (y v).2.2) x ∧
    ∀ a, (x T.key).z.1 = some a → ∃ z, (∀ v, (y v).2.1 = some (z v)) ∧
      condition T D a z x

variable {L D} {r : Inputs g (K P)} {u : Moves g (U g A E P)}

theorem report {t} (h : (L.test D).watch.OK r u t) : L.Report (r t) (u t) :=
  (((L.test D).ok ..).mp h).1

omit [Fintype A] in
theorem digit_copy {e} (he : T.branch e) {y} {x : Actions g A E P} (h : L.Report y x) :
    bits T x e = digit (y (src T.hg e)) := by
  rw [bits,h,L.copy _ _ he]; rfl

theorem zero (h : (L.test D).watch.OK r u 0) : (u 0 T.key).z.1 = none := by
  cases he : (u 0 T.key).z.1 with
  | none => rfl
  | some a =>
    obtain ⟨z,hz,_⟩ := (((L.test D).ok ..).mp h).2 a he
    have hf : ((L.test D).record r u 0 T.key).2.1 = some (z T.key) := hz _
    rw [Check.old] at hf
    contradiction

theorem prior {t : ℕ} {v} (h : (u (t+1) v).z.1 ≠ none) :
    ((L.test D).record r u (t+1) v).2.1 = some (u t v) := by
  obtain ⟨q,hq⟩ := (L.test D).latest r u v t (decide_eq_false h) (by
    change some 1 ≠ some (0 : ℕ); decide)
  exact hq

theorem info {t : ℕ} {a} (h : (L.test D).watch.OK r u (t+1))
    (ha : (u (t+1) T.key).z.1 = some a) :
    condition T D a (u t) (u (t+1)) := by
  obtain ⟨z,hz,hc⟩ := (((L.test D).ok ..).mp h).2 a ha
  have he : z = u t := by
    funext v
    have hv : ((L.test D).record r u (t+1) v).2.1 = some (z v) := hz v
    by_cases hn : (u (t+1) v).z.1 = none
    · have hx : (L.test D).watch.restart v (u (t+1) v) = true := decide_eq_true hn
      have hh := (L.test D).watch.prior_reset hx ((L.test D).watch.trace r u (t+1))
        (L.test D).watch.top
      have hz' : none = some (z v) := hh.symm.trans hv
      contradiction
    · exact Option.some.inj (hv.symm.trans (prior hn))
  rw [he] at hc
  exact hc

theorem watch (h : ∀ v, (u 0 v).z.1 = none) (h' : ∀ t v, (u (t+1) v).z.1 ≠ none)
    (hR : ∀ t, L.Report (r t) (u t))
    (hc : ∀ t a, (u (t+1) T.key).z.1 = some a → condition T D a (u t) (u (t+1))) :
    (L.test D).watch.LegalMoves r u := by
  refine ⟨fun v => decide_eq_true (h v),fun t => ((L.test D).ok ..).mpr ⟨hR t,?_⟩⟩
  intro a ha
  change (u t T.key).z.1 = some a at ha
  cases t with
  | zero => rw [h] at ha; contradiction
  | succ t => exact ⟨u t,fun v => prior (h' _ _),hc t a ha⟩

end Plan

end Branch

end Attainable
end
