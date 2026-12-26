module

public import RateReview.Proofs.Borel.Select

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

variable {α X Y Z : Type} [MeasurableSpace α] {i k n m : ℕ}
    {f : α → X} {g : α → Y} {u : α → ℕ → X} {v : α → ℕ → Y}

variable {p : Plant} {r : ℝ} {t : α → ℝ} {M : α → Calendar p}

theorem continuous_calendar (p : Plant) :
    Continuous fun f : Stream => (coded p f).clock :=
  continuous_pi fun e => continuous_pi fun n =>
    (continuous_of_discreteTopology (f := clip (peak p e))).comp
      (continuous_apply (timeKey e.val n))

theorem closed_safe (hp : Valid p) (r : ℝ) :
    IsClosed {f : Stream | SafeAt p (coded p f) r} := by
  rw [show {f : Stream | SafeAt p (coded p f) r} =
      ⋂ n, {f | SafeThrough p (coded p (table (initial f (limit p n)))) r n} by
    ext f
    simp only [mem_ofPred_eq,mem_iInter,SafeAt,coded_legal hp,true_and,
      (agree_initial _ _ _).safe hp]]
  exact isClosed_iInter fun n => cylinder_closed _ (fun l => SafeThrough p (coded p (table l)) r n)

def extending (p : Plant) (r : ℝ) (l : List ℕ) :=
  (budgeted p ∩ {f | SafeAt p (coded p f) r}) ∩ {f | initial f l.length = l}

theorem compact_extending (hp : Valid p) (r : ℝ) (l : List ℕ) :
    IsCompact (extending p r l) :=
  ((budgeted_compact p).inter_right (closed_safe hp r)).inter_right
    (cylinder_closed _ (· = l))

/-- Compactness of each prefix fibre gives measurable calendar tests. -/
theorem lift_calendar (hp : Valid p) (hM : Measurable M)
    (hs : ∀ x, Choosable p r (t x) (M x)) :
    ∃ f, Reads f ∧ ∀ x, AtSplit p r (t x) (coded p (f x)) ∧ (coded p (f x)).clock = M x := by
  let P := fun x l => M x ∈ (fun g => (coded p g).clock) '' extending p r l
  have hm : ∀ l, MeasurableSet {x | P x l} := fun l =>
    ((compact_extending hp r l).image (continuous_calendar p)).isClosed.measurableSet.preimage hM
  have h0 : ∀ x, P x [] := by
    intro x
    obtain ⟨s,⟨⟨hl,hf⟩,_⟩,he⟩ := hs x
    exact ⟨serial s,⟨⟨serial_mem s,coded_legal hp _,fun n =>
      (serial_safe hl r n).mpr (hf n)⟩,rfl⟩,(funext fun e => funext (serial_time hl e)).trans he⟩
  have hnext : ∀ x l, P x l → ∃ a, P x (l++[a]) := by
    rintro x l ⟨g,⟨h,he⟩,hg⟩
    refine ⟨g l.length,g,⟨h,?_⟩,hg⟩
    change initial g l.length = l at he
    simp [initial_succ,he]
  obtain ⟨a,ha,hpath⟩ := path hm h0 hnext
  refine ⟨a,ha,fun x => ?_⟩
  have hall : ∀ n, ∃ g, SafeAt p (coded p g) r ∧ (coded p g).clock = M x ∧ Agree p n (a x) g := by
    intro n
    obtain ⟨g,⟨⟨_,hg⟩,he⟩,hc⟩ := hpath x (limit p n)
    change initial g (initial (a x) _).length = initial (a x) _ at he
    rw [length_initial] at he
    refine ⟨g,hg,hc,?_⟩
    have hh := agree_initial p n g
    rw [he] at hh
    exact fun i hi => ((agree_initial p n (a x)) i hi).symm.trans (hh i hi)
  have he : (coded p (a x)).clock = M x := by
    funext e i
    obtain ⟨g,_,hc,hg⟩ := hall (i+1)
    rw [hg.clock (Nat.lt_succ_self _),hc]
  refine ⟨⟨⟨coded_legal hp _,fun n => ?_⟩,?_⟩,he⟩
  · obtain ⟨g,hg,_,h⟩ := hall n
    exact (h.safe hp r).mpr (hg.2 n)
  obtain ⟨s,⟨_,hr⟩,hc⟩ := hs x
  simpa only [Meets,longRate,average,blockCost,cost,he,hc] using hr

end Borel

end Attainable
end
