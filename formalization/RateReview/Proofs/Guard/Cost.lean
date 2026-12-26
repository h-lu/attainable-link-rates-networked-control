module

public import RateReview.Proofs.Guard.Network

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Guard
open Design Effective Signal Storage Wire

variable {X H I : Type} [Fintype X] [Fintype H] [Fintype I] [Nonempty H]
  {P n : ℕ} {c : LogCode} {p : Plant} {B : ℝ}
  {τ : Attainable.Row} {Y : Kind}

def price (p : Plant) (R : Rates B) : Budget p :=
  fun e => (R.q (decide (e.val=1)) : ℝ)

theorem price_ok (p : Plant) (R : Rates B) : 0 ≤ price p R :=
  fun _ => Rat.cast_nonneg.mpr (R.pos _)

theorem price_eq (w : Channel g Unit (Act X) P p) (R : Rates B) (b) :
    price p R (w.link.symm (guard b)) = (R.q b : ℝ) := by
  change (R.q (index (guard b)) : ℝ) = _
  rw [index_guard]

theorem log_two : Real.logb 2 2 = 1 := by
  rw [Real.logb,div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

variable {u : ℕ → Option X} (w : Channel g Unit (Act X) P p)

omit [Fintype X] in
theorem time (h : ∃ k, ∀ i ≥ k, u i = u k) : PeriodicTail (schedule u) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,2,by decide,fun i hi => ?_⟩
  simp only [schedule,phase,h i hi,h (i+2) (by omega),Nat.add_mod_right]

omit [Fintype X] in
theorem signal (hu : Single u) (t b) : on (schedule u t) b ↔ t = 0 ∨ phase t = b := by
  cases t with
  | zero => simp [on,schedule,hu.1]
  | succ i => simp [on,schedule,hu.2]

theorem costs (hu : Single u) (e : Edge p) :
    cost (protocol w u) e = demand (index (w.link e)) := by
  funext t
  simp only [cost,protocol,Direct.protocol,direct,signal hu,demand]
  split <;> norm_num [log_two]

theorem bucket (hu : Single u) (R : Rates B) :
    Bucket (protocol w u) (price p R) B := by
  intro e a t ht
  rw [costs w hu]
  exact demand_cost R (index (w.link e)) a t ht

theorem required {s : Protocol p} (hl : Legal p s)
    (h : ∀ r t, (test X).watch.OK r (w.moves s r) t)
    (t b) (hu : on (w.fixed s key t).1 b) :
    1 ≤ cost s (w.link.symm (guard b)) t := by
  have hh : 2 ≤ s.clock (w.link.symm (guard b)) t := by
    apply w.binary hl (unambiguous b) () Prod.snd
    intro r
    have he : on (w.moves s r t key).1 b := by rw [w.fixed_eq private_key]; exact hu
    rw [key_src,port_dst]
    exact (((test X).ok _ _ _).mp (h r t)).2 _ he
  rw [cost,← log_two]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hh)

section Logic
variable {C : Program (Option X) H I} (W : Implements (test X).watch (impose C) key P n p)
  (R : Rates (logValue c))
omit [Fintype H] [Nonempty H]
include W

theorem extract (h : price p R ∈ burstRegion p τ Y (.fixed c)) :
    ∃ u d, Single u ∧ Gap τ d ∧ C.Pass n u d := by
  obtain ⟨s,B,⟨_,he⟩,⟨⟨ρ,hr,hl,hs⟩,_⟩,hb⟩ := h
  change B = logValue c at he
  subst B
  let w := W.toChannel
  let r : Inputs g Unit := fun _ _ _ => false
  let a (i : ℕ) := (w.fixed s key i).1
  have hu (i) : (W.toChannel.moves s r i key).1 = a i :=
    congrArg Prod.fst (w.fixed_eq private_key s r i)
  have hw (r i) := (W.checked hl (hs (i+1)) hr.one_le r).1
  have h₀ : (a 0).1 = none := by
    have hm := (((test X).ok ..).mp (hw r 0)).1
    rw [Check.old] at hm
    exact (congrArg Prod.fst (hu 0)).symm.trans
      (hm.resolve_left (by change ¬false = true; decide))
  have h' : ∀ i, (a (i+1)).1 ≠ none := by
    apply single R (c := fun b => cost s (w.link.symm (guard b))) (required w hl hw)
    intro b i m hm
    simpa only [price_eq] using hb (w.link.symm (guard b)) i m hm
  refine ⟨fun i => (a i).1,_,⟨h₀,h'⟩,gap_of_radius hr,fun f i => ?_⟩
  have hx := (W.checked hl (hs (i+1)) hr.one_le r).2 f
  rw [induced] at hx
  simp only [hu] at hx
  exact hx

theorem realize (hc : 0 ≤ logValue c)
    (hu : Single u) (ht : ∃ k, ∀ i ≥ k, u i = u k)
    (hc₀ : C.Clears u) {d} (hd : Gap τ d) (h : C.Pass n u d) :
    price p R ∈ burstRegion p τ Y (.fixed c) := by
  let w := W.toChannel
  let s := protocol w u
  have hl : Legal p s := Direct.legal ..
  have hb : Bucket s (price p R) (logValue c) := bucket w hu R
  have hm := hb.meets hl (price_ok p R)
  have hf : FiniteState s := Direct.finite _ _ _ (time ht)
  refine ⟨s,_,⟨hc,rfl⟩,⟨W.secure hl hd (achieves w hu) ?_ ?_,hm,
    hf.allKinds W.valid hl hm _⟩,hb⟩
  · intro r z
    change (C (w.moves (protocol w u) r 0 key).1.1 z).Clears
    rw [control]
    exact hc₀ z
  · intro r f t
    change (impose C).high n (fun i => w.moves (protocol w u) r i key) f (t+1) none ≤ _
    rw [induced]
    simp only [control,schedule]
    exact h f t

end Logic

end Guard

end Attainable
end
