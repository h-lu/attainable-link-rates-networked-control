module

public import RateReview.Proofs.License.List

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace License
open Effective QE Grid Necessity Ledger Nat.Partrec

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {k n m : ℕ}

namespace Listing
variable (L : Listing (RatVec d))

abbrev Trace := List (ℕ × Fraction)

def step (s : ℕ × Fraction) (l : List (RatVec d)) :=
  l ++ (if L.ok s.1 then [L.item s.1] else []) ++
    if Weight s.2 then l.flatMap (fun a => l.map (mix s.2 a)) else []

def derive (t : Trace) := t.foldr L.step []

theorem pr_step : Primrec (fun z : (ℕ × Fraction) × List (RatVec d) => L.step z.1 z.2) := by
  have ho := L.po
  have hi := L.pi
  have hx : Primrec fun z : (ℕ × Fraction) × List (RatVec d) =>
      z.2.flatMap (fun a => z.2.map (mix z.1.2 a)) := by
    apply PR.flatMap (by fun_prop)
    apply PR.map (by fun_prop)
    exact (pr_mix (d := d)).comp
      (((Primrec.snd.comp .fst).comp (.comp .fst .fst)).pair
        ((Primrec.snd.comp .fst).pair .snd))
  unfold step
  exact PR.append.comp ((PR.append.comp (Primrec.snd.pair (Primrec.ite
    (ho.comp (.comp .fst .fst)) (PR.cons.comp ((hi.comp (.comp .fst .fst)).pair (.const [])))
    (.const [])))).pair (Primrec.ite (pr_weight.comp (.comp .snd .fst)) hx (.const [])))

theorem pr_derive : Primrec L.derive := by
  unfold derive
  exact PR.foldr .id (.const _) (L.pr_step.comp .snd)

theorem mem {s : ℕ × Fraction} {l : List (RatVec d)} :
    p ∈ L.step s l ↔ p ∈ l ∨ (L.ok s.1 ∧ p = L.item s.1) ∨
    Weight s.2 ∧ ∃ a ∈ l, ∃ b ∈ l, mix s.2 a b = p := by
  unfold step
  by_cases h : L.ok s.1 <;> by_cases h' : Weight s.2 <;> simp [h,h']

theorem mono {s : ℕ × Fraction} {l r : List (RatVec d)} (h : l ⊆ r) :
    L.step s l ⊆ L.step s r := by
  intro p hp
  rw [mem] at hp ⊢
  rcases hp with hp|hp|⟨hw,a,ha,b,hb,he⟩
  · exact .inl (h hp)
  · exact .inr (.inl hp)
  exact .inr (.inr ⟨hw,_,h ha,_,h hb,he⟩)

theorem combine (l r : Trace) : L.derive l ⊆ L.derive (l++r) ∧ L.derive r ⊆ L.derive (l++r) := by
  induction l with
  | nil => exact ⟨List.nil_subset _,List.Subset.refl _⟩
  | cons s l ih =>
    exact ⟨L.mono (s := s) ih.1,fun _ h => (L.mem (s := s)).mpr (.inl (ih.2 h))⟩

def values : Set (Vec d) := {x | ∃ p t, p ∈ L.derive t ∧ x = point p}

theorem generated {i} (hi : L.ok i) : point (L.item i) ∈ L.values :=
  ⟨_,[(i,natF 0)],(L.mem (s := (i,natF 0))).mpr (.inr (.inl ⟨hi,rfl⟩)),rfl⟩

theorem convex : Convex ℝ (closure L.values) := by
  apply closure_convex_of_rat
  rintro _ ⟨a,l,ha,rfl⟩ _ ⟨b,r,hb,rfl⟩ q hq
  obtain ⟨w,rfl⟩ := rat_fraction q
  have hw : Weight w := by
    exact_mod_cast (show 0 ≤ (rat w:ℝ) ∧ (rat w:ℝ) ≤ 1 from ⟨hq.1.le,hq.2.le⟩)
  obtain ⟨hl,hr⟩ := L.combine l r
  exact ⟨_,(0,w)::(l++r),(L.mem (s := (0,w)) (l := L.derive (l++r))).mpr (.inr
    (.inr ⟨hw,_,hl ha,_,hr hb,rfl⟩)),(point_mix w a b).symm⟩

theorem derived (hc : Convex ℝ K) (hh : ∀ i, L.ok i → point (L.item i) ∈ K)
    (t : Trace) : ∀ p ∈ L.derive t, point p ∈ K := by
  induction t with
  | nil => simp [derive]
  | cons s t ih =>
    intro p hp
    change p ∈ L.step s (L.derive t) at hp
    rcases L.mem.mp hp with h|⟨h,rfl⟩|⟨hw,a,ha,b,hb,rfl⟩
    · exact ih _ h
    · exact hh _ h
    have hw' : 0 ≤ (rat s.2:ℝ) ∧ (rat s.2:ℝ) ≤ 1 := by exact_mod_cast hw
    rw [point_mix]
    exact hc (ih _ ha) (ih _ hb) hw'.1 (sub_nonneg.mpr hw'.2) (by ring)

end Listing

end License

end Attainable
end
