module

public import RateReview.Proofs.QE.Index

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


variable {ι : Type}
abbrev Tests (ι : Type) := List (ι × ℤ)

def checks (L : Tests ι) (f : ι → ℤ) : Prop := ∀ t ∈ L, f t.1 = t.2

def sig (p : RP) (x : ℝ) : ℤ := sign (p.eval x)

def atPoint (L : Tests ι) (q : ι → RP) (x : ℝ) : Prop := checks L fun i => sig (q i) x

def atRoot (L : Tests ι) (q : ι → RP) (p : RP) : Prop := ∃ x ∈ zeros p, atPoint L q x

def covers (L : Tests ι) (q : ι → RP) (p : RP) :=
  ∀ t ∈ L, zeros (q t.1) ⊆ zeros p

theorem on_component {L : Tests ι} {q : ι → RP} {p : RP} {S : Set ℝ}
    (hp : covers L q p) (hc : IsPreconnected S) (hn : ∀ x ∈ S, x ∉ zeros p)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (h : atPoint L q x) : atPoint L q y := by
  intro t ht
  refine Eq.trans ?_ (h t ht)
  by_cases hq : q t.1 = 0
  · simp [sig,hq]
  exact congrArg (fun s : SignType => (s : ℤ)) (hc.sign_eq_of_continuousOn
    (q t.1).continuous.continuousOn (fun z hz he =>
      hn z hz (hp t ht (mem_zeros.mpr ⟨hq,he⟩))) hy hx)

theorem tail_criterion {L : Tests ι} {q : ι → RP} {f : Filter ℝ} [f.NeBot]
    {a : RP → SignType} (ha : ∀ p : RP, ∀ᶠ x in f, sign (p.eval x) = a p) :
    checks L (fun i => a (q i)) ↔ ∀ᶠ x in f, atPoint L q x := by
  constructor
  · intro h
    exact (eventually_all_finite L.finite_toSet).mpr fun t ht =>
      (ha (q t.1)).mono fun x hx => by simpa [sig,hx] using h t ht
  · intro h t ht
    obtain ⟨x,hx,he⟩ := (h.and (ha (q t.1))).exists
    simpa [sig,he] using hx t ht

theorem sampling {L : Tests ι} {q : ι → RP} {p : RP} (hp : covers L q p) :
    (∃ x, atPoint L q x) ↔
    checks L (fun i => topSign (q i)) ∨ checks L (fun i => botSign (q i)) ∨
    atRoot L q p ∨ atRoot L q (derivative p) := by
  rw [tail_criterion eventually_top,tail_criterion eventually_bot]
  refine ⟨?_,?_⟩
  · rintro ⟨x,hx⟩
    by_cases hr : x ∈ zeros p
    · exact Or.inr (Or.inr (Or.inl ⟨x,hr,hx⟩))
    let A := (zeros p).filter (· < x)
    let B := (zeros p).filter (x < ·)
    by_cases ha : A.Nonempty
    case neg =>
      right; left
      refine (eventually_le_atBot x).mono fun y hy =>
        on_component hp isPreconnected_Iic ?_ le_rfl hy hx
      intro z hz hm
      exact ha ⟨z,Finset.mem_filter.mpr ⟨hm,lt_of_le_of_ne hz (by rintro rfl; contradiction)⟩⟩
    by_cases hb : B.Nonempty
    case neg =>
      left
      refine (eventually_ge_atTop x).mono fun y hy =>
        on_component hp isPreconnected_Ici ?_ le_rfl hy hx
      intro z hz hm
      exact hb ⟨z,Finset.mem_filter.mpr ⟨hm,lt_of_le_of_ne hz (by rintro rfl; contradiction)⟩⟩
    right; right; right
    obtain ⟨h₁,hax⟩ := Finset.mem_filter.mp (A.max'_mem ha)
    obtain ⟨h₂,hxb⟩ := Finset.mem_filter.mp (B.min'_mem hb)
    obtain ⟨_,ea⟩ := mem_zeros.mp h₁
    obtain ⟨_,eb⟩ := mem_zeros.mp h₂
    obtain ⟨y,hy,he⟩ := exists_deriv_eq_zero (hax.trans hxb)
      p.continuous.continuousOn (ea.trans eb.symm)
    rw [p.deriv] at he
    have hd : derivative p ≠ 0 := by
      intro hd
      have hs := eq_C_of_derivative_eq_zero hd
      rw [hs,eval_C] at ea
      rw [ea,C_0] at hs
      exact (mem_zeros.mp h₁).1 hs
    refine ⟨y,mem_zeros.mpr ⟨hd,he⟩,
      on_component hp isPreconnected_Ioo ?_ ⟨hax,hxb⟩ hy hx⟩
    intro z hz hm
    rcases lt_trichotomy z x with h | rfl | h
    · exact hz.1.not_ge (A.le_max' z (Finset.mem_filter.mpr ⟨hm,h⟩))
    · contradiction
    · exact hz.2.not_ge (B.min'_le z (Finset.mem_filter.mpr ⟨hm,h⟩))
  · rintro (h | h | ⟨x,_,h⟩ | ⟨x,_,h⟩)
    · exact h.exists
    · exact h.exists
    · exact ⟨x,h⟩
    · exact ⟨x,h⟩

end Attainable.QE
end
