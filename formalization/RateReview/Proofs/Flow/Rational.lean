module

public import RateReview.Proofs.WindowTests

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Flow
open Effective QE


open scoped Topology

/-- A single rational linear map preserves the signs of a finite family.
It is normalized on the rational constants. -/
theorem rational_retract {ι : Type} [Finite ι] (v : ι → ℝ) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, L 1 = 1 ∧ ∀ i, 0 < v i → 0 < L (v i) := by
  let b := Module.Free.chooseBasis ℚ ℝ
  choose q hq using fun n x => exists_rat_btwn (lt_add_of_pos_right (x:ℝ) (tolerance_pos n))
  let P (n : ℕ) : ℝ →ₗ[ℚ] ℚ := b.constr ℚ (fun i => q n (b i))
  have ht (x : ℝ) : Tendsto (fun n => (P n x : ℝ)) atTop (𝓝 x) := by
    have hq' (y : ℝ) : Tendsto (fun n => (q n y : ℝ)) atTop (𝓝 y) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := y)).add tolerance_zero)
        (fun n => (hq n y).1.le) (fun n => (hq n y).2.le)
    have he := b.linearCombination_repr x
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
    conv_rhs => rw [← he]
    simp only [P,Module.Basis.constr_apply,Finsupp.sum,Rat.smul_def,Rat.cast_id,
      Rat.cast_sum,Rat.cast_mul]
    exact tendsto_finsetSum _ fun i _ => (hq' (b i)).const_mul _
  have pos (x : ℝ) (h : 0 < x) : ∀ᶠ n in atTop, 0 < P n x :=
    ((ht x).eventually (lt_mem_nhds h)).mono fun _ hn => Rat.cast_pos.mp hn
  have hp : ∀ᶠ n in atTop, ∀ i, 0 < v i → 0 < P n (v i) := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : 0 < v i
    · exact (pos _ h).mono fun _ hn _ => hn
    exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨n,h1,hp⟩ := ((pos 1 one_pos).and hp).exists
  exact ⟨(P n 1)⁻¹ • P n,by simp [h1.ne'],fun i hi => mul_pos (inv_pos.mpr h1) (hp i hi)⟩

variable {g : TestGraph} {b : List Fraction}

def supported (g : TestGraph) (U : Arc g → Prop) : Prop :=
  (∃ u ∈ g.2.1, ∃ a, U a ∧ Via g (fun _ => True) u (endpoints g a).1) ∧
  ∀ a b, U a → U b → Via g U (endpoints g a).2 (endpoints g b).1

theorem via_arc {U : Arc g → Prop} {a : Arc g} (ha : U a) :
    Via g U (endpoints g a).1 (endpoints g a).2 :=
  Relation.ReflTransGen.single ⟨a,ha,rfl⟩

theorem via_mono {U V : Arc g → Prop} (h : ∀ a, U a → V a) {u v : ℕ} (hv : Via g U u v) :
    Via g V u v := by
  induction hv with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨a,ha,he⟩ := he
    exact .tail ih ⟨_,h a ha,he⟩

theorem connected_iff (f : Arc g → ℚ) :
    ConnectedSupport g f ↔ supported g (fun a => 0 < f a) := by
  constructor
  · rintro ⟨⟨u,hu,v,hv,hr⟩,h⟩
    obtain ⟨a,ha,he⟩ := hv
    exact ⟨⟨u,hu,a,ha,hr.trans (via_mono (fun _ _ => trivial)
        (h _ _ ⟨a,ha,he⟩ ⟨a,ha,.inl rfl⟩))⟩,fun a b ha hb =>
      h _ _ ⟨a,ha,.inr rfl⟩ ⟨b,hb,.inl rfl⟩⟩
  · rintro ⟨⟨u,hu,a,ha,hr⟩,h⟩
    refine ⟨⟨u,hu,_,⟨a,ha,.inl rfl⟩,hr⟩,?_⟩
    rintro _ _ ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    have hab := h a b ha hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact (via_arc ha).trans hab
    · exact (via_arc ha).trans (hab.trans (via_arc hb))
    · exact hab
    · exact hab.trans (via_arc hb)

def realFlow (g : TestGraph) (b : List Fraction) : Prop :=
  ∃ f : Arc g → ℝ, (∀ a, 0 ≤ f a) ∧ (∑ a, f a) = 1 ∧
    (∀ v : Fin g.1,
      (∑ a, if (endpoints g a).1 = v.val then f a else 0) =
      (∑ a, if (endpoints g a).2 = v.val then f a else 0)) ∧
    (∀ e : Fin b.length, (∑ a, f a * (arcCost g a e.val : ℝ)) ≤ rat (b.get e)) ∧
    supported g (fun a => 0 < f a)

theorem real_iff : realFlow g b ↔ Circulation g b := by
  constructor
  · rintro ⟨f,hf,hs,hv,hc,hg⟩
    let C (e : Fin b.length) := ∑ a, f a * (arcCost g a e.val : ℝ)
    let v : Arc g ⊕ Fin b.length → ℝ := Sum.elim f (fun e => rat (b.get e) - C e)
    obtain ⟨L,hL,hpos⟩ := rational_retract v
    have h0 (i) (hi : 0 ≤ v i) : 0 ≤ L (v i) := by
      rcases hi.eq_or_lt with he | he
      · simp [← he]
      exact (hpos _ he).le
    refine ⟨fun a => L (f a),fun a => h0 (.inl a) (hf a),
      by rw [← map_sum,hs,hL],fun z => ?_,fun e => ?_,?_⟩
    · simpa only [map_sum,apply_ite L,map_zero] using congrArg L (hv z)
    · have h := h0 (.inr e) (sub_nonneg.mpr (hc e))
      change 0 ≤ L ((rat (b.get e) : ℝ) - C e) at h
      have hq (q : ℚ) : L (q : ℝ) = q := by
        have hh := L.map_smul q 1
        simpa [Rat.smul_def,hL] using hh
      have hm (x : ℝ) (n : ℕ) : L (x*n) = L x * n := by
        simpa [Rat.smul_def,mul_comm] using L.map_smul (n:ℚ) x
      simpa only [map_sub,hq,C,map_sum,hm,sub_nonneg] using h
    · rw [connected_iff]
      have he (a : Arc g) : 0 < L (f a) ↔ 0 < f a :=
        ⟨fun ha => (hf a).lt_of_ne fun h => by simp [← h] at ha,hpos (.inl a)⟩
      simp_rw [he]
      exact hg
  · rintro ⟨f,hf,hs,hv,hc,hg⟩
    refine ⟨fun a => (f a : ℝ),fun a => Rat.cast_nonneg.mpr (hf _),?_,fun v => ?_,fun e => ?_,?_⟩
    · dsimp only; exact_mod_cast hs
    · simpa [apply_ite (Rat.cast : ℚ → ℝ)] using congrArg (Rat.cast : ℚ → ℝ) (hv v)
    · dsimp only; exact_mod_cast hc e
    · simpa using (connected_iff f).mp hg

end Flow

end Attainable
end
