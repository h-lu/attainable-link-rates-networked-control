module

public import RateReview.Proofs.BurstC

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


open scoped Topology

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) := by
  unfold tolerance
  simp only [one_div]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).inv_tendsto_atTop

variable {p : Plant} {s : Protocol p} {R : Budget p}

def AtPrecision {p : Plant} (s : Protocol p) (R : Budget p) (k m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ (e : Edge p) (a n : ℕ), m ≤ n → average (cost s e) a n ≤ R e + tolerance k

theorem precision_of_meets (hl : Legal p s) (hm : Meets s R) (k : ℕ) :
    ∃ m, AtPrecision s R k m := by
  have he : ∀ᶠ n in atTop, ∀ e : Edge p, ∀ a,
      average (cost s e) a n < R e + tolerance k :=
    eventually_all.mpr fun e =>
      eventually_average_lt (hl.cost_nonneg e) (hl.cost_le e)
        ((hm.2 e).trans_lt (lt_add_of_pos_right _ (tolerance_pos k)))
  obtain ⟨m,h⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop 1))
  exact ⟨m,(h m le_rfl).2,fun e a n hn => ((h n hn).1 e a).le⟩

theorem modulus_of_meets (hl : Legal p s) (hm : Meets s R) : ∃ N, WindowBound s R N := by
  choose N h using precision_of_meets hl hm
  exact ⟨N,fun k _ => h k⟩

theorem meets_of_modulus (hl : Legal p s) (hr : 0 ≤ R) {N : Stream} (hw : WindowBound s R N) :
    Meets s R := by
  refine ⟨hr,fun e => ?_⟩
  have ht : Tendsto (fun k => R e + tolerance k) atTop (𝓝 (R e)) := by
    simpa using tendsto_const_nhds (x := R e) |>.add tolerance_zero
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact longRate_le_of_length (hl.cost_nonneg e) (hl.cost_le e) (hw k hk).1
    (fun a => (hw k hk).2 e a _ le_rfl)

theorem serial_modulus (hl : Legal p s) (R : Budget p) (N : Stream) :
    WindowBound (coded p (serial s)) R N ↔ WindowBound s R N := by
  simp only [WindowBound,average,blockCost,cost,serial_time hl]

theorem serial_meets (hl : Legal p s) (R : Budget p) :
    Meets (coded p (serial s)) R ↔ Meets s R := by
  simp only [Meets,longRate,average,blockCost,cost,serial_time hl]

abbrev LimitTest := ℕ × ℕ × ℕ × List ℕ

def windowTest (i : ℕ) (z : LimitTest) :=
  let p := plantPart i
  let k := z.1
  let m := z.2.1
  let t := z.2.2.1
  1 ≤ m ∧ ∀ j ∈ List.range p.links.length, ∀ a < t+1, ∀ n < t+1,
    ¬(m ≤ n ∧ a+n ≤ t) ∨
    under (costCode (p,z.2.2.2) (j,a,n))
      (oneLog (mulF (natF n) (addF ((pricePart i).getD j (0,0)) (epsF k))))

def requireWindows (i : ℕ) (z : ℕ × List ℕ × List ℕ) :=
  ∀ k < z.1 + 1, k = 0 ∨ windowTest i (k,z.2.2.getD k 0,z.1,z.2.1)

@[fun_prop] theorem pr_windowTest :
    PrimrecPred (fun z : ℕ × LimitTest => windowTest z.1 z.2) := by
  unfold windowTest; fun_prop

@[fun_prop] theorem pr_requireWindows :
    PrimrecPred (fun z : ℕ × ℕ × List ℕ × List ℕ => requireWindows z.1 z.2) := by
  unfold requireWindows; fun_prop

variable {i k m t : ℕ} {l : List ℕ} {f N : Stream}

theorem windowTest_iff (hi : Input i) (h : Agree (plantPart i) t (table l) f) :
    windowTest i (k,m,t,l) ↔ 1 ≤ m ∧
      ∀ (e : Edge (plantPart i)) (a n : ℕ), m ≤ n → a+n ≤ t →
        average (cost (coded (plantPart i) f) e) a n ≤ inputRate i e + tolerance k := by
  dsimp only [windowTest]
  refine and_congr_right fun hm => ?_
  have he (e : Edge (plantPart i)) (a n : ℕ) (hn : m ≤ n) (ht : a+n ≤ t) :
      under (costCode (plantPart i,l) (e.val,a,n))
        (oneLog (mulF (natF n) (addF ((pricePart i).getD e.val (0,0)) (epsF k)))) ↔
        average (cost (coded (plantPart i) f) e) a n ≤ inputRate i e + tolerance k := by
    rw [under,h.costCode hi.1 e ht,oneLog_val,rat_mulF,rat_addF,Rat.cast_mul,Rat.cast_add,
      natF_val,epsF_val,average,div_le_iff₀ (Nat.cast_pos.mpr (hm.trans hn) : (0 : ℝ) < n),
      mul_comm (n : ℝ)]
    rfl
  apply forall_range
  intro e
  constructor
  · intro hw a n hn ht
    exact (he e a n hn ht).mp ((hw a (by omega) n (by omega)).resolve_left (by tauto))
  · intro hw a _ n _
    exact or_iff_not_imp_left.mpr fun h' =>
      (he e a n (not_not.mp h').1 (not_not.mp h').2).mpr
        (hw _ _ (not_not.mp h').1 (not_not.mp h').2)

theorem windows_iff (hi : Input i) :
    (∀ t, requireWindows i (t,initial f (limit (plantPart i) t),initial N (t+1))) ↔
    WindowBound (coded (plantPart i) f) (inputRate i) N := by
  constructor
  · intro h k hk
    have ha (t : ℕ) (ht : k ≤ t) := by
      have h' := (h t k (by dsimp; omega)).resolve_left (by omega)
      dsimp only at h'
      rw [getD_initial (by omega : k < t+1)] at h'
      exact (windowTest_iff hi (agree_initial _ t f)).mp h'
    exact ⟨(ha k le_rfl).1,fun e a n hn =>
      (ha (k+a+n) (by omega)).2 e a n hn (by omega)⟩
  · intro h t k hk
    change k < t+1 at hk
    by_cases hz : k = 0
    · exact Or.inl hz
    right
    dsimp only
    rw [getD_initial hk]
    exact (windowTest_iff hi (agree_initial _ _ _)).mpr
      ⟨(h k (by omega)).1,fun e a n hn _ => (h k (by omega)).2 e a n hn⟩

end Effective

end Attainable
end
