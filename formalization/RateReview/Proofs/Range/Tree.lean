module

public import RateReview.Proofs.Range.Binary

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Necessity
open Effective Automata QE


abbrev TreeInput (d : ℕ) := List (Column d) × List ℕ

variable {d : ℕ} {p : Plant} {j : Pricing d} {τ : Row} {h β : ℚ}

variable {x : Vec d} {b : ℕ → Column d} {g : Stream}

def prefixWindows (p : Plant) (i : Fin d) (e : ℕ) (z : ℕ × List (Column d) × List ℕ × List ℕ) :=
  let m := z.1
  ∀ k < m+1, k = 0 ∨ (1 ≤ z.2.2.2.getD k 0 ∧
    ∀ a < m+1, ∀ n < m+1, ¬(z.2.2.2.getD k 0 ≤ n ∧ a+n ≤ m) ∨
      under (costCode (p,z.2.2.1) (e,a,n))
        (oneLog (mulF (addF (upperDigit i z.2.1) (epsF k)) (natF n))))

@[fun_prop] theorem pr_prefixWindows (p : Plant) (i : Fin d) (e : ℕ) :
    PrimrecPred (prefixWindows p i e) := by unfold prefixWindows; fun_prop

def node (p : Plant) (j : Pricing d) (τ : Row) (z : ℕ × TreeInput d) :=
  let m := z.1
  let f := table z.2.2
  let l := initial (nameProtocol f) (limit p m)
  goodRadius τ (nameRadius f) ∧ safeAtBound (p,l,m,nameRadius f) ∧
    ∀ i, prefixWindows p i (j i) (m,z.2.1,l,initial (nameModulus f) (m+1))

theorem pr_node (p : Plant) (j : Pricing d) (τ : Row) : PrimrecPred (node p j τ) := by
  unfold node
  dsimp only [nameRadius]
  unfold nameProtocol nameModulus
  refine PrimrecPred.and (by fun_prop) (PrimrecPred.and (by fun_prop) ?_)
  apply pr_forall_fin
  intro i
  exact (pr_prefixWindows p i (j i)).comp (by fun_prop)

def tree (p : Plant) (j : Pricing d) (τ : Row) (z : TreeInput d) :=
  ∀ m < z.2.length, ¬limit p m ≤ z.2.length ∨ node p j τ (m,z)

theorem pr_tree (p : Plant) (j : Pricing d) (τ : Row) : PrimrecPred (tree p j τ) := by
  have h := pr_node p j τ
  unfold tree; fun_prop

def TrueWindows (s : Protocol p) (e : Edge p) (N : Stream) (m : ℕ) (v : ℝ) :=
  ∀ k, 1 ≤ k → k ≤ m → 1 ≤ N k ∧ ∀ a n, N k ≤ n → a+n ≤ m →
    average (cost s e) a n ≤ v + tolerance k

theorem prefixWindows_iff (hp : Valid p) (i : Fin d) (e : Edge p)
    (f N : Stream) (m : ℕ) (l : List (Column d)) :
    prefixWindows p i e.val (m,l,initial f (limit p m),initial N (m+1)) ↔
      TrueWindows (coded p f) e N m (rat (upperDigit i l)) := by
  have he (k a n : ℕ) (hn : 1 ≤ n) (ht : a+n ≤ m) :
      under (costCode (p,initial f (limit p m)) (e.val,a,n))
        (oneLog (mulF (addF (upperDigit i l) (epsF k)) (natF n))) ↔
      average (cost (coded p f) e) a n ≤ (rat (upperDigit i l) : ℝ) + tolerance k := by
    rw [under,(agree_initial p m f).costCode hp e ht,oneLog_val,rat_mulF,rat_addF,
      Rat.cast_mul,Rat.cast_add,natF_val,epsF_val,average,
      div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)]
  dsimp only [prefixWindows]
  constructor
  · intro h k hk hkm
    have hw := (h k (by omega)).resolve_left (by omega)
    rw [getD_initial (by omega : k < m+1)] at hw
    exact ⟨hw.1,fun a n hn ht => (he _ _ _ (hw.1.trans hn) ht).mp
      ((hw.2 a (by omega) n (by omega)).resolve_left (by tauto))⟩
  · intro h k hk
    by_cases h0 : k = 0
    · exact Or.inl h0
    right
    rw [getD_initial hk]
    obtain ⟨hN,hw⟩ := h k (by omega) (by omega)
    refine ⟨hN,fun a _ n _ => ?_⟩
    exact or_iff_not_imp_left.mpr fun hz => (he _ _ _ (hN.trans (not_not.mp hz).1)
      (not_not.mp hz).2).mpr (hw _ _ (not_not.mp hz).1 (not_not.mp hz).2)

theorem node_iff (hb : BinaryDesign p j) (g : Stream) (m n : ℕ)
    (hm : m < n) (hu : limit p m ≤ n) (l : List (Column d)) :
    node p j τ (m,l,initial g n) ↔
      goodRadius τ (nameRadius g) ∧
      SafeThrough p (coded p (nameProtocol g)) (rat (nameRadius g)) m ∧
      ∀ i, TrueWindows (coded p (nameProtocol g)) (selected hb.2.2 i) (nameModulus g) m
        (rat (upperDigit i l)) := by
  have hr : nameRadius (table (initial g n)) = nameRadius g := by
    rw [nameRadius,table,getD_initial (by omega : 0 < n)]
    rfl
  have hf : initial (nameProtocol (table (initial g n))) (limit p m) =
      initial (nameProtocol g) (limit p m) := by
    apply initial_congr
    intro r h
    unfold nameProtocol table
    rw [getD_initial (h.trans_le hu)]
  have hN : initial (nameModulus (table (initial g n))) (m+1) =
      initial (nameModulus g) (m+1) := by
    apply initial_congr
    intro r h
    unfold nameModulus table
    rw [getD_initial (by omega : r < n)]
  simp only [node,hr,hf,hN,safeAtBound,(agree_initial _ _ _).safe hb.1]
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i =>
    prefixWindows_iff hb.1 i (selected hb.2.2 i) _ _ _ _

theorem tree_iff (hb : BinaryDesign p j) (hd : 0 < d) (ha : BinaryName b x) :
    (∀ n, tree p j τ (initial b n,initial g n)) ↔
      goodRadius τ (nameRadius g) ∧
      SafeAt p (coded p (nameProtocol g)) (rat (nameRadius g)) ∧
      WindowBound (coded p (nameProtocol g)) (fill p j x) (nameModulus g) := by
  simp only [tree,length_initial]
  constructor
  · intro h
    have hw m n (hn : limit p m + m + 1 ≤ n) :=
      (node_iff (τ := τ) hb g m n (by omega) (by omega) (initial b n)).mp
        ((h n m (by omega)).resolve_left (by omega))
    have hN (k : ℕ) (hk : 1 ≤ k) : 1 ≤ nameModulus g k := by
      let i : Fin d := ⟨0,by omega⟩
      exact ((hw k _ le_rfl).2.2 i k hk le_rfl).1
    have hl := coded_legal hb.1 (nameProtocol g)
    refine ⟨(hw 0 _ le_rfl).1,⟨hl,fun m => (hw m _ le_rfl).2.1⟩,
      (window_iff hb hl hN).mp ?_⟩
    rintro i ⟨k,a,r⟩ ⟨hk,_,hr⟩
    rw [deduction,sub_le_iff_le_add]
    apply ge_of_tendsto ((upperDigit_lim ha i).add_const (tolerance k))
    let m := k+a+r
    filter_upwards [eventually_ge_atTop (limit p m + m + 1)] with n hn
    exact ((hw m n hn).2.2 i k hk (by unfold m; omega)).2 a r hr (by unfold m; omega)
  · rintro ⟨hr,hs,hw⟩ n m hm
    by_cases hu : limit p m ≤ n
    · refine Or.inr ((node_iff hb g m n hm hu _).mpr ⟨hr,hs.2 m,?_⟩)
      intro i k hk _
      refine ⟨(hw k hk).1,fun a r hn _ => ?_⟩
      have hv := (hw k hk).2 (selected hb.2.2 i) a r hn
      rw [fill_selected hb.2.2] at hv
      exact hv.trans (add_le_add_left (upperDigit_bounds ha i n).1 _)
    exact Or.inl hu

theorem analytic (hb : BinaryDesign p j) (τ : Row) (hroom : Room d h β) :
    EffectiveAnalytic h (box d h ∩ pricedRegion p j τ .A) := by
  refine ⟨tree p j τ,(pr_tree p j τ).computablePred,fun x => ?_⟩
  apply and_congr_right
  intro hx
  have hlt : (h : ℝ) < 1 := by exact_mod_cast hroom.2.2.1.trans hroom.2.2.2
  constructor
  · rintro ⟨s,hs,hm,_⟩
    obtain ⟨b,hb'⟩ := exists_name (x := x) fun i =>
      ⟨(hx i).1,(hx i).2.trans_lt hlt⟩
    obtain ⟨q,hq,hl⟩ := hs.rational
    obtain ⟨r,rfl⟩ := fraction_surj q
    obtain ⟨N,hN⟩ := modulus_of_meets hl.1 hm
    refine ⟨b,combine r (serial s) N,hb',?_⟩
    rw [tree_iff hb hroom.1 hb',combine_radius,combine_protocol,combine_modulus]
    exact ⟨hq,⟨coded_legal hb.1 _,fun m => (serial_safe hl.1 _ _).mpr (hl.2 m)⟩,
      (serial_modulus hl.1 _ _).mpr hN⟩
  · rintro ⟨b,g,hb',hg⟩
    obtain ⟨hr,hs,hw⟩ := (tree_iff hb hroom.1 hb').mp hg
    exact ⟨_,⟨_,hr,hs⟩,meets_of_modulus hs.1 (fill_nonneg _ _ (fun i => (hx i).1)) hw,trivial⟩

end Necessity

end Attainable
end
