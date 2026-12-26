module

public import RateReview.Proofs.Signal.Stable

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Signal
open Design Effective Geometry

open Label
variable {g : Net} {U K : Type} [Fintype K]
namespace System

variable {S : System g U K} {b : Body S.layout}


variable {n t : ℕ} {x : ℕ → S.State} {u : Moves g U} {r : Inputs g K} {δ s : ℝ}

structure Trial (S : System g U K) (b : Body S.layout) (n : ℕ) (x : ℕ → S.State)
    (u : Moves g U) (r : Inputs g K) (δ : ℝ) (t : ℕ) : Prop where
  start : b (x 0)
  reads : ∀ i ≤ t, ∀ v k, ReadsBit (x i (S.input v k)) (r i v k)
  next : ∀ i ≤ t, Cube (1+δ) (S.updateAt n (x i) (u i)) (x (i+1))

namespace Trial

variable (h : S.Trial b n x u r δ t)
include h

theorem fresh {i} (hi : i ≤ t) (j : S.Raw) :
    |x i (Label.fresh j)| ≤ if i = 0 then (S.R : ℝ) else 1+δ := by
  cases i
  · exact b.small _ h.start j
  · next i =>
    have hh := h.next i (by omega) (Label.fresh j)
    rw [show S.updateAt n (x i) (u i) (Label.fresh j) = 0 by rfl,sub_zero] at hh
    exact hh

theorem stable (hd : δ ≤ 1) (h₀ : ∀ v, S.D.restart v (u 0 v) = true)
    {i} (hi : i ≤ t) (v : Site g) : S.Stable (x i) v (u i v) (r i v) (S.D.trace r u i) := by
  have hh (i) (hi : i ≤ t) (j : S.Raw) : |x i (Label.fresh j)| ≤ S.R := by
    apply le_trans (h.fresh hi j)
    split
    · exact le_rfl
    linarith [S.R_ge]
  induction i with
  | zero => exact stable_reset (h₀ v) (hh _ hi) (h.reads _ hi v)
  | succ i ih =>
    exact (ih (by omega)).advance (fun _ => rfl) (hh _ hi) (h.reads _ hi v)
      (fun l j => (h.next i (by omega) (S.cell v l j)).trans (by linarith))

theorem secure (hm : S.D.LegalMoves r u)
    (hb : S.B.Upper n (fun i => u i S.control) S.R δ s)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 0 ≤ δ) (hd' : δ ≤ b.margin*s) :
    Deep (S.plan b) n (x (t+1)) := by
  intro z hz
  have hu : δ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right b.le hs]
  have hn := (h.next t le_rfl).add hz
  have ha (i : S.Index) (k : ℝ) (hk : |S.updateAt n (x t) (u t) i| ≤ k) :
      |z i| ≤ k + 2 + δ := by
    have ht := abs_sub_le (z i) (S.updateAt n (x t) (u t) i) 0
    simp only [sub_zero] at ht
    linarith [hn i]
  have ht := h.stable hu hm.1 le_rfl
  refine b.allow z δ s hd hs hs' hd' ⟨fun i => ?_,?_,?_,fun j => ?_,fun j => ?_,?_⟩
  · exact (ha (Label.fresh i) 0 (by change |(0:ℝ)| ≤ 0; simp)).trans (by linarith)
  · rintro ⟨v,l,j⟩
    exact ha _ S.H ((ht v).mem_bound l j)
  · intro j v
    exact ha _ S.H ((ht v).event_bound j)
  · exact (ha (aux j) 0 (by change |(0:ℝ)| ≤ 0; simp)).trans (by linarith)
  · obtain ⟨v,hv⟩ := hm.2 t j
    have he (w : Site g) : z (S.flag j w) ≤
        13 + (if w = v then -(S.H:ℝ)/2 else 0) := by
      have he' : |z (S.flag j w) - S.event (x t) w (u t w) j| ≤ 1+δ+1 := hn _
      split
      · next hh =>
        subst w
        linarith [(abs_le.mp he').2,(ht v).event_low hv]
      linarith [(abs_le.mp he').2,((ht w).event_bounds j).2]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun w _ => he w
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq'] at hh
    simp only [Finset.mem_univ,ite_true] at hh
    change (∑ w : Site g, z (S.flag j w)) ≤ -1
    have hH : 100*((Fintype.card (Site g):ℝ)+1) ≤ S.H := H_large S.layout
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Site g))]
  · let e := fun i j => x i (S.hidden j)
    let y := fun i j => x i (S.payload j)
    have htr : S.B.trajectory n (fun i => u i S.control) e y (1+δ) t := by
      intro i hi j
      cases j with
      | none => exact h.next i hi.le score
      | some j => exact h.next i hi.le (store j)
    obtain ⟨a,hl,ha',hf,hz'⟩ := hb t e y (fun _ hi j => h.fresh hi (Sum.inr j)) htr
    exact ⟨a,hl,ha',fun i => (ha (store i) (1+5*a) (hf i)).trans (by linarith),
      (ha score (6-a-s-δ) hz').trans (by linarith)⟩

end Trial

variable [Fintype U] [Nonempty U] {P : ℕ} {p : Plant} (h : Compiled (S.plan b) P n p)

def packed (r : Inputs g K) (t : ℕ) (v : Vertex p) := aCode (r t (h.site v))

def decode (y : ℕ → Vertex p → ℕ) : Inputs g K :=
  fun t v => action (Letter K) (y t (h.site.symm v))

def moves (s : Protocol p) (r : Inputs g K) : Moves g U := h.drive s (packed h r)

def Achieves (s : Protocol p) :=
  ∀ r, S.D.LegalMoves r (moves h s r)

def budgetSafe (a : Protocol p) (δ s : ℝ) :=
  ∀ r, S.B.Upper n (fun i => moves h a r i S.control) S.R δ s

theorem secure (a : Protocol p) (hl : Legal p a) (hm : Achieves h a)
    (hb : budgetSafe h a δ s) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ b.margin*s) : SafeAt p a (1+δ) := by
  rw [h.safe_iff hl]
  intro t x y hx
  let r := decode h y
  have he (i : ℕ) (hi : i ≤ t) : moves h a r i = h.drive a y i := by
    unfold moves Compiled.drive
    apply congrArg h.label
    funext v
    unfold commands
    congr 1
    apply List.map_congr_left
    intro j hj
    funext e
    split
    · unfold letters
      congr 1
      apply List.map_congr_left
      intro k hk
      have h' : packed h r k = y k := by
        funext v
        simp only [packed,r,decode,Equiv.symm_apply_apply]
        exact code_action ((hx.2 k (by
          have := List.mem_range.mp hj
          have := List.mem_range.mp hk
          omega)).1 v).1
      rw [h']
    · rfl
  have H : S.Trial b n x (moves h a r) r δ t := by
    refine ⟨hx.1,fun i hi v k => ?_,fun i hi => ?_⟩
    · have h' := ((hx.2 i (Nat.lt_succ_of_le hi)).1 (h.site.symm v)).2
      rw [Equiv.apply_symm_apply] at h'
      exact h' k
    rw [he _ hi]
    exact (hx.2 i (Nat.lt_succ_of_le hi)).2
  exact H.secure (hm r) (hb r) hs hs' hd hd'

end System

end Signal

end Attainable
end
