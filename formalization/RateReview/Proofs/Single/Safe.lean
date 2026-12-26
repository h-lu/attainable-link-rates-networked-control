module

public import RateReview.Proofs.Single.Depth

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score

open Cell

variable {I A : Type} [Fintype I] [Fintype A] {g : Net}
  {D : Machine I A (1/4)} {B : Body I} {L : Link g}
  {p : Plant} {P n : ℕ} (h : Compiled (plan D B L) P n p) {s : Protocol p}

variable {l : List A} {ε d : ℝ} {x y : Space I} {t : ℕ}

def Stage (D : Machine I A (1/4)) (n : ℕ) (l : List A) (ε : ℝ) (i : ℕ) (x : Space I) :=
  (i ≤ l.length → Tight D n ε (l.take i) x) ∧ (l.length < i → Quiet x)

omit [Fintype A] in
theorem prefix_step (he : 0 < ε) (he' : ε ≤ slack) (ht : t ≤ l.length)
    (hs : ∀ i, t = i+1 → Stage D n l ε i x)
    (hy : ∀ i, |payload y i - storeRule D n (payload x) i (instruction l t)| ≤ 1+ε) :
    Tight D n ε (l.take t) y := by
  cases t with
  | zero => exact start_bound D he he' hy
  | succ j =>
    have hj : j < l.length := ht
    have hi := (hs j rfl).1 hj.le
    simp only [instruction,List.getElem?_eq_getElem hj,Option.map_some,storeRule] at hy
    rw [List.take_succ_eq_append_getElem hj]
    exact step_bound D he he' _ hi hy

theorem safe_step (he : 0 < ε) (he' : ε ≤ slack)
    (hl : ∀ z : Space I, Last z d ε → B.ok z)
    (hg : ∀ x, Tight D n ε l x ∨ Quiet x → dot D.minus (payload x) ≤ -d)
    {w : ℕ → Space I} {r : ℕ → Vertex p → ℕ}
    (ha : h.Step (witness h l) (1+ε) w r t) (hx : B.ok (w t))
    (hs : ∀ i, t = i+1 → Stage D n l ε i (w t)) :
    Deep (plan D B L) n (w (t+1)) ∧ Stage D n l ε t (w (t+1)) := by
  let u := h.drive (witness h l) r t
  have hu : (u L.src).1 = instruction l t := by unfold u; rw [drive_eq]; rfl
  have hy (i) : |payload (w (t+1)) i - storeRule D n (payload (w t)) i (instruction l t)| ≤ 1+ε := by
    rw [← hu]
    exact ha.2 (store i)
  rcases le_or_gt t l.length with ht | ht
  · have hw := prefix_step he he' ht hs hy
    have hm := hu.trans_ne (instruction_live l t ht)
    have hz := reports_sign h l r t ht (w t) (fun v => (ha.1 v).2)
    exact ⟨active_depth D B L hx he' hm hz ha.2 hw.1,fun _ => hw,fun h' => (ht.not_gt h').elim⟩
  · have hm := hu.trans (instruction_cut l t ht)
    rw [instruction_cut l t ht] at hy
    have hw := quiet_bound he' hy
    have hi : Tight D n ε l (w t) ∨ Quiet (w t) := by
      have hh := hs (t-1) (by omega)
      rcases le_or_gt (t-1) l.length with h₁|h₁
      · exact .inl (by simpa [show t-1 = l.length by omega] using hh.1 h₁)
      · exact .inr (hh.2 h₁)
    exact ⟨terminal_depth D B L hl hm (hi.elim And.left And.left) (hg _ hi) ha.2,
      fun h' => (ht.not_ge h').elim,fun _ => hw⟩

theorem safe_word (hl : dot D.minus (D.column n l) < 0) :
    Safe p .reserve (witness h l) := by
  obtain ⟨d,hd,hd',hg⟩ := uniform_gap D hl
  obtain ⟨ε,he,he',he'',hr⟩ := select_slack B hd hd'
  refine ⟨1+ε,show 1 < 1+ε by linarith,(h.safe_iff (legal h l)).mpr (fun t w y ha => ?_)⟩
  have hs (i : ℕ) (hi : i ≤ t) :
      Deep (plan D B L) n (w (i+1)) ∧ Stage D n l ε i (w (i+1)) := by
    induction i with
    | zero =>
      exact safe_step h he he' hr (hg ε he he'') (ha.2 0 (by omega)) ha.1 (by intros; omega)
    | succ i ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      exact safe_step h he he' hr (hg ε he he'') (ha.2 _ (by omega)) h₁.inside
        (by intro j hj; rwa [← Nat.succ.inj hj])
  exact (hs _ le_rfl).1

end Single

end Attainable
end
