module

public import RateReview.Proofs.Storage.Private

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Storage
open Design Effective Signal Score

variable {I H U : Type} [Fintype I] [Fintype H] [Nonempty H]

namespace Program

variable {C : Program U H I} {R n : ℕ} {u : ℕ → U} {δ s : ℝ}


omit [Fintype H] [Nonempty H] in
theorem high_congr {f g : ℕ → H} {t : ℕ} (h : ∀ i < t, f i = g i) :
    high C n u f t = high C n u g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [high,high,h t (by omega),ih (fun i hi => h _ (by omega))]

def Near (C : Program U H I) (n : ℕ) (u : ℕ → U) (δ : ℝ) (t : ℕ) (x : Vector I) :=
  t = 0 ∨ (∀ i, |x i| ≤ 10) ∧ ∃ h, ∀ i, x i ≤ high C n u h t i + 2*δ

omit [Fintype H] [Nonempty H] in
theorem basic {t : ℕ} {x : Vector I} (h0 : C.Clears u)
    (hp : C.Pass n u (s+2*δ)) (hd : 0 ≤ δ) (hs : s+2*δ ≤ 1)
    (hx : C.Near n u δ t x) (a : H) :
    Allowed (s+δ) (Step.run n x (C (u t) a)) ∧
    ∃ f, ∀ i, Step.run n x (C (u t) a) i + 1 ≤ high C n u f (t+1) i + δ := by
  have hstep (y : Vector I) (h : ∀ i, |y i| ≤ 10)
      (he : Step.run n x (C (u t) a) = Step.run n y (C (u t) a))
      (f : ℕ → H) (hf : ∀ i, y i ≤ high C n u f t i + 2*δ) :
      Allowed (s+δ) (Step.run n x (C (u t) a)) ∧
      ∃ g, ∀ i, Step.run n x (C (u t) a) i + 1 ≤ high C n u g (t+1) i + δ := by
    let g := Function.update f t a
    have hg : high C n u g (t+1) = Step.high n (high C n u f t) (C (u t) a) := by
      rw [high,high_congr (g := f) (fun i hi => Function.update_of_ne hi.ne _ _),
        show g t = a from Function.update_self ..]
    rw [he]
    refine ⟨Step.permitted hd hs h hf (by rw [← hg]; exact hp g t),g,fun i => ?_⟩
    rw [hg,Step.high]
    linarith [Step.offset (n := n) (z := C (u t) a) hd hf i]
  rcases hx with rfl|⟨hx,f,hf⟩
  · exact hstep 0 (by simp) (h0 a n _) (fun _ => a) (fun i => by simp [high,hd])
  · exact hstep x hx rfl f hf

omit [Nonempty H] in
theorem map_add {P Q : Vector I → Prop} {t : Step I} {w x : Vector I}
    (hx : Mix (J := H) P x) (h : ∀ y, P y → Q (Step.run n y t + w)) :
    Mix (J := H) Q (Step.run n x t + w) := by
  induction hx with
  | point hx => exact .point (h _ hx)
  | sum p hp x _ ih =>
    have he : Step.run n (join p x) t + w =
        join p (fun i => Step.run n (x i) t + w) := by
      rw [Step.affine _ hp]
      funext j
      simp only [Pi.add_apply,join,Prob.add,hp.const]
    rw [he]
    exact .sum _ hp _ ih

omit [Nonempty H] in
theorem convex {P : Vector I → Prop} {t : Step I} {d : ℝ} {x : Vector I}
    (hx : Mix (J := H) P x) (h : ∀ y, P y → Allowed d (Step.run n y t)) :
    Allowed d (Step.run n x t) := by
  induction hx with
  | point hx => exact h _ hx
  | sum p hp x _ ih =>
    rw [Step.affine _ hp]
    exact Allowed.mix hp ih

theorem upper (hR : (4:ℝ) ≤ R) (h0 : C.Clears u)
    (hp : C.Pass n u (s+2*δ)) (hd : 0 ≤ δ) (hs : 0 ≤ s) (hs' : s+2*δ ≤ 1) :
    (C.bank R).Upper n u R δ s := by
  intro t (e : ℕ → H → ℝ) (y : ℕ → Vector I) he hy
  have hw (k : ℕ) (hk : k ≤ t) : Prob (weight R (e k)) := by
    apply prob
    intro i
    apply (he k hk i).trans
    split <;> linarith
  have ht : Mix (J := Letter H) (Near C n u δ t) (y t) := by
    suffices ∀ k ≤ t, Mix (J := Letter H) (Near C n u δ k) (y k) from this t le_rfl
    intro k hk
    induction k with
    | zero => exact .point (.inl rfl)
    | succ k ih =>
      let w := y (k+1) - select C R (u k) n (e k) (y k)
      have hc (i) : |w i| ≤ 1+δ := hy k hk i
      have ha := hw k (by omega)
      have heq : y (k+1) = join (weight R (e k))
          (fun z => Step.run n (y k) (C (u k) (pick z)) + w) := by
        funext j
        simp only [join,Pi.add_apply,Prob.add,ha.const,w,Pi.sub_apply,select]
        ring
      rw [heq]
      apply Mix.sum _ ha
      intro z
      apply map_add (ih (by omega))
      intro x hx
      obtain ⟨hm,f,hf⟩ := basic h0 hp hd hs' hx (pick z)
      refine .inr ⟨Step.bounded hs hs' hm (fun i => ?_),f,fun i => ?_⟩
      · simp only [Pi.add_apply,add_sub_cancel_left]
        exact hc i
      · simp only [Pi.add_apply]
        linarith [hf i,(abs_le.mp (hc i)).2]
  simp only [sub_sub _ s δ]
  change Allowed (s+δ) (select C R (u t) n (e t) (y t))
  exact Allowed.mix (hw _ le_rfl) (fun z => convex ht
    (fun _ hx => (basic h0 hp hd hs' hx (pick z)).1))

end Program

end Storage

end Attainable
end
