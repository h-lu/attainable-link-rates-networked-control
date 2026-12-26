module

public import RateReview.Proofs.Single.Force

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score

open Cell Effective

variable {I A : Type} [Fintype I] [Fintype A] {g : Net}
  {D : Machine I A (1/4)} {B : Body I} {L : Link g}
  {p : Plant} {P n : ℕ} (h : Compiled (plan D B L) P n p) {s : Protocol p}

def signals (b : ℕ → Bool) (i : ℕ) (v : Vertex p) : ℕ :=
  if h.site v = L.src then report (sign (b i)) else 0

def trial (s : Protocol p) (b : ℕ → Bool) (t : ℕ) : Space I :=
  Nat.rec (motive := fun _ => Space I) (startAt (b 0)) (fun i x =>
    let u := h.drive s (signals h b) i
    next D n x (u L.src).1 (b (i+1)) (u L.dst).2) t

theorem trial_succ (s : Protocol p) (b : ℕ → Bool) (i : ℕ) :
    trial h s b (i+1) = next D n (trial h s b i)
      (h.drive s (signals h b) i L.src).1 (b (i+1)) (h.drive s (signals h b) i L.dst).2 := rfl

theorem trial_bit (s : Protocol p) (b : ℕ → Bool) (i : ℕ) :
    trial h s b i fresh = sign (b i) := by
  cases i with
  | zero => rfl
  | succ i => rw [trial_succ,next]; split <;> rfl

theorem trial_ok (s : Protocol p) (b : ℕ → Bool) (m : ℕ) :
    h.Trial s 1 (trial h s b) (signals h b) m := by
  refine ⟨B.start _,fun i _ => ⟨fun v => ?_,?_⟩⟩
  · constructor
    · change signals h b i v < 2
      unfold signals report
      split_ifs <;> norm_num
    · change sensor L (h.site v) (signals h b i v) (trial h s b i)
      unfold sensor signals
      rw [trial_bit]
      split <;> rfl
  · rw [trial_succ]
    exact next_cube D B L _ _ _

theorem demand (hs : SafeAt p s 1) (hn : ¬Halts n) (b : ℕ → Bool) (t : ℕ) :
    (h.drive s (signals h b) t L.dst).2 = b t := by
  have hd (i) := (h.safe_iff hs.1).mp hs i _ _ (trial_ok h s b (i+1))
  have hi (i) (hc : Covers D n (trial h s b i)) :
      (h.drive s (signals h b) i L.dst).2 = b i ∧ Covers D n (trial h s b (i+1)) :=
    must_work D B L hn hc (trial_bit h s b i) (hd i)
  apply (hi t _).1
  induction t with
  | zero => exact covers_start D _
  | succ i ih => exact (hi i ih).2

def paid : Edge p := ⟨L.e.val,by rw [h.graph]; exact L.e.isLt⟩

theorem paid_ends : p.links.get (paid h) = g.links.get L.e := by
  rw [← getD_fin _ (0,0) _,← getD_fin _ (0,0) L.e]
  change p.links.getD L.e.val (0,0) = _
  rw [h.graph]

theorem paid_unique {e : Edge p} (he : p.links.get e = g.links.get L.e) :
    e = paid h := by
  let i : Fin g.links.length := ⟨e.val,by rw [← h.graph]; exact e.isLt⟩
  have h' : g.links.get i = g.links.get L.e := by
    rw [← getD_fin _ (0,0) i,← he,← getD_fin _ (0,0) e]
    change g.links.getD e.val (0,0) = _
    rw [← h.graph]
  apply Fin.ext
  change i.val = L.e.val
  exact congrArg Fin.val (L.only i h')

theorem observed_eq (b : ℕ → Bool) (e : Edge p) (t : ℕ) :
    (List.ofFn (signals h b t)).getD (p.links.get e).1 0 =
      if (p.links.get e).1 = L.src.val then report (sign (b t)) else 0 := by
  let v : Vertex p := ⟨_,tail_lt h.valid e⟩
  rw [getD_ofFn _ _ v,signals]
  simp only [Fin.ext_iff]
  rfl

theorem indistinguishable (hs : Legal p s) (t : ℕ) (hc : s.clock (paid h) t = 1)
    (b c : ℕ → Bool) (he : ∀ k < t, b k = c k) :
    h.drive s (signals h b) t L.dst = h.drive s (signals h c) t L.dst := by
  unfold Compiled.drive Compiled.label commands
  congr 2
  apply initial_congr
  intro i hi
  funext e
  split
  · next he' =>
    by_cases h₁ : (p.links.get e).1 = L.src.val ∧ i = t
    · obtain ⟨ht,rfl⟩ := h₁
      have hd : (p.links.get e).2 = L.dst.val := by
        change (p.links.get e).2 = (h.site (h.site.symm L.dst)).val at he'
        rwa [Equiv.apply_symm_apply] at he'
      have hw := paid_unique h (e := e) (Prod.ext ht hd)
      subst e
      have hbit (y : ℕ → Vertex p → ℕ) : letters p s y i (paid h) = 1 := by
        unfold letters
        have hm := hs.2.1 (paid h) (initial (fun a =>
          (List.ofFn (y a)).getD (p.links.get (paid h)).1 0) (i+1))
          (by simp [← List.length_pos_iff])
        rw [length_initial,Nat.add_sub_cancel,hc] at hm
        exact le_antisymm hm.2 hm.1
      rw [hbit,hbit]
    · unfold letters
      congr 1
      apply initial_congr
      intro j hj
      rw [observed_eq,observed_eq]
      split
      · next he' => rw [he j (by omega)]
      · rfl
  · rfl

theorem demand_size (hs : SafeAt p s 1) (hn : ¬ Halts n) (t : ℕ) :
    2 ≤ s.clock (paid h) t := by
  have hlo := (hs.1.1 (paid h) t).1
  by_contra! hc
  have hd := congrArg Prod.snd (indistinguishable h hs.1 t (by omega)
    (fun _ => false) (fun i => decide (i = t)) (by intro i hi; simp [hi.ne]))
  rw [demand h hs hn,demand h hs hn] at hd
  simp at hd

end Single

end Attainable
end
