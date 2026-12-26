module

public import RateReview.Proofs.Signal.Forced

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


variable {P n t : ℕ} {p : Plant} {r : Inputs g K} {u : Moves g U}
  {w : ℕ → S.State} {ρ : ℝ} {e : ℕ → S.B.E → ℝ} {y : ℕ → Option S.B.Y → ℝ}

def hiddenTrial (S : System g U K) (r : Inputs g K) (e : ℕ → S.B.E → ℝ) (i : ℕ) : S.Raw → ℝ
  | .inl (v,some k) => pin (r i v k)
  | .inl (_,none) => pin false
  | .inr j => e i j

theorem hidden_abs (he : ∀ i j, |e i j| ≤ 1) (i : ℕ) (k : S.Raw) :
    |S.hiddenTrial r e i k| ≤ 1 := by
  rcases k with ⟨v,_|k⟩|j
  · simp [hiddenTrial]
  · simp [hiddenTrial]
  · exact he _ _

theorem gate_off {x : S.State} {v} (h : x (S.enable v) = pin false) (a : U) (j : S.D.J) :
    S.event x v a j = -S.H := by simp [event,value,h,weigh_exact]

theorem memory_off {x : S.State} {v} (h : x (S.enable v) = pin false) (a : U)
    (l : S.D.Layer) (q : S.D.Q) : S.localMem x v a l q = -S.H := by
  simp [localMem,value,h,weigh_exact]

theorem run_payload {a : S.Raw → ℝ} (i) (j : Option S.B.Y) :
    S.run n a u w (i+1) (S.payload j) =
      S.work j (u i S.control) n (S.run n a u w i) + w i (S.payload j) := by
  cases j <;> rfl

def steer (S : System g U K) (n : ℕ) (u : Moves g U) (e : ℕ → S.B.E → ℝ)
    (y : ℕ → Option S.B.Y → ℝ) (i : ℕ) (j : Option S.B.Y) :=
  y (i+1) j - S.B.transform j (u i S.control) n (e i) (y i)

def pulse (S : System g U K) (n t : ℕ) (u : Moves g U) (r : Inputs g K)
    (e : ℕ → S.B.E → ℝ) (y : ℕ → Option S.B.Y → ℝ) (ρ : ℝ) (i : ℕ) : S.State :=
  if i < t then
    frame (S.hiddenTrial r e (i+1)) 0 (fun _ => 0) 0
      (fun j => S.steer n u e y i (some j)) (S.steer n u e y i none)
  else frame (fun _ => 1) (fun _ => -1) (fun _ _ => -1) (fun _ => -1) (fun _ => -1) ρ

theorem pulse_bound (hr : 1 ≤ ρ) (he : ∀ i j, |e i j| ≤ 1)
    (hy : S.B.trajectory n (fun i => u i S.control) e y ρ t)
    (i) (j) : |S.pulse n t u r e y ρ i j| ≤ ρ := by
  unfold pulse
  split
  · next hi =>
    cases j with
    | fresh k => exact (hidden_abs he i.succ k).trans hr
    | score => exact hy _ hi none
    | store j => exact hy _ hi (some j)
    | _ => simpa [frame] using zero_le_one.trans hr
  cases j <;> simp [frame,abs_of_pos (zero_lt_one.trans_le hr),hr]

def hiddenRun (S : System g U K) (n t : ℕ) (u : Moves g U) (r : Inputs g K)
    (e : ℕ → S.B.E → ℝ) (y : ℕ → Option S.B.Y → ℝ) (ρ : ℝ) :=
  S.run n (S.hiddenTrial r e 0) u (S.pulse n t u r e y ρ)

theorem hidden_inputs {i} (hi : i ≤ t) (j) :
    S.hiddenRun n t u r e y ρ i (fresh j) = S.hiddenTrial r e i j := by
  cases i
  · rfl
  · next i =>
    rw [hiddenRun,run_fresh,pulse,ite_eq_left (Nat.lt_of_succ_le hi)]
    rfl

theorem hidden_stored (hy : y 0 = 0) {i} (hi : i ≤ t) (j) :
    S.hiddenRun n t u r e y ρ i (S.payload j) = y i j := by
  induction i generalizing j with
  | zero => rw [hy]; cases j <;> rfl
  | succ i ih =>
    have he : (fun k => S.hiddenRun n t u r e y ρ i (S.hidden k)) = e i :=
      funext fun k => hidden_inputs (Nat.le_of_succ_le hi) _
    have hw : S.pulse n t u r e y ρ i (S.payload j) = S.steer n u e y i j := by
      rw [pulse,ite_eq_left (Nat.lt_of_succ_le hi)]
      cases j <;> rfl
    rw [hiddenRun,run_payload,hw,work]
    unfold hiddenRun at he ih
    rw [he,funext (ih (Nat.le_of_succ_le hi)),steer,add_sub_cancel]

variable [Fintype U] [Nonempty U] {s : Protocol p} (h : Compiled (S.plan b) P n p)

theorem lower (hl : Legal p s) (hs : SafeThrough p s ρ (t+1)) (hr : 1 ≤ ρ)
    (r : Inputs g K) : S.B.Lower n (fun i => moves h s r i S.control) ρ t := by
  intro e y he h0 hy ht
  let u := moves h s r
  let x := S.hiddenRun n t u r e y ρ
  have ha : Deep (S.plan b) n (x (t+1)) := run_deep h hl hs
    (hidden_abs he 0) (fun _ hi v k => hidden_inputs hi (Sum.inl (v,some k)))
    (fun i _ => pulse_bound hr he hy i)
  let z := frame (S := S.layout) (fun _ => 1) (fun _ => -1)
    (fun _ _ => -1) (fun _ => -1) (fun _ => -1) 1
  have hi : b (x (t+1) + z) := ha _ (fun i => by
    rw [Pi.add_apply,add_sub_cancel_left]
    cases i <;> norm_num [z,frame])
  have hw (j) : S.work j (u t S.control) n (x t) =
      S.B.transform j (u t S.control) n (e t) (y t) := by
    have he' : (fun k => x t (S.hidden k)) = e t :=
      funext fun k => hidden_inputs le_rfl (Sum.inr k)
    have hy' : (fun k => x t (S.payload k)) = y t :=
      funext fun k => hidden_stored h0 le_rfl _
    rw [work,he',hy']
  have hx : x (t+1) + z =
      S.updateAt n (x t) (u t) +
        frame (S := S.layout) (fun _ => 1) (fun _ => -1)
          (fun _ _ => -1) (fun _ => -1) (fun _ => -1) ρ + z := by
    change _ + S.pulse n t u r e y ρ t + _ = _
    rw [pulse,ite_eq_right (lt_irrefl _)]
    rfl
  have hon (v) : x t (S.enable v) = pin false :=
    hidden_inputs le_rfl (Sum.inl (v,none))
  by_contra! hn
  apply b.excess _ _ hi
  rw [hx]
  constructor
  · intro i
    change |(0:ℝ)+1+1| = _
    norm_num
  · rintro ⟨v,l,q⟩
    change (S.H:ℝ)+2 ≤ |S.localMem (x t) v (u t v) l q + -1 + -1|
    rw [memory_off (hon v)]
    exact le_trans (by linarith) (neg_le_abs _)
  · intro j v
    change (S.H:ℝ)+2 ≤ |S.event (x t) v (u t v) j + -1 + -1|
    rw [gate_off (hon v)]
    exact le_trans (by linarith) (neg_le_abs _)
  · intro j
    change (0:ℝ)+ -1 + -1 = -2
    norm_num
  · intro i
    change 3 ≤ |S.work (some i) (u t S.control) n (x t) + -1 + -1|
    rw [hw]
    rw [show S.B.transform (some i) (u t S.control) n (e t) (y t) = -1 from ht i]
    norm_num
  · change 8 < S.work none (u t S.control) n (x t) + ρ + 1
    rw [hw]
    change 7 < S.B.transform none (u t S.control) n (e t) (y t) + ρ at hn
    linarith

end System

end Signal

end Attainable
end
