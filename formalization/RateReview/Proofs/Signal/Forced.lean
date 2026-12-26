module

public import RateReview.Proofs.Signal.Safe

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
  {w : ℕ → S.State} {ρ : ℝ}

def seed (S : System g U K) (a : S.Raw → ℝ) : S.State :=
  frame a (fun ⟨v,_,q⟩ => if S.D.init v = q then 0 else -S.H)
    (fun _ _ => -S.H) 0 0 0

theorem seed_start (a : S.Raw → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    Start (S.seed a) := by
  refine ⟨ha,?_,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  rintro ⟨v,l,q⟩
  change |if S.D.init v = q then (0:ℝ) else -S.H| ≤ S.H
  split <;> simp

def run (S : System g U K) (n : ℕ) (a : S.Raw → ℝ) (u : Moves g U) (w : ℕ → S.State) :
    ℕ → S.State
  | 0 => S.seed a
  | t+1 => S.updateAt n (run S n a u w t) (u t) + w t

variable {a : S.Raw → ℝ}

theorem run_fresh (i : S.Raw) :
    S.run n a u w (t+1) (fresh i) = w t (fresh i) := zero_add _

variable [Fintype U] [Nonempty U] {s : Protocol p} (h : Compiled (S.plan b) P n p)

theorem run_deep (hl : Legal p s) (hs : SafeThrough p s ρ (t+1)) (ha : ∀ i, |a i| ≤ 1)
    (he : ∀ i ≤ t, ∀ v k, S.run n a (moves h s r) w i (S.input v k) = pin (r i v k))
    (hw : ∀ i ≤ t, ∀ j, |w i j| ≤ ρ) :
    Deep (S.plan b) n (S.run n a (moves h s r) w (t+1)) := by
  let x := S.run n a (moves h s r) w
  apply (h.deep _).mp
  apply hs (fun i => h.state (x i)) (packed h r) ((h.state_mem _).mpr (b.start _ (seed_start _ ha)))
    _ t (by omega)
  intro i hi
  have hi' := Nat.le_of_lt_succ hi
  constructor
  · intro v
    rw [h.reading]
    refine ⟨aCode_lt _,?_⟩
    change ∀ k, ReadsBit (x i (S.input (h.site v) k)) (action (Letter K) (packed h r i v) k)
    intro k
    unfold x packed
    rw [action_code,he _ hi']
    exact pin_reads _
  · rw [h.update_label (Compiled.control_ok hl _ _),h.cube]
    intro j
    change |x (i+1) j - S.updateAt n (x i) (moves h s r i) j| ≤ ρ
    change |(S.updateAt n (x i) (moves h s r i) j + w i j) - _| ≤ ρ
    rw [add_sub_cancel_left]
    exact hw _ hi' _

omit [Fintype U] [Nonempty U] in
theorem on_mem {x : S.State} {v} (l : S.D.Layer) {q : S.D.History} {a : U}
    (hh : ∀ l, x (S.cell v l (q v l)) = 0) :
    S.prior x v a l (S.D.prior q v a l) = 1 := by
  unfold prior Monitor.prior
  cases S.D.source v a l <;> simp [hh]

omit [Fintype U] [Nonempty U] in
theorem on_value {x : S.State} {v a} {c : Letter K} {q : S.D.History}
    (hx : ∀ i, x (S.input v i) = pin (c i)) (he : x (S.enable v) = pin true)
    (hh : ∀ l, x (S.cell v l (q v l)) = 0) {l : S.D.Layer}
    {P} (hP : P (S.D.prior q v a l) c) : S.value x v a l P = 1 := by
  unfold value
  simp only [he,weigh_exact,ite_true,one_mul,funext hx]
  exact S.tune.detect_one _ (on_mem l hh) hP

omit [Fintype U] [Nonempty U] in
theorem trace_exact
    (hx : ∀ i v k, S.run n a u w i (S.input v k) = pin (r i v k))
    (he : ∀ i v, S.run n a u w i (S.enable v) = pin true)
    (hw : ∀ i j, w i (mem j) = 0) (v : Site g) (l : S.D.Layer) :
    S.run n a u w t (S.cell v l (S.D.trace r u t v l)) = 0 := by
  induction t generalizing l with
  | zero => simp [run,seed,frame,cell,Monitor.trace]
  | succ t ih =>
    let q := S.D.trace r u (t+1) v l
    have hh := on_value (a := u t v) (l := l) (q := S.D.trace r u t)
      (P := fun p b => S.D.step v (u t v) p b = q) (hx t v) (he t v) ih rfl
    change S.localMem (S.run n a u w t) v (u t v) l q + w t (mem (v,l,q)) = 0
    unfold localMem
    rw [hh,hw]
    ring

def probe (S : System g U K) (r : Inputs g K) (t : ℕ) : S.Raw → ℝ
  | .inl (v,some k) => pin (r t v k)
  | _ => pin true

omit [Fintype U] [Nonempty U] in
theorem probe_abs (j : S.Raw) : |S.probe r t j| = 1 := by
  rcases j with ⟨v,_|k⟩|e <;> simp [probe]

theorem checked (hl : Legal p s) (hs : SafeThrough p s ρ (t+1)) (hr : 1 ≤ ρ)
    (r : Inputs g K) : S.D.OK r (moves h s r) t := by
  intro j
  by_contra! hn
  let dj (k : S.D.J) : ℝ := if k = j then 1 else -1
  let w := fun i => frame (S := S.layout) (S.probe r (i+1)) 0 (fun _ => 0) dj 0 0
  let u := moves h s r
  let x := S.run n (S.probe r 0) u w
  have hdj (k) : |dj k| = 1 := by unfold dj; split <;> norm_num
  have hw (i : ℕ) (k : S.Index) : |w i k| ≤ 1 := by
    cases k <;> simp [w,frame,probe_abs,hdj]
  have hx (i v k) : x i (S.input v k) = pin (r i v k) := by
    cases i with
    | zero => rfl
    | succ i =>
      exact run_fresh (S := S) (n := n) (t := i) (u := u)
        (a := S.probe r 0) (w := w) (Sum.inl (v,some k))
  have he (i v) : x i (S.enable v) = pin true := by
    cases i with
    | zero => rfl
    | succ i =>
      exact run_fresh (S := S) (n := n) (t := i) (u := u)
        (a := S.probe r 0) (w := w) (Sum.inl (v,none))
  have hh (v l) : x t (S.cell v l (S.D.trace r u t v l)) = 0 :=
    trace_exact hx he (fun _ _ => rfl) _ _
  have ha : Deep (S.plan b) n (x (t+1)) :=
    run_deep h hl hs (fun i => (probe_abs _).le) (fun i _ => hx i) (fun i _ k => (hw i k).trans hr)
  let z := frame (S := S.layout) (S.probe r (t+1)) 0 (fun _ => 0) dj 0 0
  have hi : b (x (t+1) + z) := ha _ (fun i => by
    rw [Pi.add_apply,add_sub_cancel_left]
    exact hw t i)
  apply b.reject _ j _ hi
  have ht (k : S.D.J) : (x (t+1) + z) (aux k) = dj k + dj k := by
    change 0 + dj k + _ = _
    rw [zero_add]
    rfl
  constructor
  · intro i
    dsimp only [x]
    rw [Pi.add_apply,run_fresh]
    change |S.probe r (t+1) i + S.probe r (t+1) i| = 2
    rw [← two_mul,abs_mul,probe_abs]
    norm_num
  · intro v
    have ht' := on_value (a := u t v) (l := S.D.top) (q := S.D.trace r u t)
      (P := S.D.bad j v (u t v)) (hx t v) (he t v) (hh v) (hn v)
    change 1 ≤ S.event (x t) v (u t v) j + 0 + 0
    unfold event
    rw [ht']
    linarith
  · rw [ht]; norm_num [dj]
  · intro k hk; rw [ht]; norm_num [dj,hk]

end System

end Signal

end Attainable
end
