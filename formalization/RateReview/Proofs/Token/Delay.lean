module

public import RateReview.Proofs.Token.Length

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Token
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}
    {T : ℕ × List ℕ → Prop} {X : Kind}

variable {A : Type} {p : A → Symbol} {u : ℕ → Option A} {v : ℕ → A}
    {w : Trace} {e d : Bool} {δ : ℝ}

open Storage Attainable.Frame

variable {C : Clock} {s : ℕ → Bool}

def history (C : Clock) (p : A → Symbol) (n : ℕ) (v : ℕ → A) (s : ℕ → Bool) :=
  (delay C (timer p)).high n (stream C v) s

def time (C : Clock) (i : ℕ) := base C (i+1)+(last C).val

theorem end_step (C : Clock) (p : A → Symbol) n v s i :
    history C p n v s (time C i+1) =
      Step.high n (history C p n v s (time C i)) (operation (p (v i)) (s (time C i))) := by
  rw [history,Program.high,delay,time,ite_eq_left (Frame.block C v (i+1)).close,
    (Frame.block C v _).final]
  rfl

theorem waits (ha : ¬ Sleeps (timer p)) (n v s i) {j}
    (hj : j < C.span) :
    data (history C p n v s (base C (i+1)+j)) =
      fun b => data (history C p n v s (base C (i+1))) b * unit j := by
  induction j with
  | zero => simp [unit]
  | succ j ih =>
    have he := ih (by omega)
    rw [← Nat.add_assoc,history,Program.high,delay,
      (Frame.block C v _ ⟨j,by omega⟩),Tick.close,ite_eq_right (by exact hj.ne),
      ite_eq_right (by simp [Tick.prev,Branch.launch,ha]),Step.high_pause,data_pair]
    funext b
    change data (history C p n v s (base C (i+1)+j)) b/4 = _
    rw [he,unit,unit,pow_succ]
    unfold history
    ring

def fade (C : Clock) := unit (last C).val

theorem earlier (ha : ¬ Sleeps (timer p)) (C : Clock) n v s i :
    data (history C p n v s (time C (i+1))) =
    fun b => data (history C p n v s (time C i+1)) b * fade C := by
  rw [time,waits ha _ _ _ _ (last C).isLt,
    show base C (i+1+1) = time C i+1 by rw [base_succ C (i+1),time]; have := end_eq C; omega]
  rfl

theorem after (C : Clock) n s (h : Token.Block (p ∘ v) k m e) :
    data (history C p n v s (time C (k+m+1))) =
    fun b => column (s (time C k)) n m b * (fade C)^(m+1) := by
  have hb : p (v k) = some (e,birth) := h.first
  have ha := awake (show p (v k) ≠ none by simp [hb])
  suffices ∀ r ≤ m, data (history C p n v s (time C (k+r+1))) =
    fun b => column (s (time C k)) n r b * (fade C)^(r+1) from this m le_rfl
  intro r hr
  induction r with
  | zero =>
    rw [Nat.add_zero,earlier ha,end_step,hb]
    simp [operation,birth,start]
  | succ r ih =>
    have hu : p (v (k+r+1)) = some (e,rest) := h.body r hr
    rw [← Nat.add_assoc k r 1,earlier ha,end_step,hu]
    simp only [operation,rest,Step.high_update,data_pair,ih (by omega)]
    funext b
    rw [Gauge.scale,update,pow_succ _ (r+1),mul_assoc]

def margin (C : Clock) (n : ℕ) := (unit n)^2 * (fade C)^(n+1)/16

theorem gap (C n) : Wire.Gap .reserve (margin C n) := by
  have hp : 0 < margin C n := div_pos (mul_pos (sq_pos_of_pos (unit_pos _))
    (pow_pos (unit_pos _) _)) (by norm_num)
  refine ⟨hp.le,?_,fun _ => hp⟩
  have h : (unit n)^2 * (fade C)^(n+1) ≤ 1 :=
    (mul_le_mul (pow_le_one₀ (unit_pos _).le (unit_le _)) (pow_le_one₀ (unit_pos _).le (unit_le _))
      (pow_nonneg (unit_pos _).le _) zero_le_one).trans (by norm_num)
  unfold margin; linarith

theorem at_read (C : Clock) (s) (h : Token.Block (p ∘ v) k n e) :
    history C p n v s (time C (k+n+1)+1) none = 7 - margin C n := by
  have hh : p (v (k+n+1)) = some (e,finish) := h.last
  rw [end_step,hh]
  simp only [operation,finish,Step.high_read,pair,Storage.zero,Rat.cast_zero,after C n s h]
  rw [Gauge.scale,correct,margin]; ring

theorem pass (C : Clock) (h : Timed n (p ∘ v)) :
    (delay C (timer p)).Pass n (stream C v) (margin C n) := by
  intro s t
  have hm : (1:ℝ) ≤ 7-margin C n := by linarith [(gap C n).2.1]
  by_cases hc : (stream C v t).close
  · have ht : C.boot ≤ t := by
      by_contra! hn
      rw [Frame.early v hn] at hc; cases hc
    have he := Frame.split ht
    rw [he] at hc ⊢
    generalize rank C t = i at *
    generalize pos C t = l at *
    rw [Frame.block C v _ _] at hc
    have hx : l = last C := Fin.ext (Nat.succ.inj (hc.trans (end_eq C).symm))
    subst l
    cases i with
    | zero =>
      rw [Program.high,delay,ite_eq_left (Frame.block C v 0).close,
        (Frame.block C v _).final,Tick.prev,Branch.launch,(suitable _).reset,Step.high_off]
      exact hm
    | succ i =>
      change history C p n v s (time C i+1) none ≤ _
      by_cases hh : ∃ e, p (v i) = some (e,finish)
      · obtain ⟨e,he⟩ := hh
        obtain ⟨k,hk,hb⟩ := h i e he
        rw [hk,at_read C s hb]
      rw [end_step]
      rcases ha : p (v i) with _|⟨b,_|(_|_)⟩
      · rw [operation,Step.high_off]; exact hm
      · rw [operation,Step.high_update]; exact hm
      · rw [operation,Step.high_start]; exact hm
      exact (hh ⟨b,ha⟩).elim
  rw [Program.high,delay,ite_eq_right hc]
  split
  · rw [Step.high_off]; exact hm
  rw [Step.high_pause]; exact hm

end Token

end Attainable
end
