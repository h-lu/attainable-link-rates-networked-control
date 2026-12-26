module

public import RateReview.Proofs.Single.Timer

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

def transmit (l : List A) (e : Edge p) (t a : ℕ) : ℕ :=
  if e = paid h ∧ t ≤ l.length then a+1 else 1

def control (l : List A) (t : ℕ) (m : Mail p) : Cmd A :=
  (instruction l t,decide (m (paid h) = 2))

def witness (l : List A) : Protocol p where
  clock e t := if e = paid h ∧ t ≤ l.length then 2 else 1
  send e u := transmit h l e (u.length-1) (cleanReading p e (u.getLastD 0))
  act _ u := aCode (control h l (u.length-1) (cleanMail p (u.getLastD 0)))

include h in
theorem input_size (e : Edge p) : alphabet p e = 2 :=
  (alphabet_eq h.valid e).trans (h.length_fibers _)

theorem legal (l : List A) : Legal p (witness h l) := by
  refine ⟨?_,?_,?_⟩
  · intro e t
    have hp := h.peak_ok
    simp only [witness,h.common.2 e]
    split <;> omega
  · intro e u _
    simp only [witness,transmit,cleanReading,input_size h e]
    split <;> omega
  · intro v u _
    rw [h.length_actions]
    exact aCode_lt _

theorem finite (l : List A) : FiniteState (witness h l) := by
  refine ⟨fun e => ?_,fun e => ?_,fun v => ?_⟩
  · apply constant_clock (k := l.length+1)
    intro i hi
    simp [witness,show ¬i ≤ l.length by omega]
  · change Device (cleanReading p e) _
    apply constant_device (N := 2) (k := l.length+1) (transmit h l e)
    · intro u a
      simp [witness,transmit,show min (l.length+1) u.length ≤ l.length ↔ u.length ≤ l.length by omega]
    · intro u
      simp only [witness,transmit,cleanReading,input_size h e]
      split <;> omega
  · change Device (cleanMail p) _
    apply constant_device (N := Size (Cmd A)) (k := l.length+1)
      (fun t m => aCode (control h l t m))
    · intro u m
      simp [witness,control,instruction_min]
    · exact fun _ => (aCode_lt _).le

theorem rate_zero (l : List A) (e : Edge p) : longRate (cost (witness h l) e) = 0 := by
  rw [rate_eq_of_constant (legal h l) e (l.length+1) 1 (by
    intro i hi; simp [witness,show ¬i ≤ l.length by omega])]
  simp

def mail (p : Plant) (s : Protocol p) (y : ℕ → Vertex p → ℕ) (t : ℕ) (v : Vertex p) :
    Mail p := fun e => if (p.links.get e).2 = v.val then letters p s y t e else 0

theorem drive_eq (l : List A) (y : ℕ → Vertex p → ℕ) (t : ℕ) (v : Site g) :
    h.drive (witness h l) y t v = control h l t
      (cleanMail p (mail p (witness h l) y t (h.site.symm v))) := by
  change action (Cmd A) ((witness h l).act (h.site.symm v) (initial
    (fun i => mail p (witness h l) y i (h.site.symm v)) (t+1))) = _
  rw [initial_succ]
  simp [witness]

theorem reports_sign (l : List A) (y : ℕ → Vertex p → ℕ) (t : ℕ) (ht : t ≤ l.length)
    (x : Space I) (hy : ∀ v, sensor L (h.site v) (y t v) x) :
    (h.drive (witness h l) y t L.dst).2 = decide (0 ≤ x fresh) := by
  have h₀ : y t (h.site.symm L.src) = report (x fresh) := by
    simpa [sensor] using hy (h.site.symm L.src)
  have he : letters p (witness h l) y t (paid h) = report (x fresh) + 1 := by
    rw [letters,initial_succ]
    have he : (p.links.get (paid h)).1 = (h.site.symm L.src).val := by
      rw [paid_ends]; rfl
    simp only [witness,transmit,he,Effective.getD_ofFn _ _ (h.site.symm L.src),
      List.length_append,List.length_singleton,length_initial,
      Nat.add_sub_cancel,cleanReading,input_size h]
    simp [ht,h₀,report]; split <;> norm_num
  have hd : (p.links.get (paid h)).2 = (h.site.symm L.dst).val := by
    rw [paid_ends]; rfl
  rw [drive_eq,control,cleanMail,mail,ite_eq_left hd,he,h.common.2]
  have hp := h.peak_ok
  by_cases h₁ : 0 ≤ x fresh
  · simp [report,h₁,Nat.mod_eq_of_lt (by omega : 2 < P+1)]
  · simp [report,h₁,Nat.mod_eq_of_lt (by omega : 1 < P+1)]

end Single

end Attainable
end
