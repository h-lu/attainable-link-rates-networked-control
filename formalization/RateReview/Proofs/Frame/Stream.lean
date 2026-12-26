module

public import RateReview.Proofs.Frame.Rows

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Frame
open Effective Grid Wire Library Branch

variable {S A : Type} {E : Screen S} {D : Law S A E}
  {C : Clock} {z : ℕ → Tick C A} {u : ℕ → Option A}
  {t j k i m n N : ℕ} {a b : A} {x y : Option A} {f : ℕ → A}


def base (C : Clock) (n : ℕ) := C.boot+n*C.span
def rank (C : Clock) (t : ℕ) := (t-C.boot)/C.span
def pos (C : Clock) (t : ℕ) : Fin C.span :=
  ⟨(t-C.boot)%C.span,Nat.mod_lt _ C.pos⟩

theorem base_succ (C : Clock) (i) : base C (i+1) = base C i+C.span := by
  rw [base,Nat.succ_mul,← Nat.add_assoc]; rfl

theorem split (ht : C.boot ≤ t) : t=base C (rank C t)+(pos C t).val := by
  rw [base,rank,Nat.mul_comm _ C.span,Nat.add_assoc]
  exact (Nat.add_sub_of_le ht).symm.trans
    (congrArg (C.boot + ·) (Nat.div_add_mod _ _).symm)

theorem rank_pos (C : Clock) (i) (l : Fin C.span) :
    rank C (base C i+l.val) = i ∧ pos C (base C i+l.val) = l := by
  have hh : base C i+l.val-C.boot = l.val+C.span*i := by
    rw [base,Nat.mul_comm C.span]; omega
  refine ⟨?_,Fin.ext ?_⟩
  · rw [rank,hh,Nat.add_mul_div_left _ _ C.pos,Nat.div_eq_of_lt l.isLt,zero_add]
  change (_-C.boot)%C.span = l.val
  rw [hh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l.isLt]

def stream (C : Clock) (f : ℕ → A) (t : ℕ) : Tick C A :=
  if hi : t < C.boot then .wait ⟨t,hi⟩ else
    .row (pos C t) (f (rank C t)) (launch f (rank C t))

theorem early (f : ℕ → A) (ht : t < C.boot) :
    stream C f t = .wait ⟨t,ht⟩ := by rw [stream,dite_eq_left ht]

theorem block (C : Clock) (f : ℕ → A) (i) :
    Block (stream C f) (base C i) (f i) (launch f i) := by
  intro l
  rw [stream,dite_eq_right (by unfold base; omega),(rank_pos ..).1,(rank_pos ..).2]

theorem stream_series (C : Clock) (f : ℕ → A) (n) :
    Series (stream C f) C.boot n f := fun i _ => block C f i

theorem valid (C : Clock) (f : ℕ → A) : Valid (stream C f) := by
  refine ⟨early f C.initial,fun t => ?_⟩
  by_cases h : t < C.boot
  · rw [early f h]
    rcases (show t+1 ≤ C.boot from h).eq_or_lt with hh|hh
    · have he : t+1 = base C 0 + (⟨0,C.pos⟩ : Fin C.span).val := by
        exact hh.trans (by simp [base])
      rw [he,block C f _ _]
      exact ⟨hh,rfl,rfl⟩
    rw [early f hh]; exact .inr rfl
  rw [split (le_of_not_gt h),block C f _ _]
  generalize rank C t = i
  generalize pos C t = l
  rcases (show l.val+1 ≤ C.span from l.isLt).eq_or_lt with hh|hh
  · rw [Nat.add_assoc,hh,← base_succ]
    have hb : stream C f (base C (i+1)) = _ := block C f (i+1) ⟨0,C.pos⟩
    rw [hb]
    exact .inl ⟨hh,rfl,rfl⟩
  have hb : stream C f (base C i+(l.val+1)) = _ := block C f i ⟨_,hh⟩
  rw [Nat.add_assoc,hb]
  exact .inr ⟨rfl,rfl,rfl⟩

theorem wait_count (f : ℕ → A) (ht : t ≤ C.boot) : count (stream C f) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count,early f ht,ih (by omega),Tick.close,ite_eq_right (not_false)]

theorem at_base (C : Clock) (f : ℕ → A) (i) :
    count (stream C f) (base C i) = i := by
  induction i with
  | zero => simp only [base,zero_mul,add_zero]; exact wait_count f le_rfl
  | succ i ih => rw [base_succ,(block C f i).next_count,ih]

theorem emit (C : Clock) (f : ℕ → A) : Emits (stream C f) (launch f) := by
  intro t h
  by_cases he : t < C.boot
  · rw [early f he] at h; cases h
  rw [split (le_of_not_gt he),(block C f _).count_eq (pos C t).isLt,at_base,block C f _ _]
  rfl

end Frame

end Attainable
end
