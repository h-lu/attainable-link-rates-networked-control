module

public import RateReview.Proofs.Speed.Distance
public import RateReview.Proofs.Rhythm.Series
public import RateReview.Proofs.Storage.Sweep

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Gauge
open Effective Grid Storage Score Speed

variable {I J A C : Type} [Fintype I] [Fintype J] {n m k t N : ℕ}

abbrev V (I J : Type) := Storage.Vector (I ⊕ J)
abbrev H (A C : Type) := Option A ⊕ Option C

inductive Op
  | off
  | pause
  | seal
  | boot
  | left
  | right
  | scan


def convert (D : Machine I A (1/4)) : Meter I A :=
  ⟨D.V,D.M,positive D,D.bounded,D.mono,D.rows⟩

omit [Fintype J] in
theorem halting (D : Machine I A (1/4)) (n) :
    (∀ t, (convert D).SafeFor n t) ↔ NeverHalts n := by
  rw [← positive_iff D]
  exact ⟨fun h l => h l.length l le_rfl,fun h _ l _ => h l⟩

def left (w : Storage.Row I) : Storage.Row (I ⊕ J) where
  w := Sum.elim w.w (fun _ => 0)
  pos := by rintro (i|i); exact w.pos i; exact le_rfl
  small := by simpa [Fintype.sum_sum_type] using w.small

def right (w : Storage.Row J) : Storage.Row (I ⊕ J) where
  w := Sum.elim (fun _ => 0) w.w
  pos := by rintro (i|i); exact le_rfl; exact w.pos i
  small := by simpa [Fintype.sum_sum_type] using w.small

def fst (x : V I J) (i : I) := x (some (.inl i))
def snd (x : V I J) (i : J) := x (some (.inr i))

theorem act_left (w : Storage.Row I) (x : V I J) :
    (left w).act (data x) = w.act (fst x) := by
  simp [Storage.Row.act,dot,left,Fintype.sum_sum_type,Storage.data,fst]

theorem act_right (w : Storage.Row J) (x : V I J) :
    (right w).act (data x) = w.act (snd x) := by
  simp [Storage.Row.act,dot,right,Fintype.sum_sum_type,Storage.data,snd]

def pushL (M : Meter I A) (a : Option A) : Step (I ⊕ J) :=
  .update (Sum.elim (fun i => left (M.update a i)) (fun j => right (.hold j)))

def pushR (P : Meter J C) (a : Option C) : Step (I ⊕ J) :=
  .update (Sum.elim (fun i => left (.hold i)) (fun j => right (P.update a j)))

variable (M : Meter I A) (P : Meter J C)

def program : Program Op (H A C) (I ⊕ J)
  | .off,_ => .off
  | .pause,_ => .pause
  | .seal,_ => .boundary
  | .boot,_ => .start (Sum.elim M.init P.init)
  | .left,_ => pushL M none
  | .right,_ => pushR P none
  | .scan,.inl (some a) => pushL M (some a)
  | .scan,.inr (some b) => pushR P (some b)
  | .scan,.inl none => .read (left M.w) Storage.zero
  | .scan,.inr none => .read (right P.w) Storage.zero

omit [Fintype J] in
theorem scale (w : Storage.Row I) (x : I → ℝ) (r) :
    w.act (fun i => x i*r) = w.act x*r := by
  unfold Storage.Row.act dot
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def Has (n : ℕ) (l : List A) (y : I → ℝ) :=
  ∃ r : ℝ, 0 < r ∧ y = fun i => M.column n l i*r

def Both (n m : ℕ) (l : List A) (r : List C) (x : V I J) :=
  Has M n l (fst x) ∧ Has P m r (snd x)

theorem initial (x : V I J) (h) :
    Both M P 0 0 [] [] (Step.high 0 x (program M P .boot h)) := by
  rw [program,Step.high_start]
  constructor <;> refine ⟨1,by norm_num,?_⟩ <;> funext i <;> rw [mul_one] <;> rfl

omit [Fintype J] in
theorem quarter {y l} (h : Has M n l y) :
    Has M n l (fun i => y i/4) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u/4,by positivity,funext fun i => by ring⟩

def action (n : ℕ) (l : List A) (a : Option A) (i) := (M.update a i).act (M.column n l)

omit [Fintype J] in
theorem increment {y l} (h : Has M n l y) {a : Option A} {n' l'}
    (e : ∀ i, action M n l a i = M.column n' l' i) :
    Has M n' l' (fun i => (M.update a i).act y) := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨u,hu,funext fun i => ?_⟩
  rw [scale,← e]; rfl

end Gauge

end Attainable
end
