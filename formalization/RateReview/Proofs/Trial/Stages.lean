module

public import RateReview.Proofs.Trial.Cost

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

variable {P : ℕ} {R : Prices P} {D : Solver R} {j n t m k : ℕ} {u : ℕ → Cmd D}
  {f : ℕ → Move} {p : ℕ → ℕ}


inductive Stage
  | reset | read | stop | pause | charge | spend | beginScore | plus | search


def immediate : Move → Stage
  | .reserve => .charge
  | .count => .spend
  | .start => .beginScore
  | .load => .plus
  | .watch => .search
  | _ => .pause

def later : Move → Stage
  | .reserve => .charge
  | .watch => .search
  | _ => .pause

def stage : Event A → Move → Stage
  | .load,_ => .read
  | .start,_ => .stop
  | .mark (.inr a),_ => immediate a
  | .wait,x => later x
  | _,_ => .pause

def now (D : Solver R) (c : Cmd D) := stage (event D c) c.2

structure Stages (v : ℕ → Stage) (l : ℕ) (f : ℕ → Move) (q : ℕ → ℕ) : Prop where
  read : ∀ i < l, v i = .read
  stop : v l = .stop
  advance : StrictMono q
  after : l < q 0
  initial : ∀ t, l < t → t < q 0 → v t = .pause
  atTime : ∀ i, v (q i) = immediate (f i)
  waits : ∀ i t, q i < t → t < q (i+1) → v t = later (f i)

namespace Run
variable (h : Run D u j f p)
include h
theorem remember (t) : (u (t+1)).2 = memory (event D (u t)) (u t).2 := by
  obtain ⟨_,he⟩ := Guide.extract h.plays
  have hh := congrArg (fun g => (g t).2) he
  exact (congrArg (fun g => (g (t+1)).2) he).symm.trans
    (congrArg (memory (event D (u t))) hh)

def times (R : Prices P) (j : ℕ) (p : ℕ → ℕ) (i : ℕ) :=
  p (((headList R).list j).length+i)

theorem stages : Stages (now D ∘ u) (2*j) f (times R j p) := by
  let r := ((headList R).list j).length
  have atq (i) : event D (u (times R j p i)) = .mark (.inr (f i)) := by
    change (event D ∘ u) (p (r+i)) = _
    rw [h.time.atTime,after_join]
  have midway (i t) (hl : times R j p i < t) (hu : t < times R j p (i+1)) :
      event D (u t) = .wait :=
    h.time.wait (r+i+1) t hl (by rw [Nat.add_assoc]; exact hu)
  have early (t) (ht : 2*j < t) (hi : t < times R j p 0) :
      event D (u t) = .wait ∨ ∃ a, event D (u t) = .mark (.inl a) := by
    obtain ⟨i,hb,hc⟩ := h.time.index t ht
    rcases hc.eq_or_lt with rfl|hc
    · have he := h.time.atTime i
      have hr : i < r := h.time.strict.lt_iff_lt.mp hi
      rw [initial_join hr] at he
      exact .inr ⟨_,he⟩
    exact .inl (h.time.wait _ _ hb hc)
  refine ⟨fun i hi => ?_,?_,fun _ _ hi => h.time.strict (Nat.add_lt_add_left hi _),
    (h.time.first r).trans' ?_ |>.trans (h.time.le r),?_,?_,?_⟩
  · simp only [Function.comp_apply,now,h.load_iff.mpr hi,stage]
  · have hh : event D (u (2*j)) = .start := h.time.start
    simp [now,hh,stage]
  · omega
  · intro t ht hi
    have hw (s) (hs : 2*j+1 ≤ s) (hh : s ≤ t) : (u s).2 = .work := by
      induction s,hs using Nat.le_induction with
      | base =>
        rw [h.remember,show event D (u (2*j)) = _ from h.time.start]
        rfl
      | succ s hs ih =>
        rw [h.remember,ih (by omega)]
        rcases early s hs (by omega) with he|⟨a,he⟩ <;> rw [he] <;> rfl
    rw [Function.comp_apply,now,hw _ ht le_rfl]
    rcases early t ht hi with he|⟨a,he⟩ <;> rw [he] <;> rfl
  · intro i
    rw [Function.comp_apply,now,atq]; rfl
  intro i t hl hu
  have hw : (u t).2 = f i := by
    induction t,hl using Nat.le_induction with
    | base => rw [h.remember,atq]; rfl
    | succ t ht ih => rw [h.remember,midway _ _ ht (by omega),ih (by omega)]; rfl
  rw [Function.comp_apply,now,hw,midway _ _ hl hu]
  rfl
end Run

end Trial

end Attainable
end
