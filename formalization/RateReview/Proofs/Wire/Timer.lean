module

public import RateReview.Proofs.Finite.Machine

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Wire



open Automata
variable {X α : Type} {f : ℕ → X}

theorem period_map (h : PeriodicTail f) {Y : Type} (g : X → Y) :
    PeriodicTail fun i => g (f i) := by
  obtain ⟨k,m,hm,h⟩ := h
  exact ⟨k,m,hm,fun i hi => congrArg g (h i hi)⟩

def shift (f : ℕ → X) (i j : ℕ) := f (i+j)

theorem tails (h : PeriodicTail f) : (range (shift f)).Finite := by
  obtain ⟨k,m,hm,h⟩ := h
  apply ((finite_Iio (k+m)).image (shift f)).subset
  rintro _ ⟨t,rfl⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases lt_or_ge t (k+m) with ht|ht
    · exact ⟨t,ht,rfl⟩
    have he : shift f t = shift f (t-m) := by
      funext i
      exact (congrArg f (show t+i = t-m+i+m by omega)).trans (h _ (by omega))
    rw [he]
    exact ih _ (by omega)

def next (a : range (shift f)) : range (shift f) :=
  ⟨fun i => a.val (1+i),by
    obtain ⟨a,t,rfl⟩ := a
    exact ⟨t+1,by funext i; exact congrArg f (Nat.add_assoc t 1 i)⟩⟩

def stamp (f : ℕ → X) (t : ℕ) : range (shift f) :=
  ⟨_,mem_range_self t⟩

theorem next_stamp (f : ℕ → X) (t) : next (stamp f t) = stamp f (t+1) :=
  Subtype.ext (funext fun i => congrArg f (Nat.add_assoc t 1 i).symm)

theorem periodic_clock {f : ℕ → ℕ} (h : PeriodicTail f) : ClockMachine f := by
  let : Finite (range (shift f)) := tails h
  have he (t) : next^[t] (stamp f 0) = stamp f t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',ih,next_stamp]
  exact clock_rep (stamp f 0) next (fun x => x.val 0) (fun t => by rw [he]; rfl)

theorem periodic_device {u : α → α} {g : List α → ℕ} {N : ℕ}
    (hf : PeriodicTail f) (F : X → α → ℕ)
    (h : ∀ l a, g (l++[a]) = F (f l.length) (u a))
    (hb : ∀ l, g l ≤ N) : Device u g := by
  let : Finite (range (shift f)) := tails hf
  let Q := range (shift f) × Fin (N+1)
  let cut (n : ℕ) : Fin (N+1) := ⟨min n N,Nat.lt_succ_of_le (min_le_right ..)⟩
  let q : Q := (stamp f 0,cut (g []))
  let δ (x : Q) (a : α) : Q := (next x.1,cut (F (x.1.val 0) a))
  have he (l) : (l.map u).foldl δ q = (stamp f l.length,cut (g l)) := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.map_append,List.foldl_append,ih,h]
      simp only [List.length_append,List.length_singleton,List.map_singleton,
        List.foldl_cons,List.foldl_nil,δ,next_stamp]
      rfl
  refine device_rep q δ (fun x => x.2.val) (fun l => ?_)
  rw [he]
  exact (min_eq_left (hb l)).symm

end Wire

end Attainable
end
