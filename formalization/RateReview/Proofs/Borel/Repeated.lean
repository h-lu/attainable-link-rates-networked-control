module

public import RateReview.Proofs.Borel.Calendar

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

variable {α X Y Z : Type} [MeasurableSpace α] {i k n m : ℕ}
    {f : α → X} {g : α → Y} {u : α → ℕ → X} {v : α → ℕ → Y}

open Offer

variable {z : α → ℕ → Option X} [Finite X]

def returns (s : ℕ → Option X) (l : List X) :=
  ∃ w, Repeats s w ∧ initial w l.length = l

theorem returns_iff (s : ℕ → Option X) (l : List X) :
    returns s l ↔
      ∀ n, ∃ k w, Branch.Segment s k (l.length+n) w ∧ initial w l.length = l := by
  constructor
  · rintro ⟨w,hw,he⟩ n
    obtain ⟨k,hk⟩ := hw (l.length+n)
    exact ⟨k,w,hk,he⟩
  intro h
  choose k w hw he using h
  obtain ⟨y,hy⟩ := recurrent w
  refine ⟨y,fun n => ?_,?_⟩
  · obtain ⟨i,hi,hg⟩ := frequently_atTop.mp (hy n) n
    exact ⟨k i,(hw i).1,fun j hj =>
      ((hw i).2 j (by omega)).trans (congrArg some (hg j hj))⟩
  obtain ⟨i,hg⟩ := (hy l.length).exists
  exact (initial_congr hg).symm.trans (he i)

theorem readable_returns (hz : Reads z) (l : List X) :
    MeasurableSet {x | returns (z x) l} := by
  simp only [returns_iff]
  apply all_set
  intro n
  apply exists_set
  intro k
  let a := l.length+n
  let test := fun d : List (Option X) =>
    ∃ w, Branch.Segment (fun i => d.getD i none) k a w ∧ initial w l.length = l
  have he : ∀ x w, Branch.Segment (fun i => (initial (z x) (k+a+1)).getD i none) k a w ↔
      Branch.Segment (z x) k a w := by
    intro x w
    simp only [Branch.Segment]
    rw [getD_initial (show k < k+a+1 by omega)]
    refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
    rw [getD_initial (show k+(j+1) < k+a+1 by omega)]
  simpa only [test,he,a] using (hz.take (k+a+1)).test test

theorem repeat_path [Nonempty X] (hz : Reads z) (h : ∀ x, ∃ w, Repeats (z x) w) :
    ∃ w, Reads w ∧ ∀ x, Repeats (z x) (w x) := by
  have h0 (x) : returns (z x) [] := by
    obtain ⟨w,hw⟩ := h x; exact ⟨w,hw,rfl⟩
  have hs : ∀ x l, returns (z x) l → ∃ a, returns (z x) (l++[a]) := by
    rintro x l ⟨w,hw,he⟩
    exact ⟨w l.length,w,hw,by simp [initial_succ,he]⟩
  obtain ⟨w,hw,hp⟩ := path (readable_returns hz) h0 hs
  refine ⟨w,hw,fun x n => ?_⟩
  obtain ⟨y,hy,he⟩ := hp x n
  rw [length_initial] at he
  obtain ⟨k,hk⟩ := hy n
  refine ⟨k,hk.1,fun i hi => (hk.2 _ hi).trans (congrArg some ?_)⟩
  have hh := congrArg (fun l => l.getD i (y i)) he
  simpa only [getD_initial hi] using hh

end Borel

end Attainable
end
