module

public import RateReview.Proofs.Script.Read
public import RateReview.Proofs.Reel.Build

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Script
open Effective Grid Relay Reel


variable {Y A : Type}

abbrev Install (Y A : Type) := Option (Mark Y) ⊕ A
def layout (l : Word Y) := l.reverse.map some ++ [none]

def adjust : Install Y A → Edit Y
  | .inl (some y) => .write y
  | .inl none => .install
  | .inr _ => .idle

@[simp] theorem layout_length (l : Word Y) : (layout l).length = l.length+1 := by
  simp [layout]

variable (l : Word Y) (f : ℕ → A)
theorem put (j) (hj : j < l.reverse.length) :
    adjust (join (layout l) f j) = .write l.reverse[j] := by
  have hi : j < (l.reverse.map some).length := by simpa only [List.length_map] using hj
  rw [initial_join (by rw [layout_length,← List.length_reverse (as := l)]; omega)]
  simp only [layout,List.getElem_append_left hi,List.getElem_map,adjust]

theorem flip : adjust (join (layout l) f l.length) = .install := by
  rw [initial_join (by simp)]
  simp [layout,adjust]

theorem unique_switch (j) (h : adjust (join (layout l) f j) = .install) : j = l.length := by
  rcases lt_trichotomy j l.length with hj|he|hj
  · rw [put l f j (by simpa)] at h; contradiction
  · exact he
  have he : (layout l).length ≤ j := by simpa
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [after_join] at h; contradiction

variable {l f} {b : ℕ → Event (Install Y A)} {n : ℕ} {p : ℕ → ℕ}
    (h : Timing b n (join (layout l) f) p)

include h in
theorem showing (t : ℕ) : project adjust b t =
    if t < p l.length + 1 then none else front l (t - (p l.length+1)) := by
  split
  · next ht =>
    rw [line h adjust (Nat.zero_le t),show active (edit adjust ∘ b) 0 = [] from rfl,silent]
    intro i _ hi he
    rw [unique_switch _ _ i he] at hi
    omega
  next ht =>
    have ha : active (edit adjust ∘ b) (p l.length+1) = l := by
      have hh := install_one h adjust (l := l.reverse) 0 (by
        intro j hj; rw [zero_add]; exact put l f j hj)
        (by rw [zero_add,List.length_reverse]; exact flip l f) (empty h _)
      simpa using hh
    rw [line h adjust (le_of_not_gt ht),ha]
    intro i hi _ he
    rw [unique_switch _ _ i he] at hi
    omega

end Script

end Attainable
end
