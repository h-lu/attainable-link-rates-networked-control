module

public import RateReview.Proofs.Reel.Player

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Reel
open Effective Score Grid Relay

variable {Y A S : Type} {E : Screen S}

variable {z : ℕ → Edit Y} {i j k t : ℕ}

def fresh (z : ℕ → Edit Y) (t : ℕ) := (state z t).2
def active (z : ℕ → Edit Y) (t : ℕ) := (state z t).1

theorem flowing (h : ∀ t < k, z (i+t) ≠ .install) :
    active z (i+k) = turn^[k] (active z i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',← ih (fun t ht => h _ (by omega)),← Nat.add_assoc]
    have hi := h k (by omega)
    rw [active,state]
    cases e : z (i+k) with
    | install => contradiction
    | _ => rfl

theorem fresh_idle (h : ∀ t, i ≤ t → t < j → z t = .idle) (hi : i ≤ j) :
    fresh z j = fresh z i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [fresh,still (z := z) (i := i) (t := k)
    (fun t ht => h _ (by omega) (by omega))]; rfl

theorem installed (h : z t = .install) : state z (t+1) = (fresh z t,[]) := by
  rw [state,h]; rfl

theorem written {a} (h : z t = .write a) : fresh z (t+1) = a :: fresh z t := by
  rw [fresh,state,h]; rfl

variable {b : ℕ → Event A} {p : ℕ → ℕ} {f : ℕ → A} {n : ℕ}
  (h : Timing b n f p) (e : A → Edit Y)

theorem found (he : (edit e ∘ b) t ≠ .idle) : ∃ a, b t = .mark a := by
  simp only [Function.comp_apply] at he
  cases ha : b t <;> rw [ha] at he <;> first | contradiction | exact ⟨_,rfl⟩

include h

theorem receipt (i) :
    fresh (edit e ∘ b) (p i) = fresh (edit e ∘ b) (beginAt n p i) := by
  apply fresh_idle _ (h.le i)
  intro t ht hj
  rw [Function.comp_apply,h.wait i t ht hj]; rfl

theorem empty : fresh (edit e ∘ b) (p 0) = [] := by
  suffices fresh (edit e ∘ b) (p 0) = fresh (edit e ∘ b) 0 from this
  apply fresh_idle _ (Nat.zero_le _)
  intro t _ ht
  by_contra he
  obtain ⟨a,ha⟩ := found _ he
  obtain ⟨i,hi,_⟩ := h.locate ha
  exact ht.not_ge (hi ▸ h.strict.monotone (Nat.zero_le i))

theorem build {l : Word Y} (i : ℕ)
    (hw : ∀ j (hj : j < l.length), e (f (i+j)) = .write l[j]) :
    fresh (edit e ∘ b) (p (i+l.length)) =
      l.reverse ++ fresh (edit e ∘ b) (p i) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have hh := ih (by
      intro j hj
      have he := hw j (by simp; omega)
      exact he.trans (congrArg Edit.write (List.getElem_append_left hj)))
    have he : (edit e ∘ b) (p (i+l.length)) = .write a := by
      rw [Function.comp_apply,h.atTime,edit]
      simpa using hw l.length (by simp)
    simp only [List.length_append,List.length_singleton,← Nat.add_assoc]
    rw [receipt h e,beginAt,written he,hh]
    simp

theorem line {i j : ℕ} (hi : i ≤ j)
    (he : ∀ l, i ≤ p l → p l < j → e (f l) ≠ .install) :
    project e b j = front (active (edit e ∘ b) i) (j-i) := by
  have hw : ∀ t < j-i, (edit e ∘ b) (i+t) ≠ .install := by
    intro t ht hh
    obtain ⟨a,ha⟩ := found e (t := i+t) (b := b) (by rw [hh]; simp)
    obtain ⟨l,hl,hf⟩ := h.locate ha
    rw [Function.comp_apply,ha,edit,← hf] at hh
    exact he l (by omega) (by omega) hh
  have hh := flowing hw
  rw [Nat.add_sub_of_le hi] at hh
  exact congrArg (fun l : Word Y => l.head?.map Prod.snd) hh

omit h in
theorem silent (i : ℕ) : front ([] : Word Y) i = none := by
  have hh : turn^[i] ([] : Word Y) = [] := by
    induction i with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',ih]; rfl
  rw [front,hh]; rfl

theorem install_one {l : Word Y} (i : ℕ)
    (hw : ∀ j (hj : j < l.length), e (f (i+j)) = .write l[j])
    (hd : e (f (i+l.length)) = .install)
    (hh : fresh (edit e ∘ b) (p i) = []) :
    active (edit e ∘ b) (p (i+l.length)+1) = l.reverse := by
  have hs : (edit e ∘ b) (p (i+l.length)) = .install := by
    rw [Function.comp_apply,h.atTime,edit,hd]
  rw [active,installed hs]
  simp only [build h e i hw,hh,List.append_nil]

end Reel

end Attainable
end
