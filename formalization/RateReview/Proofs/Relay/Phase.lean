module

public import RateReview.Proofs.Relay.Wait

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Relay
open Effective Score Grid Counter


open Mission Phase
variable {A : Type} [Fintype A] {M : Mission A} {D : M.Solver}

namespace Walk

variable (W : Walk D) {i j k : ℕ} {s t : Store} {a : A}

/-- The counter at position one is the number of completed calls. -/
def Ready (j : ℕ) (m : Memory A) (i : ℕ) :=
  match m with
  | .inl n => ∃ s, W.pos i = (choose,s) ∧ s 0 = n ∧ s 1 = j
  | .inr a => ∃ s, W.pos i = (frozen a,s)

def Request (m : Memory A) (i : ℕ) (a : A) :=
  match m with
  | .inl _ => W.ask i = some a
  | .inr b => b = a

def After (j : ℕ) (m : Memory A) (i : ℕ) (a : A) (k : ℕ) :=
  W.Idle i k ∧ W.legal k ∧ W.event k = .mark a ∧ W.Ready (j+1) (M.act a m) (k+1) ∧
    (∀ n, m = .inl n → i+j ≤ k)

variable {W} {m : Memory A}

theorem ask_exists (h : W.Ready j m i) (hw : W.Good) : ∃ a, W.Request m i a := by
  cases m with
  | inr b => exact ⟨b,rfl⟩
  | inl n =>
    obtain ⟨s,hs,_⟩ := h
    have ha := hw i
    rw [legal,hs] at ha
    cases he : W.ask i with
    | some b => exact ⟨b,he⟩
    | none => rw [he] at ha; exact False.elim ha

theorem process (h : W.Ready j m i) (ha : W.Request m i a)
    (hw : W.Good ∨ M.good a m) : M.good a m ∧ ∃ k, W.After j m i a k := by
  cases m with
  | inr b =>
    change b = a at ha
    subst b
    obtain ⟨s,hs⟩ := h
    obtain ⟨hl,he,ht⟩ := holds hs
    exact ⟨rfl,i,⟨le_rfl,fun _ h h' => False.elim (h'.not_ge h)⟩,hl,he,⟨_,ht⟩,
      fun _ h => by contradiction⟩
  | inl n =>
    obtain ⟨s,hs,rfl,rfl⟩ := h
    obtain ⟨k,t,hk,hi,ht,ht₁,ht₂⟩ := check hs ha
    have h₀ : t 2 ≠ 0 := hw.elim (test_pass ht) (fun h => by rw [ht₂]; exact h)
    obtain ⟨hw,hl,he,u,hu,h₁,h₂⟩ := emits ht h₀
    refine ⟨show M.next a (s 0) ≠ 0 by rwa [← ht₂],k+2,hi.trans hw,hl,he,?_,fun _ _ => by omega⟩
    rw [Mission.act]
    by_cases hf : M.final a = true <;> simp only [hf,ite_true] at hu ⊢
    · exact ⟨_,hu⟩
    · exact ⟨_,hu,h₁.trans ht₂,by rw [h₂,ht₁]⟩

theorem input_start (h : ∀ t < i, W.ask t = none) :
    ∃ s, W.pos i = (input,s) ∧ s 0 = i ∧ s 1 = 0 := by
  induction i with
  | zero => exact ⟨_,W.init,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨s,hs,h₀,h₁⟩ := ih (fun t ht => h _ (by omega))
    have he := W.step (q' := input) (t := assign s 0 (some 0) true) hs
      (by rw [h i (by omega)]; rfl)
    exact ⟨_,he.2,by simp [assign,val,h₀],by simp [assign,h₁]⟩

def Opens (W : Walk D) (n : ℕ) := (∀ i < n, W.ask i = none) ∧ W.ask n ≠ none

theorem loaded {n} (h : W.Opens n) :
    (∀ i < n, W.event i = .load ∧ W.legal i) ∧ W.event n = .start ∧ W.legal n ∧
    W.Ready 0 (.inl n) (n+1) := by
  constructor
  · intro i hi
    obtain ⟨s,hs,_⟩ := input_start (W := W) (i := i) (fun t ht => h.1 _ (ht.trans hi))
    rw [W.label hs,legal,hs,h.1 i hi]
    exact ⟨rfl,trivial⟩
  obtain ⟨s,hs,h₀,h₁⟩ := input_start h.1
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp h.2
  have he := W.step (q' := choose) (t := s) hs (by rw [ha]; rfl)
  rw [W.label hs,ha]
  exact ⟨rfl,he.1,_,he.2,h₀,h₁⟩

end Walk


end Relay

end Attainable
end
