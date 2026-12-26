module

public import RateReview.Proofs.Storage.Column

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Storage
open Design Effective Signal Score

variable {I A : Type} [Fintype I] {n : ℕ}
variable (D : Machine I A (1/4))

def search : Option A → Step I
  | none => .read (positive D) zero
  | some a => .update (forward D (some a))

def sweep : Program Bool (Option A) I :=
  fun b a => if b then .start (beginAt D) else search D a

def pulse (t : ℕ) := decide (t=0)

theorem sweep_iff : (sweep D).Pass n pulse 0 ↔ NeverHalts n := by
  let X := (sweep D).high n pulse
  have hi (f) : X f 1 = pair 1 (D.column n []) := by
    change (sweep D).high _ _ _ (0+1) = _
    rw [Program.high]
    exact beginAt_start ..
  have hs (f t) : X f (t+1+1) = Step.high n (X f (t+1)) (search D (f (t+1))) := by
    simp only [X,Program.high,sweep,pulse,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,
      ite_false]
  rw [← positive_iff D]
  constructor
  · intro h l
    have hx : X (fun j => l[j-1]?) (l.length+1) = pair 1 (D.column n l) := by
      suffices ∀ t ≤ l.length, X (fun j => l[j-1]?) (t+1) = pair 1 (D.column n (l.take t))
        from by simpa using this l.length le_rfl
      intro t ht
      induction t with
      | zero => exact hi _
      | succ t ih =>
        rw [hs,Nat.add_sub_cancel,List.getElem?_eq_getElem ht,search,ih (by omega),
          Step.high_update,data_pair,List.take_succ_eq_append_getElem ht]
        exact congrArg (pair 1) (funext (forward_apply D n _ _))
    have hc : X (fun j => l[j-1]?) (l.length+1+1) none ≤ 7-0 := h _ _
    rw [hs,hx,Nat.add_sub_cancel,List.getElem?_eq_none le_rfl,search,Step.high_read] at hc
    simpa [pair,zero] using hc
  · intro h f t
    have hX (i) : data (X f (i+1)) = 0 ∨ ∃ l, data (X f (i+1)) = D.column n l := by
      induction i with
      | zero => exact .inr ⟨[],by rw [hi,data_pair]⟩
      | succ i ih =>
        rw [hs]
        cases f (i+1) with
        | none => exact .inl (by rw [search,Step.high_read,data_pair])
        | some a =>
          rw [search,Step.high_update,data_pair]
          rcases ih with h₀|⟨l,hl⟩
          · exact .inl (by simp [h₀,Row.act,dot,Pi.zero_def])
          exact .inr ⟨l++[a],by rw [hl]; exact funext (forward_apply D n _ _)⟩
    change X f (t+1) none ≤ 7-0
    cases t with
    | zero => rw [hi]; norm_num [pair]
    | succ i =>
      rw [hs]
      cases f (i+1) with
      | some a => rw [search,Step.high_update]; norm_num [pair]
      | none =>
        rw [search,Step.high_read]
        rcases hX i with h₀|⟨l,hl⟩
        · norm_num [pair,h₀,zero,Row.act,dot]
        simp [pair,hl,zero,h l]

def attempt : Program (Option (Option A)) Bool I
  | none, _ => .start (biased D)
  | some none, _ => .read (negative D) (threshold D)
  | some (some a), b => if b then .charge else .centered (forward D (some a))

def witness (l : List A) : ℕ → Option (Option A)
  | 0 => none
  | i+1 => some l[i]?

end Storage

end Attainable
end
