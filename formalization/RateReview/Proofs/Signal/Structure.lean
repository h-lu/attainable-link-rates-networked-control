module

public import RateReview.Proofs.Signal.Hidden
public import RateReview.Proofs.Design.Contraction

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Signal
open Design Effective Geometry

open Label
variable {g : Net} {U K : Type} [Fintype K]
namespace System

variable {S : System g U K} {b : Body S.layout}


def rank : S.Index → ℕ
  | fresh _ | aux _ => 0
  | mem (_,l,_) => l.val + 1
  | gate _ _ => S.D.top.val + 2
  | store _ | score => 1

def Early (S : System g U K) := S.D.depth ≠ none

theorem early_pred (h : S.Early) {v : Site g} {a : U} {l i}
    (he : S.D.source v a l = some i) : i.val < l.val := by
  simp only [Monitor.source,Monitor.pred,show S.D.depth ≠ none from h,ite_false] at he
  split at he
  · contradiction
  split at he
  · next hh =>
    rw [Option.some.inj he |>.symm]
    change l.val-1 < l.val
    omega
  contradiction

theorem early_value (h : S.Early) (v : Site g) (a : U) (l : S.D.Layer)
    (x y : S.State) (hh : ∀ j : S.Index, rank j < l.val + 1 → x j = y j) (P) :
    S.value x v a l P = S.value y v a l P := by
  have he : S.prior x v a l = S.prior y v a l := by
    funext q
    unfold prior
    cases hi : S.D.source v a l with
    | none => rfl
    | some i =>
      have hp := early_pred h hi
      dsimp only
      rw [hh (S.cell v i q) (Nat.succ_lt_succ hp)]
  have he' (k) : x (S.input v k) = y (S.input v k) := hh _ (Nat.succ_pos _)
  unfold value
  rw [he,funext he',hh (S.enable v) (Nat.succ_pos _)]

theorem early_rule (h : S.Early) (i : S.Index) (a : U) (n : ℕ) (x y : S.State)
    (hh : ∀ j, rank j < rank i → x j = y j)
    (hw : ∀ j, S.work j a n x = S.work j a n y) :
    S.rule i a n x = S.rule i a n y := by
  cases i with
  | fresh _ | aux _ => rfl
  | mem k =>
    obtain ⟨v,l,q⟩ := k
    dsimp only [rule,localMem]
    rw [early_value h v a l x y hh]
  | gate j v =>
    dsimp only [rule,event]
    rw [early_value h v a S.D.top x y (fun i hi => hh i (Nat.lt_succ_of_lt hi))]
  | store j => exact hw (some j)
  | score => exact hw none

def DampedWork (S : System g U K) (n : ℕ) :=
  ∀ j a e x y r, (∀ i, |e i| ≤ (S.R : ℝ)) → 0 ≤ r → (∀ i, |x i - y i| ≤ r) →
    |S.B.transform j a n e x - S.B.transform j a n e y| ≤ r / 2

def Idle (S : System g U K) (n : ℕ) :=
  ∀ j a e x y, S.B.transform j a n e x = S.B.transform j a n e y

variable {n P : ℕ} {p : Plant}

theorem eq_hidden {x y : S.State} {k : ℕ} (hk : 0 < k)
    (h : ∀ j, rank j < k → x j = y j) :
    (fun i => x (S.hidden i)) = fun i => y (S.hidden i) :=
  funext fun _ => h _ hk

theorem layered (he : S.Early) (h : S.Idle n) : Layered (S.plan b) n rank := by
  intro i a x y hh
  cases i with
  | fresh _ | aux _ => rfl
  | mem m =>
    obtain ⟨v,l,q⟩ := m
    apply early_rule he _ _ _ x y hh
    intro j
    unfold work
    rw [eq_hidden (k := l.val+1) (Nat.succ_pos _) hh]
    exact h _ _ _ _ _
  | gate j v =>
    apply early_rule he _ _ _ x y hh
    intro k
    unfold work
    rw [eq_hidden (k := S.D.top.val+2) (Nat.succ_pos _) hh]
    exact h _ _ _ _ _
  | store j | score =>
    apply early_rule he _ _ _ x y hh
    intro k
    unfold work
    rw [eq_hidden (k := 1) one_pos hh]
    exact h _ _ _ _ _

def cap (M : ℝ) : S.Index → ℝ
  | fresh _ => S.R
  | _ => M

theorem damped (he : S.Early) (h : S.DampedWork n) (M : ℝ) :
    Damped (S.plan b) n (cap M) rank := by
  intro i a x y hx hy hh r hr hxy
  have hl : (0:ℝ) ≤ r/2 := by positivity
  change |S.rule i a n x - S.rule i a n y| ≤ _
  have ht (hi : rank i = 1) (j) : |S.work j a n x - S.work j a n y| ≤ r / 2 := by
    rw [hi] at hh hxy
    unfold work
    rw [eq_hidden one_pos hh]
    exact h _ _ _ _ _ _ (fun i => hy (S.hidden i)) hr
      (fun k => hxy (S.payload k) (by cases k <;> rfl))
  cases i with
  | fresh _ | aux _ => simpa [rule] using hl
  | mem m =>
    obtain ⟨v,l,q⟩ := m
    dsimp only [rule,localMem]
    rw [early_value he v a l x y hh,sub_self,abs_zero]
    exact hl
  | gate j v =>
    dsimp only [rule,event]
    rw [early_value he v a S.D.top x y (fun i hi => hh i (Nat.lt_succ_of_lt hi)),
      sub_self,abs_zero]
    exact hl
  | store j => exact ht rfl (some j)
  | score => exact ht rfl none

variable [Fintype U] [Nonempty U] (h : Compiled (S.plan b) P n p)
include h

theorem contracts (he : S.Early) (hw : S.DampedWork n) : Contracts p := by
  obtain ⟨M,hM⟩ := b.compact.exists_bound_of_continuousOn (continuousOn_id)
  apply h.contracts (damped he hw M)
  intro x hx i
  have hi : |x i| ≤ M := (norm_le_pi_norm x i).trans (hM _ hx)
  cases i with
  | fresh i => exact b.small x hx i
  | _ => exact hi

theorem forgets (he : S.Early) (hw : S.Idle n) : Forgets p :=
  h.forgets (layered he hw)

end System

end Signal

end Attainable
end
