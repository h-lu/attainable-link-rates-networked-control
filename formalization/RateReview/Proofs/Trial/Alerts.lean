module

public import RateReview.Proofs.Trial.Search
public import RateReview.Proofs.Branch.Hub
public import RateReview.Proofs.Guard.Cost

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial


open Guard

variable {X : Type} {b : Excess} {B : ℝ} {T : ℕ} {c : ℕ → ℝ}

theorem for_free {r : ℝ} (h : ∀ i, c i ≤ r) (hB : 0 ≤ B) : Limit c r B :=
  fun a _ _ => (interval_le (fun t _ => h (a+t))).trans (le_add_of_nonneg_right hB)

theorem finite_cost (h : ∀ i, c i ≤ 1) (ht : ∀ i ≥ T, c i = 0)
    (hb : (T:ℝ) ≤ B) : Limit c 0 B := by
  have he (a n) : blockCost c a n ≤ ((T-a:ℕ):ℝ) := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_comm,blockCost_add,blockCost_one]
      rcases le_or_gt T a with ha|ha
      · rw [ht a ha,zero_add]
        exact (ih _).trans (by gcongr; omega)
      refine ((add_le_add (h a) (ih (a+1)))).trans ?_
      exact_mod_cast (show 1+(T-(a+1)) ≤ T-a by omega)
  intro a n _
  rw [mul_zero,zero_add]
  exact (he a n).trans ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hb)

theorem last_cost (h : Limit c 0 B) (hc : ∀ i, 0 ≤ c i) :
    ∃ N, ∀ i ≥ N, c i < 1 := by
  by_contra! he
  have hh (n : ℕ) : ∃ k : ℕ, (n:ℝ) ≤ blockCost c 0 k := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨i,hi,he⟩ := he k
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      refine ⟨k+j+1,?_⟩
      rw [blockCost_add,blockCost_one,blockCost_add,zero_add,zero_add,Nat.cast_succ]
      exact add_le_add (le_add_of_le_of_nonneg hk
        (Finset.sum_nonneg fun _ _ => hc _)) he
  obtain ⟨n,hn⟩ := exists_nat_gt (max B 0)
  obtain ⟨k,hk⟩ := hh n
  cases k with
  | zero => simp at hk; simp [hk] at hn
  | succ k => linarith [h 0 (k+1) (by omega),le_max_left B 0]

inductive Style : Excess → Type
  | short {c : LogCode} (r : Rates (logValue c)) : Style (.fixed c)
  | long {c : LogCode} (h : 1 ≤ logValue c) : Style (.fixed c)
  | unknown : Style .someFinite

namespace Style

def price : Style b → Bool → ℚ
  | .short r => r.q
  | _ => fun _ => 0

def alert : Style b → Call X → Bool → Prop
  | .short _,a,i => on a i
  | _,a,_ => a.1 = none

def bill (S : Style b) (a : Call X) (i : Bool) : ℝ := if S.alert a i then 1 else 0

theorem le (S : Style b) (a : Call X) (i) : S.bill a i ≤ 1 := by unfold bill; split <;> norm_num

theorem nonneg (S : Style b) (i) : 0 ≤ S.price i := by
  cases S with
  | short r => exact r.pos i
  | _ => exact le_rfl

theorem last {S : Style b} {z : ℕ → Call X}
    (ha : Allows b B) (h : ∀ i, Limit (fun t => S.bill (z t) i) (S.price i) B) :
    ∃ N, ∀ i ≥ N, (z i).1 ≠ none := by
  cases S with
  | short r =>
    refine ⟨1,fun i hi => ?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact single r (c := fun i t => (Style.short r).bill (z t) i)
      (fun t i he => by simp [bill,alert,he]) (by rw [ha.2] at h; exact h) j
  | long | unknown =>
    have hh := h false
    simp only [price,Rat.cast_zero] at hh
    obtain ⟨N,hN⟩ := last_cost hh (fun t => by unfold bill; split <;> norm_num)
    exact ⟨N,fun i hi he => by simpa [bill,alert,he] using hN i hi⟩

theorem expenses (S : Style b) (u : ℕ → X) (ha : Allows b B)
    (he : b = .someFinite → 1 ≤ B) (i) :
    Limit (fun t => S.bill (schedule (Branch.launch u) t) i) (S.price i) B := by
  cases S with
  | short r =>
    have hu : Single (Branch.launch u) := ⟨rfl,fun _ => by simp [Branch.launch]⟩
    rw [ha.2]
    apply Limit.mono (show Limit (demand i) (r.q i) _ from demand_cost r i)
    intro t
    by_cases ht : t = 0 ∨ Guard.phase t = i <;> simp [bill,alert,signal hu,demand,ht]
  | long h =>
    simp only [price,Rat.cast_zero]
    apply finite_cost (T := 1)
    · intro t; exact le ..
    · rintro (_|t) ht
      · omega
      · simp [bill,alert,schedule,Branch.launch]
    simpa only [Nat.cast_one,ha.2] using h
  | unknown =>
    simp only [price,Rat.cast_zero]
    apply finite_cost (T := 1)
    · intro t; exact le ..
    · rintro (_|t) ht
      · omega
      · simp [bill,alert,schedule,Branch.launch]
    simpa using he rfl
end Style

end Trial

end Attainable
end
