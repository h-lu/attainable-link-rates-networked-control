module

public import RateReview.Proofs.Contest.Nominal

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Contest
open Effective Grid Relay Reel Script Nat.Partrec

variable {n m k t : ℕ} {u : ℕ → Move}

variable {τ : Attainable.Row} {Y : Kind} {b : Excess} {L : ℕ → Prop}

def algorithm (Y : Kind) := Y = .C ∨ Y = .D

structure Possible (τ : Attainable.Row) (Y : Kind) (b : Excess) (u : ℕ → Move) : Prop where
  choice : τ = .reserve → ∃ i, u i ≠ .reserve
  credit : b = .someFinite → ∃ i, u i ≠ .count
  regular : algorithm Y → Regular u
  finite : Y = .S → combined.Stops u
  checks : ∀ m k, u = watchword m k → NeverHalts k

inductive SafeMode (τ : Attainable.Row) (b : Excess) : (ℕ → Move) → Prop
  | basic {u : ℕ → Move} (h : ∀ i, Contest.basic (u i)) : SafeMode τ b u
  | charge (m : ℕ) : SafeMode τ b (Choice.choices .reserve m)
  | spend (m : ℕ) (h : b = .someFinite) : SafeMode τ b (Choice.choices .count m)
  | score (m k : ℕ) (h : NeverHalts k) (h' : τ = .base) : SafeMode τ b (watchword m k)

structure Ready (τ : Attainable.Row) (Y : Kind) (b : Excess) (u : ℕ → Move) : Prop where
  safe : SafeMode τ b u
  regular : algorithm Y → Regular u
  finite : Y = .S → combined.Stops u

def target (τ : Attainable.Row) (Y : Kind) (b : Excess) : Tag :=
  match Y,τ,b with
  | .A,.base,.fixed _ => .base
  | .A,.reserve,.fixed _ => .plus
  | .A,_,.someFinite => .extra
  | .C,_,_ | .D,_,_ => .algo
  | .S,.base,_ => .nominal
  | .S,.reserve,_ => .finite

theorem hard (h : burstLevel b τ Y L) : Reduces L (task (target τ Y b)) := by
  cases Y <;> cases τ <;> cases b <;>
    first | exact first h | exact negative h | exact second h | exact third h

theorem necessary (h : combined.Path (number (target τ Y b) n) u)
    (hp : Possible τ Y b u) : task (target τ Y b) n := by
  rw [combined_path] at h
  cases Y with
  | A =>
    cases b with
    | fixed c =>
      cases τ with
      | base => exact base_extract h
      | reserve => exact Choice.plus.extract h (hp.choice rfl)
    | someFinite => cases τ <;> exact Choice.extra.extract h (hp.credit rfl)
  | C => exact extracts h (hp.regular (.inl rfl))
  | D => exact extracts h (hp.regular (.inr rfl))
  | S =>
    cases τ with
    | base =>
      obtain ⟨m,hm⟩ := nominal_extract h (hp.finite rfl)
      exact ⟨m,hp.checks _ _ hm⟩
    | reserve => exact finite_extract h (hp.finite rfl)

theorem sufficient (h : task (target τ Y b) n) :
    ∃ u, combined.Path (number (target τ Y b) n) u ∧ Ready τ Y b u := by
  simp only [combined_path]
  cases Y with
  | A =>
    cases b with
    | fixed c =>
      cases τ with
      | base => exact ⟨_,base_play h,.basic (fun _ => .inl rfl),by simp [algorithm],by simp⟩
      | reserve =>
        obtain ⟨m,hm⟩ := h
        exact ⟨_,Choice.plus.build hm,.charge m,by simp [algorithm],by simp⟩
    | someFinite =>
      have ht : target τ .A .someFinite = .extra := by cases τ <;> rfl
      rw [ht] at h ⊢
      obtain ⟨m,hm⟩ := h
      exact ⟨_,Choice.extra.build hm,.spend m rfl,by simp [algorithm],by simp⟩
  | C | D =>
    obtain ⟨u,hu,hr,hb⟩ := solves h
    exact ⟨u,hu,.basic hb,fun _ => hr,by simp⟩
  | S =>
    cases τ with
    | base =>
      obtain ⟨m,hm⟩ := h
      exact ⟨_,watching n m,.score m _ hm rfl,by simp [algorithm],fun _ => stops_watch ..⟩
    | reserve =>
      obtain ⟨u,hu,hs,hb⟩ := finite_play h
      exact ⟨u,hu,.basic hb,by simp [algorithm],fun _ => hs⟩

end Contest

end Attainable
end
