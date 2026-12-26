module

public import RateReview.Proofs.Script.Prefix

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Script
open Effective Grid Relay Reel

variable {A X Y : Type} [Primcodable X]

namespace Prefix
variable [Primcodable Y] (B : Prefix Y) (G : Game A X)
  {j i : ℕ} {f : ℕ → A} {u : ℕ → Y ⊕ A}

theorem before (h : ∀ k < i, ∃ hk : k < (B.list j).length, u k = .inl (B.list j)[k]) :
    (B.game G).state j u i = ((B.list j).drop i,G.start j) := by
  induction i with
  | zero => simp; rfl
  | succ i ih =>
    obtain ⟨hi,he⟩ := h i (by omega)
    rw [Game.state,ih (fun k hk => h k (by omega)),he]
    exact Prod.ext (by simp [game,act,List.tail_drop]) rfl

theorem at_join {i j} (f : ℕ → A) (hi : i ≤ (B.list j).length) :
    (B.game G).state j (join (B.list j) f) i = ((B.list j).drop i,G.start j) :=
  B.before G fun _ h => ⟨h.trans_le hi,initial_join _⟩

theorem suffix (j : ℕ) (f : ℕ → A) (i) :
    (B.game G).state j (join (B.list j) f) ((B.list j).length+i) = ([],G.state j f i) := by
  induction i with
  | zero => rw [Nat.add_zero,at_join _ _ _ le_rfl,List.drop_length]; rfl
  | succ i ih => rw [← Nat.add_assoc,Game.state,ih,after_join]; rfl

theorem joins : (B.game G).Path j (join (B.list j) f) ↔ G.Path j f := by
  constructor
  · intro h i
    have hi := h ((B.list j).length+i)
    rw [after_join,B.suffix] at hi
    exact hi.2
  · intro h i
    rcases lt_or_ge i (B.list j).length with hi|hi
    · rw [B.at_join G f hi.le,initial_join hi]
      simp [game,allow,List.head?_drop,hi]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [B.suffix,after_join]
    exact ⟨rfl,h i⟩

variable {B G}

theorem split (h : (B.game G).Path j u) :
    ∃ f, u = join (B.list j) f ∧ G.Path j f := by
  let l := B.list j
  have hh (i) (hi : i < l.length) : u i = .inl l[i] := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hx := h i
      rw [B.before G (fun k hk => ⟨hk.trans hi,ih k hk _⟩)] at hx
      cases he : u i with
      | inl y =>
        rw [he] at hx
        have hy : (l.drop i).head? = some y := hx
        rw [List.head?_drop,List.getElem?_eq_getElem hi] at hy
        rw [Option.some.inj hy]
      | inr a =>
        rw [he] at hx
        have hy : l.drop i = [] := hx.1
        simp [hi.not_ge] at hy
  have he (i) : ((B.game G).state j u (l.length+i)).1 = [] := by
    induction i with
    | zero =>
      have hb := B.before G (j := j) (i := l.length) (u := u)
        (fun k hk => ⟨hk,hh k hk⟩)
      exact (congrArg Prod.fst hb).trans List.drop_length
    | succ i ih =>
      rw [← Nat.add_assoc,Game.state]
      cases u (l.length+i) with
      | inl y => exact (congrArg List.tail ih).trans rfl
      | inr a => rfl
  have hf (i) : ∃ a, u (l.length+i) = .inr a := by
    cases e : u (l.length+i) with
    | inr a => exact ⟨a,rfl⟩
    | inl b =>
      have hv := h (l.length+i)
      rw [e] at hv
      have hb : ((B.game G).state j u (l.length+i)).1.head? = some b := hv
      rw [he] at hb
      contradiction
  choose f hf using hf
  have hu : u = join l f := by
    funext i
    rcases lt_or_ge i l.length with hi|hi
    · rw [hh i hi,initial_join hi]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [after_join,hf]
  exact ⟨f,hu,(B.joins G).mp (hu ▸ h)⟩

theorem stops : (B.game G).Stops (join (B.list j) f) ↔ G.Stops f := by
  constructor
  · rintro ⟨i,hi⟩
    rcases lt_or_ge i (B.list j).length with h|h
    · rw [initial_join h] at hi; contradiction
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [after_join] at hi
    exact ⟨k,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨(B.list j).length+i,by rw [after_join]; exact hi⟩

end Prefix

end Script

end Attainable
end
