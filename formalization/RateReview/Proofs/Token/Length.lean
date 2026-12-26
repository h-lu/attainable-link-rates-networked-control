module

public import RateReview.Proofs.Token.Meter

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Token
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}
    {T : ℕ × List ℕ → Prop} {X : Kind}

variable {A : Type} {p : A → Symbol} {u : ℕ → Option A} {v : ℕ → A}
    {w : Trace} {e d : Bool} {δ : ℝ}

open Storage

structure Block (w : Trace) (k m : ℕ) (e : Bool) : Prop where
  first : w k = some (e,birth)
  body : ∀ r < m, w (k+r+1) = some (e,rest)
  last : w (k+m+1) = some (e,finish)

def Exact (n : ℕ) (w : Trace) :=
  ∀ k m e, Block w k m e → m=n

def Timed (n : ℕ) (w : Trace) :=
  ∀ t e, w t = some (e,finish) → ∃ k, t = k+n+1 ∧ Block w k n e

def operation : Program Symbol Bool Bool
  | none,_ => .off
  | some (_,some false),d => .start (seed d)
  | some (_,none),_ => .update scale
  | some (_,some true),_ => .read sum Storage.zero

def timer (p : A → Symbol) : Program (Option A) Bool Bool :=
  fun a => operation (a.bind p)

def marks (p : A → Symbol) (u : ℕ → Option A) : Trace := fun i => (u i).bind p

theorem suitable (p : A → Symbol) : Frame.Suitable (timer p) := by
  refine ⟨fun _ => rfl,fun a d => ?_⟩
  unfold timer
  generalize a.bind p = c
  rcases c with _ | ⟨_,_|(_|_)⟩ <;> simp [operation,Step.off,Frame.Simple]

theorem awake {a' : A} (h : p a' ≠ none) : ¬Frame.Sleeps (timer p) := by
  intro hh
  have he := hh (some a') true
  obtain ⟨⟨d,b⟩,hb⟩ := Option.ne_none_iff_exists'.mp h
  simp only [timer,Option.bind_some,hb,Step.off] at he
  rcases b with _|(_|_)
  · contradiction
  · have ht := congrArg (fun v : Bool → Value => (v false).val 0) (Step.start.inj he)
    norm_num [seed,Storage.zero] at ht
  contradiction

theorem col (h : Block (marks p u) k m e) (d : Bool) (n : ℕ) :
    data ((timer p).high n u (fun _ => d) (k+m+1)) = column d n m := by
  suffices ∀ r ≤ m, data ((timer p).high n u (fun _ => d) (k+r+1)) = column d n r from
    this m le_rfl
  intro r hr
  induction r with
  | zero =>
    rw [Nat.add_zero,Program.high,timer,← marks,h.first]
    change data (Step.high n _ (.start (seed d))) = _
    rw [Step.high_start,data_pair]
    exact funext fun i => (start _ _ _).symm
  | succ r ih =>
    rw [← Nat.add_assoc,Program.high,timer,← marks,h.body r hr]
    change data (Step.high n _ (.update scale)) = _
    rw [Step.high_update,data_pair,ih (by omega)]
    exact funext fun i => update _ _ _ _

theorem exact_of (hs : (timer p).Pass n u δ) (hd : 0 < δ) : Exact n (marks p u) := by
  intro k m e h
  apply identifies
  intro d
  have hh := hs (fun _ => d) (k+m+1)
  rw [Program.high,timer,← marks,h.last] at hh
  change Step.high _ _ (.read sum Storage.zero) none ≤ _ at hh
  rw [Step.high_read,col h] at hh
  simp only [pair,Storage.zero,Rat.cast_zero] at hh
  linarith

theorem Exact.slice (hx : Exact n (marks p u)) {s : ℕ}
    (h : ∀ i < s, marks p u (a+i) = w i)
    (hb : Block w k m e) (hk : k+m+1<s) : m=n := by
  apply hx (a+k) m e
  refine ⟨by rw [h _ (by omega),hb.first],fun r hr => ?_,?_⟩
  · rw [add_assoc,Nat.add_assoc a,h _ (by omega),← add_assoc,hb.body _ hr]
  rw [add_assoc,Nat.add_assoc a,h _ (by omega),← add_assoc,hb.last]

end Token

end Attainable
end
