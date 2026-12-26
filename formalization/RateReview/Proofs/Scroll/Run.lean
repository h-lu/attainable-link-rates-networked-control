module

public import RateReview.Proofs.Scroll.Plan

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Scroll
open Effective Grid Relay Reel Script

variable {Y : Type} [Primcodable Y] [Fintype Y]

open Book


structure Run (R : Plan Y) (b : ℕ → Event (Key Y)) where
  j : ℕ
  f : ℕ → Key Y
  p : ℕ → ℕ
  a : ℕ → ℕ
  c : ℕ → ℕ
  E : ℕ → Prop
  time : Timing b (2*j) f p
  path : R.book.game.Path j f
  tale : R.book.Tale j f a c E

namespace Run
variable {R : Plan Y} {b : ℕ → Event (Key Y)} (W : Run R b) {i k t : ℕ}

abbrev x (k) := note W.j W.a k
abbrev base (k) := opening W.c W.a k
def write (k) := W.base k + (R.prelude (W.x k)).length
def change (k) := W.base k + R.pos (W.x k)
def first (k) := W.p (W.change k)+1
def prior (k i) := W.p (W.base k+i)

theorem printed (hk : W.E k) (hi : i < (R.line (W.x k)).length) :
    W.f (W.base k+i) = press (R.line (W.x k))[i] :=
  W.tale.printed k hk i hi

theorem head (hk : W.E k) (hi : i < (R.prelude (W.x k)).length) :
    W.f (W.base k+i) = press (Start (R.prelude (W.x k))[i]) := by
  rw [W.printed hk (by rw [Plan.length_line,Plan.pos]; omega),R.at_setup _ hi]

theorem draw (hk : W.E k) (hi : i < (R.strip (W.x k)).reverse.length) :
    W.f (W.write k+i) = press (Draw (R.strip (W.x k)).reverse[i]) := by
  rw [write,Nat.add_assoc,W.printed hk (by rw [List.length_reverse] at hi; rw [Plan.length_line,Plan.pos]; omega),R.at_write _ hi]

theorem flip (hk : W.E k) :
    W.f (W.change k) = press (Flip (R.arm (W.x k))) := by
  rw [change,W.printed hk (R.pos_lt _),R.at_flip]

theorem rest (hk : W.E k) (hl : W.change k < i) (hu : i < W.c (k+1)) :
    W.f i = press Rest := by
  rw [W.tale.next] at hu
  change i < W.base k + (R.line (W.x k)).length at hu
  rw [change] at hl
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show W.base k ≤ i by omega)
  rw [W.printed hk (by omega),R.at_rest _ _ (by omega)]

theorem next (k) : W.c (k+1) = W.change k+1+R.hold (W.x k) := by
  rw [W.tale.next]
  change W.base k + (R.line (W.x k)).length = _
  rw [Plan.length_line,change]; omega

theorem starts (k) : W.c k < W.base k := by unfold base opening; omega

theorem before (hi : i < k) : W.change i < W.base k :=
  W.tale.sorted (R.pos_lt (W.x i)) hi

theorem strict : StrictMono W.change :=
  fun _ _ h => (W.before h).trans_le (Nat.le_add_right ..)

theorem increasing : StrictMono W.first :=
  fun _ _ h => Nat.succ_lt_succ (W.time.strict (W.strict h))

theorem wait (hi : i < k) :
    W.first i + R.hold (W.x i) ≤ W.first k := by
  have hh := W.tale.strict.monotone hi
  rw [W.next] at hh
  have he := W.time.strict.monotone (show R.hold (W.x i)+W.change i ≤ W.change k by
    have := W.starts k
    unfold change at *
    omega)
  have hx := W.time.strict.add_le_nat (R.hold (W.x i)) (W.change i)
  unfold first; omega

theorem in_order (hi : i < k) : W.first i ≤ W.p (W.base k) :=
  W.time.strict (W.before hi)

theorem bound (k) : W.a k < W.first k := by
  have hl : W.change k ≤ W.p (W.change k) := W.time.strict.id_le _
  unfold first change base opening at *; omega

end Run

end Scroll

end Attainable
end
