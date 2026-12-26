module

public import RateReview.Proofs.Signal.Monitor

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Signal
open Design Effective Geometry


open Label
variable {g : Net} {U K : Type} [Fintype K]

structure System (g : Net) (U K : Type) [Fintype K] where
  D : Monitor g U K
  B : Bank U
  control : Site g
  tune : Tune D.Q K
  H : ℕ
  large : 100 * (g.count + 1) ≤ H
  acc : 2 ≤ H*tune.tol

theorem system_exists (D : Monitor g U K) (B : Bank U) (v : Site g) :
    ∃ S : System g U K, S.D = D ∧ S.B = B ∧ S.control = v := by
  obtain ⟨t⟩ := tune_exists D.Q K
  obtain ⟨m,hm⟩ := exists_nat_gt (2/t.tol)
  refine ⟨⟨D,B,v,t,max (100*(g.count+1)) m,le_max_left _ _,?_⟩,rfl,rfl,rfl⟩
  exact (div_le_iff₀ t.pos).mp (hm.le.trans (Nat.cast_le.mpr (le_max_right _ _)))

namespace System

variable (S : System g U K)

abbrev Raw := (Site g × Option K) ⊕ S.B.E
abbrev Memory := Site g × S.D.Layer × S.D.Q

abbrev layout : Layout where
  F := S.Raw
  M := S.Memory
  J := S.D.J
  V := Site g
  Y := S.B.Y
  inh := ⟨S.control⟩
  H := S.H
  large := by simpa [Site] using S.large

abbrev R := radius S.layout
abbrev State := Space S.layout
abbrev Index := Label S.layout

def input (v : Site g) (i : K) : S.Index := fresh (Sum.inl (v,some i))
def enable (v : Site g) : S.Index := fresh (Sum.inl (v,none))
def hidden (i : S.B.E) : S.Index := fresh (Sum.inr i)
def cell (v : Site g) (l : S.D.Layer) (q : S.D.Q) : S.Index := mem (v,l,q)
def flag (j : S.D.J) (v : Site g) : S.Index := gate j v
def payload (i : Option S.B.Y) : S.Index := i.elim score (fun k => store k)

def home : S.Index → Site g
  | fresh (.inl (v,_)) => v
  | fresh (.inr _) => S.control
  | mem (v,_) => v
  | gate _ v => v
  | aux _ => S.control
  | store _ => S.control
  | score => S.control

def prior (x : S.State) (v : Site g) (a : U) (l : S.D.Layer) (q : S.D.Q) : ℝ :=
  match S.D.source v a l with
  | none => if S.D.init v = q then 1 else 0
  | some i => 1 + x (S.cell v i q) / S.H

def value (x : S.State) (v : Site g) (a : U) (l : S.D.Layer)
    (P : S.D.Q → Letter K → Prop) :=
  weigh S.R (x (S.enable v)) true *
    S.tune.detect S.R (fun i => x (S.input v i)) (S.prior x v a l) P

def localMem (x : S.State) (v : Site g) (a : U) (l : S.D.Layer) (q : S.D.Q) :=
  S.H * S.value x v a l (fun p b => S.D.step v a p b = q) - S.H

def event (x : S.State) (v : Site g) (a : U) (j : S.D.J) :=
  (S.H+10:ℝ) * S.value x v a S.D.top (S.D.bad j v a) - S.H

def work (i : Option S.B.Y) (a : U) (n : ℕ) (x : S.State) :=
  S.B.transform i a n (fun i => x (S.hidden i)) (fun i => x (S.payload i))

def rule : S.Index → U → ℕ → S.State → ℝ
  | fresh _ => fun _ _ _ => 0
  | mem (v,l,q) => fun a _ x => S.localMem x v a l q
  | gate j v => fun a _ x => S.event x v a j
  | aux _ => fun _ _ _ => 0
  | store i => S.work (some i)
  | score => S.work none

def plan (b : Body S.layout) : Plan g S.Index U where
  home := S.home
  K := Size (Letter K)
  sense := fun v y _ x => ∀ i, ReadsBit (x (S.input v i)) (action (Letter K) y i)
  rule := S.rule
  inside := fun _ => b

theorem H_ge : (100 : ℝ) ≤ S.H := Geometry.H_ge S.layout
theorem H_pos : 0 < (S.H:ℝ) := by linarith [S.H_ge]
theorem R_ge : (4 : ℝ) ≤ S.R := radius_ge S.layout

end System

end Signal

end Attainable
end
