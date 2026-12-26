module

public import RateReview.Proofs.Speed.Notation

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

open Turing TM2

namespace Device
variable (D : Device)

inductive Phase
  | measure
  | prepare
  | drive (x : D.Face)
  | bottom
  | top
  | tally
  deriving Fintype

structure Frame where
  p : D.Phase
  n : ℕ
  a : ℕ
  b : ℕ
  tape : List Letter
  main : D.S
  temp : D.S

inductive Action
  | more
  | layout
  | letter (x : Letter)
  | start
  | write (y : D.Face) (v : D.Row)
  | apply (x : D.Tile)
  | read
  | denominator (b : Bool)
  | next
  | numerator (b : Bool)
  | close (b sign : Bool)
  | tally
  deriving Fintype

def blank : D.S := fun _ => []

def initial (n : ℕ) : D.Frame := ⟨.measure,n,0,0,[],D.blank,D.blank⟩

def put (t : D.Row) (z : D.S) : D.S :=
  fun k => (t k).elim (z k) (fun a => a::z k)

def extend (a : Letter) (z : D.S) : D.S :=
  Function.update z D.T.k₀ (D.input.symm a :: z D.T.k₀)

theorem extend_input (a l) : D.extend a (D.insert l) = D.insert (a::l) := by
  simp [extend,insert]

def load (x : D.Frame) := { x with n := x.n+1 }

def tick : D.Action → D.Frame → D.Frame
  | .more,x => {x with a := x.a+1,main := D.extend none x.main}
  | .layout,x => {x with p := .prepare}
  | .letter a,x => {x with tape := a::x.tape,main := D.extend a x.main}
  | .start,x => {x with p := .drive D.origin}
  | .write _ v,x => {x with temp := D.put v x.temp}
  | .apply w,x => {x with p := .drive (D.face (D.after w)), main := concat (D.after w).stk x.temp,temp := D.blank}
  | .read,x => {x with p := .bottom,b := 1,tape := [none]}
  | .denominator a,x => {x with b := x.b+1,tape := some a::x.tape}
  | .next,x => {x with p := .top,tape := none::x.tape}
  | .numerator a,x => {x with a := x.a+1,tape := some a::x.tape}
  | .close a s,x => {x with p := .tally,a := x.a+1,tape := some s::some a::x.tape}
  | .tally,x => {x with b := x.b+1}

def allow : D.Action → D.Frame → Prop
  | .more,x | .layout,x => x.p = .measure
  | .letter _,x => x.p = .prepare
  | .start,x => x.p = .prepare ∧ D.code x.tape = x.n
  | .write y _,x => x.p = .drive y
  | .apply w,x => x.p = .drive (D.src w) ∧ D.active w x.main x.temp
  | .read,x => x.p = .drive D.stop
  | .denominator _,x | .next,x => x.p = .bottom
  | .numerator _,x | .close _ _,x => x.p = .top
  | .tally,x => x.p = .tally

def done (x : D.Frame) := x.p = .tally ∧ x.a = x.b ∧ x.main D.T.k₁ = x.tape.map D.output.symm

abbrev Index := Option (D.Phase ⊕ Fin 4 ⊕ Bool × D.T.K)

def feature (x : D.Frame) : D.Index → ℤ
  | none => 1
  | some (.inl p) => if x.p = p then 1 else 0
  | some (.inr (.inl i)) => ![x.n,x.a,x.b,D.code x.tape] i
  | some (.inr (.inr (false,k))) => serial (x.main k)
  | some (.inr (.inr (true,k))) => serial (x.temp k)

end Device

end Speed

end Attainable
end
