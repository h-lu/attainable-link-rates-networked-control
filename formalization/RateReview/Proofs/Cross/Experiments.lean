module

public import RateReview.Proofs.Cross.Active

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

variable {d : ℕ} {u : ℕ → Bill}

variable [Nonempty U] {W : Channel g Bool U 2 p}
    {tag : U → Pulse} {read : U → Bool}

variable {V : Type}

variable [Fintype A] {L : MovesAt g E A}

variable {v : Token.Trace}

variable [Nonempty A] {W' : Channel g Bool (Label E A) 2 p}

def encode (x : Bits) (t : ℕ) :=
  if t=0 then true else if t%4=1 then x (t/4) else false

def trial (g : Net) (d : ℕ) (x : Trial) := vary d (fun b => encode (x b)) g

theorem silent (g d x) : Before d (trial g d x) := varied d _ g

theorem choose_zero (F : Pair g) (d x l) : Active F (trial g d x) d 0 l := by
  intro b
  constructor
  · simp [start,atRow,raw,trial,vary,encode]
  intro i hi
  simp only [start,atRow,raw,trial,vary,encode]
  simp [Nat.mul_mod_left]

theorem query_eq (F : Pair g) (d x b) : query F (trial g d x) d 0 b = x b := by
  funext i
  simp only [query,mark,point,atRow,raw,trial,vary,encode]
  simp [Nat.add_assoc,show (i*4+1)%4=1 by omega,show (i*4+1)/4=i by omega]

theorem agree {x y : Trial} (g₀ : Pair g) (h : x b = y b) (d t) :
    Agree g₀ b (trial g d x) (trial g d y) t := by
  intro i hi
  simp [trial,vary,raw,h]

abbrev actions (W : Channel g Bool (Label E A) 2 p) (s : Protocol p) (d : ℕ) (x : Trial) :=
  W.moves s (trial g d x)

def response (F : Pair g) (W : Channel g Bool (Label E A) 2 p) (s : Protocol p) (d : ℕ)
    (x : Trial) (b : Bool) (i : ℕ) := report F (actions W s d x) d b i

def reference (F : Pair g) (W : Channel g Bool (Label E A) 2 p) (s : Protocol p) (d : ℕ)
    (i : ℕ) := (response F W s d (fun _ _ => false) false i).cmd

def cell (F : Pair g) (W : Channel g Bool (Label E A) 2 p) (s : Protocol p) (d : ℕ)
    (b : Bool) (x : Bits) (i : ℕ) := (response F W s d (fun _ => x) b i).cell

abbrev line (F : Pair g) (W : Channel g Bool (Label E A) 2 p) (s : Protocol p) :=
  base F W s Label.time

def Success (F : Pair g) (W : Channel g Bool (Label E A) 2 p) (s : Protocol p)
    (D : Law S A E) (out : A → Token.Symbol) :=
  ∀ r, Written F D out r (W.moves s r)

structure Sample (F : Pair g) (W : Channel g Bool (Label E A) 2 p) (s : Protocol p)
    (D : Law S A E) (out : A → Token.Symbol) (d N : ℕ) : Prop where
  ok : Success F W s D out
  reports : Reports F W s Label.time Label.bit
  frames : Rows (line F W s) d N
  cheap : ∀ t, d ≤ t → t < d+4*N → Cheap F W s (line F W s) t

theorem Success.reports (h : Success F W' s D out) (hl : Legal p s) :
    Reports F W' s Label.time Label.bit :=
  ⟨hl,fun r t _ => synchronized (h r) t _,
    fun r => ((verified (synchronized (h r))).mp (h r)).1,
    fun r => ((verified (synchronized (h r))).mp (h r)).2.1⟩

end Cross

end Attainable
end
