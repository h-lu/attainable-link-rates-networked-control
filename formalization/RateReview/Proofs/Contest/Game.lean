module

public import RateReview.Proofs.Contest.Tree

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Contest
open Effective Grid Relay Reel Script Nat.Partrec


inductive Move
  | work
  | reserve
  | count
  | bit (b : Bool)
  | commit
  | start
  | load
  | watch
  | finish
  deriving Fintype

inductive Tag
  | base
  | plus
  | extra
  | algo
  | nominal
  | finite
  deriving DecidableEq

instance : Fintype Tag := ⟨{.base,.plus,.extra,.algo,.nominal,.finite},by
  intro t; cases t <;> simp⟩

instance : Primcodable Move := finCode Move
instance : Primcodable Tag := finCode Tag

def tag (i : ℕ) : Tag := (Encodable.decode i).getD .base

def number (t : Tag) (n : ℕ) := Nat.pair (Encodable.encode t) n

@[fun_prop] theorem pr_number (t) : Primrec (number t) := by unfold number; fun_prop

def task (t : Tag) : ℕ → Prop :=
  match t with
  | .base => NeverHalts
  | .plus | .extra | .nominal => Second
  | .algo => Third
  | .finite => halts

def stops : Move → Bool
  | .watch | .finish => true
  | _ => false

abbrev Store := ℕ × ℕ × ℕ × List Bool

def allowance (t : Tag) (a : Move) (n m k : ℕ) (l : List Bool) : Prop :=
  match t,a with
  | .base,.work => ¬ done n k
  | .plus,.reserve | .extra,.count => k = 0
  | .plus,.work | .extra,.work => ¬ done (slice n m) k
  | .algo,.bit b => Tree (l ++ [b])
  | .algo,.commit => k = 0 ∨ done (slice n (Nat.pair m (k-1))) l.length
  | .nominal,.work | .nominal,.start => k = 0
  | .nominal,.load => 1 < k
  | .nominal,.watch => k = 1
  | .finite,.work => ¬done n k
  | .finite,.finish => done n k
  | _,_ => False

def update (t : Tag) (a : Move) (n m k : ℕ) (l : List Bool) : Store :=
  match t,a with
  | .nominal,.work | .plus,.reserve | .extra,.count => (n,m+1,k,l)
  | _,.work => (n,m,k+1,l)
  | _,.start => (n,m,slice n m+1,l)
  | _,.load => (n,m,k-1,l)
  | _,.bit b => (n,m,k,l++[b])
  | _,.commit => (n,if k = 0 then l.length else m,k+1,[])
  | _,_ => (n,m,k,l)

def valid (t : Tag) (a : Move) (x : Store) :=
  allowance t a x.1 x.2.1 x.2.2.1 x.2.2.2

def next (t : Tag) (a : Move) (x : Store) :=
  update t a x.1 x.2.1 x.2.2.1 x.2.2.2

theorem pr_valid (t a) : PrimrecPred (valid t a) := by
  unfold valid; cases t <;> cases a <;> simp only [allowance] <;> fun_prop

theorem pr_next (t a) : Primrec (next t a) := by
  unfold next; cases t <;> cases a <;> simp only [update] <;> fun_prop

theorem terminal (t a x) (h : valid t a x) (hs : stops a = true) (b) :
    valid t b (next t a x) ↔ a = b := by
  rcases x with ⟨n,m,k,l⟩
  cases a <;> try contradiction
  all_goals cases t <;> try contradiction
  all_goals cases b <;> simp_all [valid,allowance,next,update,stops]

def test (t : Tag) : Game Move Store where
  start n := (n,0,0,[])
  allow := valid t
  act := next t
  stop := stops
  init := by fun_prop
  test a := (pr_valid t a).computablePred
  step a := (pr_next t a).to_comp
  final := terminal t

def combined : Game Move (Tag × Store) where
  start j := (tag j.unpair.1,(test .base).start j.unpair.2)
  allow a x := valid x.1 a x.2
  act a x := (x.1,next x.1 a x.2)
  stop := stops
  init := by
    change Computable fun j : ℕ => (tag j.unpair.1,j.unpair.2,(0:ℕ),(0:ℕ),([] : List Bool))
    unfold tag; fun_prop
  test a := by
    refine ⟨inferInstance,c_cases (regular Computable.fst) (g := fun t x => decide (valid t a x.2))
      (fun t => ?_)⟩
    exact (pr_valid t a).computablePred.decide.comp .snd
  step a := .pair .fst (c_cases (regular Computable.fst) (g := fun t x => next t a x.2)
    (fun t => (pr_next t a).to_comp.comp .snd))
  final a x := terminal x.1 a x.2

theorem combined_state (t n f i) :
    combined.state (number t n) f i = (t,(test t).state n f i) := by
  induction i with
  | zero =>
    rw [Game.state,Game.state]
    simp [combined,number,Nat.unpair_pair,tag,test]
  | succ i ih => rw [Game.state,ih]; rfl

theorem combined_path (t n f) :
    combined.Path (number t n) f ↔ (test t).Path n f := by
  simp only [Game.Path,combined_state]; rfl

end Contest

end Attainable
end
