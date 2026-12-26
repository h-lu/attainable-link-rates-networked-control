module

public import RateReview.Proofs.Single.Round

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score


open Cell

structure Link (g : Net) where
  e : Fin g.links.length
  valid : GraphOK g
  only : ∀ i : Fin g.links.length, g.links.get i = g.links.get e → i = e

variable {I A : Type} [Fintype I] {g : Net} (D : Machine I A (1/4)) (B : Body I) (L : Link g)

def Link.src : Site g := ⟨(g.links.get L.e).1,(L.valid _ (List.get_mem _ _)).1⟩
def Link.dst : Site g := ⟨(g.links.get L.e).2,(L.valid _ (List.get_mem _ _)).2⟩

/-- None finishes. Some none initializes, some (some a) applies a transition. -/
abbrev Mode (A : Type) := Option (Option A)
abbrev Cmd (A : Type) := Mode A × Bool

def report (a : ℝ) := if 0 ≤ a then 1 else 0

def sensor (v : Site g) (k : ℕ) (x : Space I) :=
  if v = L.src then k = report (x fresh) else k = 0

def home : Cell I → Site g
  | .quote => L.dst
  | _ => L.src

def storeRule (n : ℕ) (y : I → ℝ) (i : I) : Mode A → ℝ
  | none => -2
  | some none => D.column n [] i - 1
  | some (some a) => dot (D.M (some a) i) y - 1

def rule (i : Cell I) (u : Cmd A) (n : ℕ) (x : Space I) : ℝ :=
  match i with
  | .fresh => 0
  | .raw => if u.1 = none then 0 else 10 * x fresh
  | .quote => sign u.2 * 1000
  | .mark => if u.1 = none then 10 + dot D.minus (payload x) else 0
  | .store j => storeRule D n (payload x) j u.1

def plan : Plan g (Cell I) (Cmd A) where
  home := home L
  K := 2
  sense v k _ x := sensor L v k x
  rule := rule D
  inside _ := B.ok

theorem sensor_test (v : Site g) (k : ℕ) (m : ℕ) (args : Space I → List ℝ)
    (hr : Reads (plan D B L) v m args) :
    Test m args fun _ x => sensor L v k x := by
  unfold sensor
  by_cases hv : v = L.src
  · simp only [hv,ite_true]
    have h := hr fresh hv.symm
    refine (((test_const (k = 1)).and h.nonneg).or
      ((test_const (k = 0)).and (h.lt expr_zero))).iff fun n x => ?_
    dsimp only [report]
    split <;> grind
  · simp only [ite_eq_right hv]
    exact test_const _

theorem dot_expr {m : ℕ} {args : Space I → List ℝ} (w : I → ℚ)
    (hr : Reads (plan D B L) L.src m args) :
    Expr m args fun _ x => dot w (payload x) := by
  unfold dot
  apply expr_total
  intro i
  exact (rational (w i)).mul (hr (store i) rfl)

theorem expr_nat {X : Type} {k : ℕ} {args : X → List ℝ} (a : ℕ) :
    Expr k args (fun _ _ => (a:ℝ)) := (rational (a:ℚ)).eq fun _ _ => by norm_cast

theorem rule_poly (i : Cell I) (u : Cmd A) (m : ℕ) (args : Space I → List ℝ)
    (hr : Reads (plan D B L) (home L i) m args) : Expr m args (rule D i u) := by
  cases i with
  | fresh => exact expr_zero
  | raw =>
    by_cases hu : u.1 = none
    · exact expr_zero.eq fun n x => by simp [rule,hu]
    · exact ((expr_nat 10).mul (hr fresh rfl)).eq fun n x => by simp [rule,hu]
  | quote =>
    exact (integer (if u.2 then 1000 else -1000)).eq fun n x => by
      simp only [rule,sign]; split <;> norm_num
  | mark =>
    by_cases hu : u.1 = none
    · exact ((expr_nat 10).add (dot_expr D B L D.minus hr)).eq fun n x => by simp [rule,hu]
    · exact expr_zero.eq fun n x => by simp [rule,hu]
  | store i =>
    rcases u with ⟨_|_|a,z⟩
    · exact (integer (-2)).eq fun n x => by norm_num [rule,storeRule]
    · exact ((D.initial_coded i).expr.sub expr_one).eq fun n x =>
        by simp [rule,storeRule,Machine.column_nil]
    · exact (dot_expr D B L (D.M (some a) i) hr).sub expr_one

theorem ready : Ready (plan D B L) where
  graph := L.valid
  observe v n x := by
    by_cases hv : v = L.src
    · exact ⟨report (x fresh),by change report _ < 2; unfold report; split <;> norm_num,
        by simp [plan,sensor,hv]⟩
    · exact ⟨0,by exact Nat.zero_lt_succ _,by simp [plan,sensor,hv]⟩
  sensor v k _ := sensor_test D B L v k
  poly := rule_poly D B L
  goal := B.formula
  point _ := ⟨_,B.start false⟩
  compact _ := B.closed

end Single

end Attainable
end
