module

public import RateReview.Proofs.Fan.Privacy

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Fan
open Effective Grid Wire Design Signal Storage Library Probe Guard Branch

variable {g : Net} {p : Plant} {e o : Link g} {s : Protocol p} {t i k N : ℕ}

structure Fork (g : Net) where
  hg : GraphOK g
  unique : ∀ e, Wire.Unique g e
  a : Link g
  b : Link g
  same : src hg b = src hg a
  diff : dst hg b ≠ dst hg a
  priv : Source g (src hg a)

namespace Fork
variable (F : Fork g)

abbrev key := src F.hg F.a
abbrev left := dst F.hg F.a
abbrev right := dst F.hg F.b

end Fork

structure Load (F : Fork g) (A : Type) where
  size : Call A → Link g → ℕ
  bounds : ∀ z e, 1 ≤ size z e ∧ size z e ≤ 2
  full : ∀ z e, e = F.a ∨ e = F.b → size z e = 2

def reportBit (m : ℕ) (b : Bool) := decide (m=2) && b

def amount (m : ℕ) (b : Bool) := if reportBit m b then 2 else 1

theorem bounds (m b) (h : 1 ≤ m) :
    1 ≤ amount m b ∧ amount m b ≤ m := by
  unfold amount; split
  · next ha =>
    simp only [reportBit,Bool.and_eq_true,decide_eq_true_eq] at ha
    omega
  exact ⟨le_rfl,h⟩

variable {S A : Type} {E : Screen S} {F : Fork g} {L : Load F A} {D : Law S A E}
  {r : Inputs g (Link g)} {u : Moves g (U g A E 2)} {f : ℕ → A} [Fintype A]


abbrev Hist (g : Net) (A : Type) (E : Screen S) := Option (U g A E 2) × Probe.Pair

def flag (a : U g A E 2) (e : Link g) := decide ((a.mail e).val = 2)

def Reports (L : Load F A) (r : Site g → Letter (Link g)) (x : Actions g A E 2) :=
  ∀ e, flag (x (dst F.hg e)) e = reportBit (L.size (x F.key).z e) (r (src F.hg e) e)

def step (F : Fork g) (a : U g A E 2) (q : Hist g A E) (r : Letter (Link g)) : Hist g A E :=
  (some a,if a.z.1 = none then label 0 0 0 else q.2.step (r F.a) (r F.b))

def past (F : Fork g) (x : Actions g A E 2) :=
  (x F.key).z.1.map (fun a => (a,(x F.left).cell))

def watch (L : Load F A) (D : Law S A E) :
    Check g (Link g) (U g A E 2) (Hist g A E) where
  init _ := (none,label 0 0 0)
  clear _ a := decide (a.z.1 = none)
  step _ := step F
  depth := none
  accept y :=
    let x := fun v => (y v).1
    Reports L (fun v => (y v).2.2) x ∧
    ∀ a, (x F.key).z.1 = some a → ∃ z : Actions g A E 2,
      (∀ v, (y v).2.1.1 = some (z v)) ∧
      Rule D a (past F z) ((y F.key).2.1.2.step ((y F.key).2.2 F.a) ((y F.key).2.2 F.b))
        (x F.left).cell (x F.right).cell.here

abbrev record (L : Load F A) (D : Law S A E) r u t :=
  (watch L D).record r u t

def memory (L : Load F A) (D : Law S A E) (r u t) :=
  ((watch L D).watch.trace r u t F.key (watch L D).watch.top).2

theorem after (t v) (hn : (u t v).z.1 ≠ none) :
    (record L D r u t v).2.1 = (watch L D).watch.trace r u t v (watch L D).watch.top :=
  (watch L D).watch.prior_loop rfl (decide_eq_false hn) _ _

theorem previous (t v) (hn : (u (t+1) v).z.1 ≠ none) :
    (record L D r u (t+1) v).2.1.1 = some (u t v) := by
  rw [after _ _ hn]; rfl

theorem reset (h : (u k F.key).z.1 = none) : memory L D r u (k+1) = label 0 0 0 := by
  simp only [memory,Monitor.trace,watch,Check.watch,step,ite_eq_left h]

theorem advance (t) (hn : (u t F.key).z.1 ≠ none) :
    memory L D r u (t+1) = (memory L D r u t).step (r t F.key F.a) (r t F.key F.b) := by
  change (step F (u t F.key) (record L D r u t F.key).2.1 (r t F.key)).2 = _
  rw [after _ _ hn]
  simp only [step,ite_eq_right hn]; rfl

end Fan

end Attainable
end
