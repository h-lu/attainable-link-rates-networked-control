module

public import RateReview.Proofs.Schedule.Periodic

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Schedule
open Effective Automata


/-- The first instruction leads from the extra root B.1 to the unique start.
Only subsequent instructions are projected to costed graph arcs. -/
abbrev Arrow := ℕ × ℕ × Card
abbrev Bank := ℕ × ℕ × Card × List Arrow
def steps (B : Bank) := (B.1,B.2.1,B.2.2.1) :: B.2.2.2
def proper (B : Bank) :=
  B.2.1 < B.1 ∧ ∀ a ∈ B.2.2.2, a.1 < B.1 ∧ a.2.1 < B.1

def Route (B : Bank) (P : Program) (m q : ℕ) :=
  ∃ v : ℕ → ℕ, v 0 = B.1 ∧ v m = q ∧ ∀ i < m, (v i,v (i+1),P i) ∈ steps B

def Checked (p : Plant) (d : ℕ) (B : Bank) (r : ℝ) (n : ℕ) : Prop :=
  ∀ m ≤ n, ∀ P q, Route B P m q → SafeThrough p (play p d P) r m

def Sound (p : Plant) (d : ℕ) (B : Bank) (r : ℝ) := ∀ n, Checked p d B r n

def capacity (p : Plant) (d : ℕ) (B : Bank) :=
  (B.1+1) * ((d+1)^p.links.length * (d+1)^p.nodes.length)

def stage (B : Bank) (z : ℕ × List Card × List ℕ) :=
  z.2.2.getD 0 0 = B.1 ∧ ∀ i < z.1, ∃ a ∈ steps B,
    a = (z.2.2.getD i 0,z.2.2.getD (i+1) 0,load z.2.1 i)

def entry (t : Plant × ℕ × List Card × ℕ) :=
  driver t.1 t.2.1 (load t.2.2.1) t.2.2.2

@[fun_prop] theorem pr_entry : Primrec entry := pr_driver

def audit (p : Plant) (z : ℕ × Bank × Fraction × ℕ) :=
  ∀ m < z.2.2.2+1, ∀ l ∈ words ((steps z.2.1).map fun a => a.2.2) m,
    ∀ v ∈ words (List.range (z.2.1.1+1)) (m+1), ¬stage z.2.1 (m,l,v) ∨
      safeAtBound (p,initial (fun i => entry (p,z.1,l,i)) (limit p m),m,z.2.2.1)

@[fun_prop] theorem pr_steps : Primrec steps := by unfold steps; fun_prop
@[fun_prop] theorem pr_proper : PrimrecPred proper := by unfold proper; fun_prop
@[fun_prop] theorem pr_capacity :
    Primrec (fun t : Plant × ℕ × Bank => capacity t.1 t.2.1 t.2.2) := by
  unfold capacity; fun_prop
@[fun_prop] theorem pr_stage :
    PrimrecPred (fun t : Bank × ℕ × List Card × List ℕ => stage t.1 t.2) := by
  unfold stage; fun_prop

@[fun_prop] theorem pr_audit :
    PrimrecPred (fun t : Plant × ℕ × Bank × Fraction × ℕ => audit t.1 t.2) := by
  unfold audit; fun_prop

variable {p : Plant} {d : ℕ} {B : Bank} {P Q : Program} {m q t n : ℕ}

theorem proper.bound (h : proper B) (a : Arrow) (ha : a ∈ steps B) :
    a.1 ≤ B.1 ∧ a.2.1 < B.1 := by
  rcases List.mem_cons.mp ha with rfl | h'
  · exact ⟨le_rfl,h.1⟩
  exact ⟨(h.2 _ h').1.le,(h.2 _ h').2⟩

theorem root (B : Bank) (P : Program) : Route B P 0 B.1 :=
  ⟨fun _ => B.1,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Route.snoc (h : Route B P m q) (he : ∀ i < m, Q i = P i)
    (ha : (q,t,Q m) ∈ steps B) : Route B Q (m+1) t := by
  obtain ⟨v,h0,hm,hv⟩ := h
  let w (i : ℕ) := if i = m+1 then t else v i
  have hw (i) (hi : i ≤ m) : w i = v i := ite_eq_right (by omega)
  refine ⟨w,by rw [hw _ (Nat.zero_le _),h0],ite_eq_left rfl,fun i hi => ?_⟩
  rw [hw i (by omega)]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
  · rw [hw _ h,he _ h]
    exact hv i h
  · rw [hm,show w (i+1) = t from ite_eq_left rfl]
    exact ha

theorem Route.prefix (h : Route B P m q) (hn : n ≤ m) : ∃ v, Route B P n v := by
  obtain ⟨v,h0,_,hv⟩ := h
  exact ⟨v n,v,h0,rfl,fun i hi => hv i (hi.trans_le hn)⟩

theorem command_eq {y z : Reports p} (he : ∀ i ≤ t, P i = Q i)
    (hy : ∀ i ≤ t, y i = z i) :
    commands p (play p d P) y t = commands p (play p d Q) z t :=
  (step_eq (state_congr (fun i hi => he i hi.le) (fun i hi => hy i hi.le))
    (he _ le_rfl) (hy _ le_rfl)).1

theorem safe_congr {r : ℝ} (he : ∀ i < m, P i = Q i)
    (hs : SafeThrough p (play p d P) r m) : SafeThrough p (play p d Q) r m := by
  intro x y h0 hrun
  apply hs x y h0
  intro t ht
  rw [command_eq (Q := Q) (z := y) (fun i hi => he i (hi.trans_lt ht)) (fun _ _ => rfl)]
  exact hrun t ht

theorem audit_iff (hp : Valid p) (hB : proper B) (r : Fraction) :
    audit p (d,B,r,n) ↔ Checked p d B (rat r) n := by
  dsimp only [audit]
  constructor
  · intro h m hm P q hq
    obtain ⟨v,h0,hq,hv⟩ := hq
    have hl : initial P m ∈ words ((steps B).map fun a => a.2.2) m :=
      mem_words_initial fun i hi => List.mem_map.mpr ⟨_,hv i hi,rfl⟩
    have hw : initial v (m+1) ∈ words (List.range (B.1+1)) (m+1) := by
      apply mem_words_initial
      intro i hi
      rw [List.mem_range]
      cases i with
      | zero => rw [h0]; omega
      | succ i => exact Nat.lt_succ_of_lt (hB.bound _ (hv i (by omega))).2
    have hstage : stage B (m,initial P m,initial v (m+1)) := by
      refine ⟨(getD_initial (Nat.succ_pos _) _).trans h0,fun i hi => ⟨_,hv i hi,?_⟩⟩
      change i < m at hi
      dsimp only [load]
      rw [getD_initial (by omega : i < m+1),getD_initial (by omega : i+1 < m+1),getD_initial hi]
    have ha := (h m (by omega) _ hl _ hw).resolve_left (not_not.mpr hstage)
    have hs := ((agree_initial p m (driver p d (load (initial P m)))).safe hp (rat r)).mp ha
    exact safe_congr (P := load (initial P m)) (fun i hi => getD_initial hi _) hs
  · intro h m hm l _ v _
    apply or_iff_not_imp_left.mpr
    intro h'
    obtain ⟨h0,hs⟩ := not_not.mp h'
    have hr : Route B (load l) m (v.getD m 0) := by
      refine ⟨table v,h0,rfl,fun i hi => ?_⟩
      obtain ⟨a,ha,rfl⟩ := hs i hi
      exact ha
    exact ((agree_initial p m (driver p d (load l))).safe hp (rat r)).mpr
      (h m (by omega) _ _ hr)

end Schedule

end Attainable
end
