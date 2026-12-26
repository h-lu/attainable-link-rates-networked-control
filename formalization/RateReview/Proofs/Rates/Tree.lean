module

public import RateReview.Proofs.Rates.Digits

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

namespace Name
open Necessity

variable {l : List ℕ} {a : ℕ → ℕ} {c : Fraction} {t : ℕ}

abbrev Tree (d : ℕ) := List (Rhythm.Column d) × List ℕ → Prop
variable (T : Tree d) (G : Grant K)

def head (n : ℕ) := n.unpair.1
def checkIndex (n : ℕ) := n.unpair.2.unpair.1
def path (n : ℕ) := n.unpair.2.unpair.2.unpair.2.unpair.1
def license (n : ℕ) := n.unpair.2.unpair.2.unpair.2.unpair.2
def last (l : List ℕ) := l.getD (l.length-1) 0

@[simp] theorem last_eq (a k) : last (initial a (k+1)) = a k := by
  rw [last,length_initial,Nat.add_sub_cancel,getD_initial (Nat.lt_succ_self _)]

def pass (c : Fraction) (t : ℕ) (l : List ℕ) :=
  T ([],[]) ∧ T (l.map (digit d),l.map path) ∧
  Ledger.test (l.map head) (checkIndex (last l)) ∧ G.accept (offer d c t l,license (last l))

theorem c_pass (hT : ComputablePred T) (c t) : ComputablePred (pass T G c t) := by
  have ho : PrimrecPred fun l => Ledger.test (List.map head l) (checkIndex (last l)) := by
    unfold head checkIndex last; fun_prop
  have hh : PrimrecPred fun l => G.accept (offer d c t l,license (last l)) :=
    G.pr.comp (by unfold license last; fun_prop)
  exact conjunction (PR.propConst _).computablePred
    (conjunction (Effective.preimage hT (by unfold path; fun_prop))
      (conjunction ho.computablePred hh.computablePred))

variable {T G}

theorem approved (hu : IsUpperSet K) (ha : pass T G c t l) :
    Ledger.Inside K (point (cost d c t l)) (tolerance (t+l.length)) :=
  ⟨_,interior_subset (G.inside hu ha.2.2.2),fun i => by rw [cost,point_bump]⟩

theorem immune (ha : ∀ k, pass T G c t (initial a (k+1))) : ¬Ledger.Dominated a := by
  apply Ledger.diagonal (y := head ∘ a) _ (fun k => Nat.unpair_left_le _)
  intro k
  have h := (ha k).2.2.1
  rw [map_initial] at h
  exact ⟨_,h⟩

theorem certified (ha : ∀ k, pass T G c t (initial a (k+1))) (n) :
    T (initial (digit d ∘ a) n, initial (path ∘ a) n) := by
  cases n with
  | zero => simpa [initial] using (ha 0).1
  | succ n =>
    have h := (ha n).2.1
    rw [map_initial,map_initial] at h
    exact h

def pack (n m : ℕ) (b : Rhythm.Column d) (z w : ℕ) :=
  Nat.pair n (Nat.pair m (Nat.pair (@Encodable.encode (Rhythm.Column d) (inferInstance : Primcodable (Rhythm.Column d)).toEncodable b) (Nat.pair z w)))

theorem choose (G : Grant K) (t : ℕ) (hx : x ∈ K) (hb : ∀ i, x i ≤ rat c)
    {b : ℕ → Rhythm.Column d} {z : ℕ → ℕ} (hn : BinaryName b x)
    (h : ∀ k, T (initial b k,initial z k)) :
    ∃ a, BinaryName (digit d ∘ a) x ∧ ∀ k, pass T G c t (initial a (k+1)) := by
  obtain ⟨y,hy⟩ := Ledger.diagonal_exists
  choose m hm using hy
  let a (w : ℕ → ℕ) (k : ℕ) := pack (y k) (m (k+1)) (b k) (z k) (w k)
  have hd (w) : digit d ∘ a w = b := by
    funext k; simp only [a,pack,digit,Nat.unpair_pair,Function.comp_apply]
    exact License.decode_encode (blank d) (b k)
  let r := fun _ : ℕ => 0
  have hg (k : ℕ) : ∃ w, G.accept (offer d c t (initial (a r) (k+1)),w) := by
    apply G.complete hx
    intro i
    have hh := (sub_bounds (a := a r) (d := d) (x := x) (by rwa [hd]) (k+1) c i).1
    rw [min_eq_left (hb i)] at hh
    rw [offer,point_bump]
    exact hh.trans_lt (lt_add_of_pos_right _ (tolerance_pos _))
  choose w hw using hg
  refine ⟨a w,by rwa [hd],fun k => ⟨?_,?_,?_,?_⟩⟩
  · simpa [initial] using h 0
  · rw [map_initial,map_initial]
    change T (initial (digit d ∘ a w) _,_)
    rw [hd]
    simpa [a,pack,path,Nat.unpair_pair] using h (k+1)
  · rw [map_initial,last_eq]
    simpa [a,head,pack,checkIndex,Nat.unpair_pair] using hm (k+1)
  · have hu : sub d c (initial (a w) (k+1)) = sub d c (initial (a r) (k+1)) := by
      funext i
      unfold sub
      rw [map_initial,map_initial]
      rw [show (fun i => digit d (a w i)) = (fun i => digit d (a r i)) from
          (hd w).trans (hd r).symm]
    rw [offer,hu]
    simpa [offer,a,pack,license,Nat.unpair_pair] using hw k

end Name

end Rates

end Attainable
end
