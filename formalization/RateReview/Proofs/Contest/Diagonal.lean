module

public import RateReview.Proofs.Contest.Game

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Contest
open Effective Grid Relay Reel Script Nat.Partrec

variable {n m k t : ℕ} {u : ℕ → Move}


def bitOf : Move → Bool
  | .bit b => b
  | _ => false

theorem selection (h : (test .algo).Path n u) (hc : Regular u)
    (hi : (test .algo).state n u t = (n,m,k,[])) :
    ∃ j, (test .algo).state n u j = (n,if k = 0 then j-t-1 else m,k+1,[]) ∧
      (k = 0 ∨ halts (slice n (Nat.pair m (k-1)))) := by
  let b (i) := bitOf (u (t+i))
  have hb : Computable b :=
    (hc.comp (by fun_prop : Computable fun i => t+i)).read bitOf
  have hs (i) (h' : ∀ j < i, u (t+j) ≠ .commit) :
      (test .algo).state n u (t+i) = (n,m,k,initial b i) ∧ Tree (initial b i) := by
    induction i with
    | zero => exact ⟨hi,by simp [Tree]⟩
    | succ i ih =>
      obtain ⟨hp,_⟩ := ih (fun j hj => h' j (by omega))
      have hv : valid .algo (u (t+i)) ((test .algo).state n u (t+i)) := h _
      rw [hp] at hv
      have hne := h' i (by omega)
      have he : u (t+i) = .bit (b i) := by
        unfold b
        revert hv hne
        cases u (t+i) <;> simp [allowance,valid,bitOf]
      rw [he] at hv
      rw [initial_succ]
      refine ⟨?_,hv⟩
      rw [← Nat.add_assoc,Game.state,hp,he]
      rfl
  have hh : ∃ i, u (t+i) = .commit := by
    by_contra! hn
    exact escape hb (fun i => (hs (i+1) (fun j _ => hn j)).2)
  let i := Nat.find hh
  have he : u (t+i) = .commit := Nat.find_spec hh
  have hp := (hs i (fun j hj => Nat.find_min hh hj)).1
  have hv : valid .algo (u (t+i)) ((test .algo).state n u (t+i)) := h _
  rw [hp,he] at hv
  refine ⟨t+i+1,?_,?_⟩
  · rw [Game.state,he,hp,show t+i+1-t-1 = i by omega]
    simp [test,next,update]
  · exact hv.imp_right fun h => (halts_iff _).mpr ⟨_,h⟩

theorem extracts (h : (test .algo).Path n u) (hc : Regular u) : Third n := by
  obtain ⟨j,hj,_⟩ := selection (t := 0) (m := 0) (k := 0) h hc rfl
  let M := j-0-1
  have hh (k) : ∃ i, (test .algo).state n u i = (n,M,k+1,[]) := by
    induction k with
    | zero => exact ⟨j,hj⟩
    | succ k ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨p,hp,_⟩ := selection h hc hi
      exact ⟨p,hp⟩
  refine ⟨M,fun k => ?_⟩
  obtain ⟨i,hi⟩ := hh k
  exact (selection h hc hi).choose_spec.2.resolve_left (Nat.succ_ne_zero _)

end Contest

end Attainable
end
