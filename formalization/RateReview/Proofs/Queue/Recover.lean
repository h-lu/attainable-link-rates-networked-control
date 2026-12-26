module

public import RateReview.Proofs.Queue.Limit

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Queue
open Effective Grid Relay Token

variable {i j k l m n a b t h q r N : ℕ} {x y : Symbol}
    {T : ℕ × List ℕ → Prop} {X : Kind} {w v : Trace}

variable {p : ℕ → ℕ} {e : ℕ → Event Symbol}

variable {M : Mission Symbol} (D : M.Solver)

open Rhythm
variable {B : Amount} {S A : Type} {E : Screen S} {R : Law S A E}
    {out : A → Symbol} {u : ℕ → Option A} {f : ℕ → A}

theorem segments (h₀ : u 0 = none) (hc : Cap (bill (marks out u)) half B) (N : ℕ) :
    ∃ k f, Branch.Segment u k N f := by
  obtain ⟨a,ha⟩ := intervals (spare hc) (N+1)
  have hn (j) (hj : j < N+1) : u (a+j) ≠ none := by
    intro he
    apply ha j hj
    rw [marks,he]; rfl
  let k := Nat.findGreatest (fun i => u i = none) a
  have hk : k ≤ a := Nat.findGreatest_le a
  have he : u k = none := Nat.findGreatest_spec (P := fun i => u i = none) (Nat.zero_le a) h₀
  obtain ⟨x,_⟩ := Option.ne_none_iff_exists'.mp (hn 0 (by omega))
  refine ⟨k,fun i => (u (k+(i+1))).getD x,he,fun i hi => ?_⟩
  have hh : u (k+(i+1)) ≠ none := by
    intro hr
    rcases le_total (k+(i+1)) a with hl|hl
    · have : k+(i+1) ≤ k := Nat.le_findGreatest (P := fun i => u i = none) hl hr
      omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
    rw [hj] at hr
    exact hn _ (by omega : j < N+1) hr
  dsimp only
  cases hu : u (k+(i+1)) with
  | some => rfl
  | none => exact (hh hu).elim

theorem recover [Finite A] (hr : Represents T R out) (ho : Branch.Obeys R u)
    (he : Exact n (marks out u)) (hc : Cap (bill (marks out u)) half B) :
    Ternary.Branch T n := by
  obtain ⟨f,hf⟩ := Offer.extract (segments ho.1 hc)
  have hp : R.Plays f := by
    intro i
    obtain ⟨k,hk⟩ := hf (i+1)
    exact ho.2 k _ f hk i (by omega)
  have hw : Occurs (marks out u) (out ∘ f) := by
    intro N
    obtain ⟨k,hk⟩ := hf N
    refine ⟨k+1,fun i hi => ?_⟩
    rw [marks,show k+1+i = k+(i+1) by omega,hk.2 i hi]
    rfl
  exact path_of (hr.valid _ hp) (hw.exact he) (hw.cap hc)

def shows (out : A → Symbol) := showAt ∘ out

theorem tape_eq (out : A → Symbol) (u) :
    Frame.tape (shows out) u = bill (marks out u) := by
  funext t
  simp only [Frame.tape,bill,Function.comp_apply,marks]
  cases u t <;> rfl

theorem high {C : Frame.Clock} (h : C.extra=C.width)
    (hc : Achieves X (bill (out ∘ f)) half) :
    Achieves X (Frame.bill (shows out) (Frame.stream C f)) three := by
  rw [← three_eq,← Frame.double h]
  apply Frame.high C nonneg
  exact Achieves.prepend (m := 1) nonneg hc fun t => by
    rw [Nat.add_comm,Frame.tape,Branch.launch]; rfl

theorem low {C : Frame.Clock} {z : ℕ → Frame.Tick C A}
    (h : C.extra=C.width) (hs : Frame.Space C (3/4)) (hv : Frame.Valid z)
    (hc : Achieves X (Frame.bill (shows out) z) three) :
    Frame.Live z ∧ ∃ u B, Frame.Emits z u ∧ Cap (bill (marks out u)) half B := by
  have hx : half ∈ subpeak 2 (3/4) := by
    intro i
    norm_num [half]
  rw [← three_eq,← Frame.double h] at hc
  obtain ⟨hl,u,he,B,hB,_⟩ := Frame.low hs (by decide : 0 < 2) hx hv hc
  rw [tape_eq] at hB
  exact ⟨hl,_,_,he,hB⟩

end Queue

end Attainable
end
