module

public import RateReview.Proofs.Trial.Bill
public import RateReview.Proofs.Branch.Suffix

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

open Guard Wire

variable {P n j t : ℕ} {R : Prices P} {D : Solver R} {b : Excess} {B : ℝ}
  {S : Style b} {lo : Bool} {z : ℕ → Guard.Call (Cmd D)} {u : ℕ → Cmd D}
  {f : ℕ → Move} {q : ℕ → ℕ} {τ : Attainable.Row} {Y : Kind}

variable {I J : Type} [Fintype I] {M : Score.Machine I J (1/4)} {d : ℝ}
  {p : Plant}


open Storage Branch

def bank (D : Solver R) (M : Score.Machine I J (1/4)) (lo : Bool) :
    Program (Option (Cmd D)) (Private J) (Space I) :=
  fun a => program M lo ((a.map (now D)).getD .reset)

theorem clears : (bank D M lo).Clears (launch u) := fun _ _ _ => rfl

theorem pass_iff : (bank D M lo).Pass n (launch u) d ↔ Pass M lo n (now D ∘ u) d := by
  have he (h : ℕ → Private J) (t) :
      (bank D M lo).high n (launch u) h (t+1) =
        X M lo n (now D ∘ u) (fun i => h (i+1)) t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Program.high,ih,X]; rfl
  constructor
  · intro hp h t
    have hh := hp (fun i => h (i-1)) t
    simpa only [he,Nat.add_sub_cancel] using hh
  intro hp h t
  rw [he]; exact hp _ _

theorem answer (a : ℕ) (hj : j = number (Contest.target τ Y b) a) (hn : lo = true → n = j)
    (ha : Allows b B) (hb : Bill D S lo j z B) (hz : Obeys (law D) (fun t => (z t).1))
    (hd : Gap τ d) (hp : (bank D M lo).Pass n (fun t => (z t).1) d)
    (hr : algorithm Y → Regular z) (hs : Y = .S → PeriodicTail z) :
    task (Contest.target τ Y b) a := by
  obtain ⟨k,u,ht⟩ := suffix_of hz.1 (hb.last ha)
  have hu := ht.plays hz
  have hv := pass_iff.mp (ht.pass clears hp)
  rcases recover hu with he|⟨i,f,q,h,hr',hs'⟩
  · exfalso
    cases lo
    · have hh := hb.square ht.tail false
      rw [loading he] at hh
      exact (R.inside j false).2.not_ge (hh.constant (fun _ => le_rfl))
    have hh (t) : (now D ∘ u) t = .read := by simp [now,he,stage]
    exact hv.last_read hd.1 (fun t _ => hh t) (hh _)
  have hi : i = j := by
    cases lo
    · exact h.pin (hb.square ht.tail)
    have hh := hv.length hd.1 h.stages.read h.stages.stop
    have := hn rfl
    omega
  subst i
  refine necessary (hj ▸ h.path : combined.Path (number (Contest.target τ Y b) a) f)
    ⟨fun hτ => hv.reserve (hd.2.2 hτ) h.stages,?_,
      fun hy => hr' (ht.regular ((hr hy).map Prod.fst)),
      fun hy => hs' (ht.periodic (period_map (hs hy) Prod.fst)),
      fun _ _ he => hv.search hd.1 (h.stages.watching he)⟩
  intro _
  by_contra! he
  obtain ⟨N,hN⟩ := hb.spend
  let t := Run.times R j q N
  have hl : N ≤ t := h.stages.advance.id_le N
  apply hN (k+1+t) (by omega)
  exact ⟨u t,ht.tail t,by
    have h' := h.stages.atTime N
    rw [he] at h'
    exact h'⟩

variable (D : Solver R) (S : Style b) (M : Score.Machine I J (1/4))

theorem attain (a : ℕ) (hj : j = number (Contest.target τ Y b) a) (hn : lo = true → n = j)
    (hh : Funded P lo b) (ha : task (Contest.target τ Y b) a) :
    ∃ u d B, (law D).Plays u ∧ Gap τ d ∧ (bank D M lo).Pass n (launch u) d ∧
      Allows b B ∧ Bill D S lo j (schedule (launch u)) B ∧
      (algorithm Y → Regular u) ∧
      (Y = .S → PeriodicTail (fun i => (u i,(law D).state u i))) := by
  obtain ⟨f,hf,hs⟩ := sufficient ha
  rw [← hj] at hf
  obtain ⟨u,q,h,hr,hp⟩ := produce D hf
  obtain ⟨B,hB,hb⟩ := bill hh S h hs.safe
  obtain ⟨d,hd,hv⟩ := safe (M := M) (n := n) (lo := lo) h.stages (fun he => by rw [hn he]) hs.safe
  exact ⟨u,d,B,h.plays,hd,pass_iff.mpr hv,hB,hb,hr ∘ hs.regular,hp ∘ hs.finite⟩

end Trial

end Attainable
end
