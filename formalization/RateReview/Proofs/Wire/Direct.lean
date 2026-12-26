module

public import RateReview.Proofs.Wire.Demand
public import RateReview.Proofs.Wire.Timer

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Wire
open Design Effective Signal Storage

variable {g : Net} {K U : Type} [Fintype K] [Fintype U] [Nonempty U]
  {P : ℕ} {p : Plant}

structure Direct (g : Net) (K U X : Type) (P : ℕ) where
  size : X → Link g → ℕ
  send : X → Link g → Letter K → ℕ
  act : X → Site g → (Link g → ℕ) → U
  limits : ∀ x e, 1 ≤ size x e ∧ size x e ≤ P
  ok : ∀ x e y, 1 ≤ send x e y ∧ send x e y ≤ size x e

namespace Direct

variable {X : Type} (D : Direct g K U X P) (w : Channel g K U P p) (f : ℕ → X)

def protocol : Protocol p where
  clock e t := D.size (f t) (w.link e)
  send e l := D.send (f (l.length-1)) (w.link e)
    (action (Letter K) (cleanReading p e (l.getLastD 0)))
  act v l := aCode (D.act (f (l.length-1)) (w.site v) (fun e =>
    cleanMail p (l.getLastD 0) (w.link.symm e)))

omit [Nonempty U] in
theorem legal : Legal p (D.protocol w f) := by
  refine ⟨fun e t => ?_,fun _ _ _ => D.ok _ _ _,fun v l _ => ?_⟩
  · rw [w.common.2]
    exact D.limits _ _
  · rw [w.labels]
    exact aCode_lt _

omit [Nonempty U] in
theorem finite (hf : PeriodicTail f) : FiniteState (D.protocol w f) := by
  refine ⟨fun e => periodic_clock (period_map hf (fun x => D.size x (w.link e))),?_,?_⟩
  · intro e
    change Device (cleanReading p e) _
    apply periodic_device (N := P) hf (fun x a => D.send x (w.link e) (action (Letter K) a))
    · intro l a
      simp [protocol]
    · intro l
      exact (D.ok _ _ _).2.trans (D.limits ..).2
  · intro v
    change Device (cleanMail p) _
    apply periodic_device (N := Size U) hf
      (fun x m => aCode (D.act x (w.site v) (fun e => m (w.link.symm e))))
    · intro l a
      simp [protocol]
    · exact fun _ => (aCode_lt _).le

theorem last {α : Type} (l : List α) (x z : α) : (l++[x]).getLastD z = x := by simp

omit [Nonempty U] in
theorem packet (r : Inputs g K) (t e) :
    w.packet (D.protocol w f) r t e = D.send (f t) e (r t (src w.graphOK e)) := by
  rw [w.packet_eq,initial_succ]
  simp only [protocol,List.length_append,List.length_singleton,length_initial,
    Nat.add_sub_cancel,Equiv.apply_symm_apply,cleanReading,w.raw]
  simp only [last]
  rw [Nat.mod_eq_of_lt (aCode_lt _),action_code]

def arrive (hg : GraphOK g) (x : X) (r : Site g → Letter K) (v : Site g) (e : Link g) :=
  if (g.links.get e).2 = v.val then D.send x e (r (src hg e)) else 0

theorem moves (r : Inputs g K) (t v) :
    w.moves (D.protocol w f) r t v = D.act (f t) v (D.arrive w.graphOK (f t) (r t) v) := by
  rw [w.moves_eq,initial_succ]
  simp only [protocol,List.length_append,List.length_singleton,length_initial,Nat.add_sub_cancel,
    Equiv.apply_symm_apply,action_code]
  congr 1
  funext e
  simp only [last,cleanMail,
    Channel.received,Equiv.apply_symm_apply,arrive,w.common.2]
  have hh := D.packet w f r t e
  erw [hh]
  split
  · exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((D.ok _ _ _).2.trans (D.limits ..).2))
  · rfl

end Direct

end Wire

end Attainable
end
