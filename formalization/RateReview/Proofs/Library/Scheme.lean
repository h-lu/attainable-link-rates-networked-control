module

public import RateReview.Proofs.Library.Periodic

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Library
open Effective Grid Wire Automata Design Signal

variable {g : Net} {X V K U : Type} [Fintype K] [Fintype U] [Nonempty U]
  {P : ℕ} {p : Plant}

abbrev Mailbox (g : Net) (P : ℕ) := Link g → Fin (P+1)
def code (P i : ℕ) : Fin (P+1) := ⟨i%(P+1),Nat.mod_lt _ (by omega)⟩

@[simp] theorem code_le {i} (hi : i ≤ P) : (code P i).val = i :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)

structure Scheme (g : Net) (X V K U : Type) (P : ℕ) where
  size : X → Link g → ℕ
  send : Link g → Reader X V (Fin (P+1)) (Letter K)
  act : Site g → Reader X V U (Mailbox g P)
  limits : ∀ x e, 1 ≤ size x e ∧ size x e ≤ P
  ok : ∀ e x s a v, 1 ≤ ((send e).change x s a v).val ∧
    ((send e).change x s a v).val ≤ size x e

namespace Scheme

variable (L : Scheme g X V K U P) (w : Channel g K U P p) (F : Feed X V)

def sense (e : Edge p) (a : ℕ) := action (Letter K) (cleanReading p e a)

def decode (w : Channel g K U P p) (m : Mail p) : Mailbox g P :=
  fun i => code P (m (w.link.symm i))

def protocol : Protocol p where
  clock e t := L.size (F.word t) (w.link e)
  send e := (L.send (w.link e)).read F (sense (K := K) e) Fin.val
  act v := (L.act (w.site v)).read F (decode w) aCode

omit [Nonempty U] in
theorem legal : Legal p (L.protocol w F) := by
  refine ⟨fun e t => ?_,fun e l hl => ?_,fun v l _ => ?_⟩
  · rw [w.common.2]
    exact L.limits _ _
  · induction l using List.reverseRecOn with
    | nil => contradiction
    | append_singleton l a _ =>
      simp only [protocol,Reader.read,List.map_append,List.map_singleton,Reader.run_add,
        List.length_map,List.length_append,List.length_singleton,Nat.add_sub_cancel]
      exact L.ok _ _ _ _ _
  · rw [w.labels]
    exact aCode_lt _

omit [Nonempty U] in
theorem finite (h : F.Bounded) : FiniteState (L.protocol w F) := by
  refine ⟨fun e => Wire.periodic_clock (period_map h.1 fun z => L.size z.1 (w.link e)),?_,?_⟩
  · intro e
    change Device (cleanReading p e) _
    refine (L.send (w.link e)).device h _ (sense e) Fin.val ?_
    intro a
    simp [sense,cleanReading]
  · intro v
    change Device (cleanMail p) _
    refine (L.act (w.site v)).device h _ (decode w) aCode ?_
    intro m
    funext i
    apply Fin.ext
    simp [decode,cleanMail,code,w.common.2]

omit [Nonempty U] in
theorem pr_sense [Primcodable (Letter K)] (w : Channel g K U P p) (e : Edge p) :
    Primrec (sense (K := K) e) := by
  let c (i : ℕ) : Fin (Size (Letter K)) :=
    ⟨i % Size (Letter K),Nat.mod_lt _ Fintype.card_pos⟩
  have hc : Primrec c := Primrec.fin_val_iff.mp (by unfold c; dsimp only; fun_prop)
  exact ((Primrec.dom_finite (fun j : Fin (Size (Letter K)) =>
    action (Letter K) j.val)).comp hc).of_eq fun i => by simp [sense,cleanReading,w.raw,c]

omit [Nonempty U] in
theorem pr_decode (w : Channel g K U P p) : Primrec (decode w) := by
  apply Primrec.fin_curry.mpr
  exact Primrec.fin_val_iff.mp (by
    change Primrec fun z : Mail p × Link g => z.1 (w.link.symm z.2) % (P+1)
    have hw : Primrec w.link.symm := Primrec.dom_finite _
    have hm := Primrec.fin_app.comp (Primrec.fst (β := Link g) (α := Mail p))
      (hw.comp .snd)
    fun_prop)

omit [Nonempty U] in
theorem algorithm [Fintype X] [Fintype V] (h : F.Computed) :
    Algorithmic (L.protocol w F) := by
  let := finCode (Letter K)
  refine ⟨fun e => h.1.read (fun x => L.size x (w.link e)),fun e => ?_,fun v => ?_⟩
  · exact (L.send (w.link e)).algorithm h _ (pr_sense w e) (fun _ => false) Fin.val
  · exact (L.act (w.site v)).algorithm h _ (pr_decode w) (fun _ => 0) aCode


variable (r : Inputs g K)

def sourceState (hg : GraphOK g) (e : Link g) (t : ℕ) :=
  (L.send e).state F (fun i => r i (src hg e)) t

def incoming (hg : GraphOK g) (v : Site g) (t : ℕ) : Mailbox g P :=
  fun e => if dst hg e = v then (L.sourceState F r hg e (t+1)).2 else 0

def receiver (hg : GraphOK g) (v : Site g) (t : ℕ) :=
  (L.act v).state F (L.incoming F r hg v) t

omit [Nonempty U] in
theorem packet (t e) :
    w.packet (L.protocol w F) r t e = (L.sourceState F r w.graphOK e (t+1)).2.val := by
  rw [w.packet_eq]
  simp only [protocol,Reader.read,Equiv.apply_symm_apply,action_code,sense,cleanReading,w.raw,sourceState,Reader.state,initial,
    List.map_map,Function.comp_def, Nat.mod_eq_of_lt (aCode_lt _)]

omit [Nonempty U] in
theorem received (t v) :
    decode w (w.received (L.protocol w F) r v t) = L.incoming F r w.graphOK v t := by
  funext e
  apply Fin.ext
  simp only [decode,Channel.received,w.link.apply_symm_apply,incoming,L.packet]
  rw [show (g.links.get e).2 = (dst w.graphOK e).val from rfl]
  simp only [Fin.val_inj]
  split <;> apply Fin.ext
  · exact code_le (Nat.le_of_lt_succ (Fin.isLt _))
  · exact code_le (Nat.zero_le P)

theorem moves (t v) :
    w.moves (L.protocol w F) r t v = (L.receiver F r w.graphOK v (t+1)).2 := by
  rw [w.moves_eq]
  change action U ((L.act _).read F (decode w) aCode _) = _
  simp only [Reader.read,Equiv.apply_symm_apply,action_code,receiver,Reader.state,
    initial,List.map_map,Function.comp_def,L.received]

end Scheme

end Library

end Attainable
end
