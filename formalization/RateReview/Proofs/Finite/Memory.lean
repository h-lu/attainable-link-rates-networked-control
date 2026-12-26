module

public import RateReview.Proofs.Finite.Compile

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Automata
open Effective


abbrev Reports (p : Plant) := ℕ → Vertex p → ℕ

/-- A finite joint memory can summarize a completed history for the safety proof.
No sensor or controller receives this summary. -/
structure Tracker {p : Plant} (s : Protocol p) (M : ℕ) where
  color : Reports p → ℕ → Fin M
  start : ∀ y z, color y 0 = color z 0
  law : ∀ y z i j, color y i = color z j → y i = z j →
    commands p s y i = commands p s z j ∧ color y (i+1) = color z (j+1)

theorem Tracker.congr {p : Plant} {s : Protocol p} {M : ℕ} (T : Tracker s M)
    {y z : Reports p} {t : ℕ} (h : ∀ i < t, y i = z i) : T.color y t = T.color z t := by
  induction t with
  | zero => exact T.start _ _
  | succ t ih =>
    exact (T.law _ _ _ _ (ih (fun i hi => h i (by omega))) (h t (by omega))).2

variable (p : Plant) (D : Devices)

def memSize (p : Plant) (D : Devices) :=
  (D.1+1)^p.links.length * ((D.1+1)^p.links.length * (D.1+1)^p.nodes.length)

@[fun_prop] theorem pr_memSize : Primrec (fun z : Plant × Devices => memSize z.1 z.2) := by
  unfold memSize; fun_prop

abbrev Memory := (Edge p → Fin (D.1+1)) × (Edge p → Fin (D.1+1)) × (Vertex p → Fin (D.1+1))

def memEquiv : Memory p D ≃ Fin (memSize p D) := Fintype.equivFinOfCardEq (by
  simp [Memory,memSize])

def observed (y : Reports p) (e : Edge p) (i : ℕ) :=
  (List.ofFn (y i)).getD (p.links.get e).1 0

def received (y : Reports p) (v : Vertex p) (i : ℕ) : Mail p :=
  fun e => if (p.links.get e).2 = v.val then letters p (protocol p D) y i e else 0

def sendMem (y : Reports p) (t : ℕ) (e : Edge p) :=
  walk D.1 (sender D e.val,(initial (observed p y e) t).map (cleanReading p e))

def controlMem (y : Reports p) (t : ℕ) (v : Vertex p) :=
  walk D.1 (control D v.val,
    ((initial (received p D y v) t).map (cleanMail p)).map (encodeMail p))

def memory (y : Reports p) (t : ℕ) : Memory p D :=
  (fun e => ⟨tick D.1 (clock D e.val,t),Nat.lt_succ_of_le (tick_le _ _ _)⟩,
   fun e => ⟨sendMem p D y t e,Nat.lt_succ_of_le (walk_le _ _ _)⟩,
   fun v => ⟨controlMem p D y t v,Nat.lt_succ_of_le (walk_le _ _ _)⟩)

theorem letter_mem (y : Reports p) (t : ℕ) (e : Edge p) :
    letters p (protocol p D) y t e =
      clip (clip (peak p e) (readout (clock D e.val) (tick D.1 (clock D e.val,t))))
        (readout (sender D e.val) (sendMem p D y (t+1) e)) := by
  rw [letters,send_eq,clock_eq,length_initial,Nat.add_sub_cancel]
  rfl

theorem command_mem (y : Reports p) (t : ℕ) (v : Vertex p) :
    commands p (protocol p D) y t v =
      min ((actions p v).length - 1) (readout (control D v.val) (controlMem p D y (t+1) v)) := by
  rw [commands,act_eq]; rfl

theorem send_step (y : Reports p) (t : ℕ) (e : Edge p) :
    sendMem p D y (t+1) e = transition D.1
      (sender D e.val,sendMem p D y t e,cleanReading p e (observed p y e t)) := by
  simp only [sendMem,initial_succ,List.map_append,List.map_singleton,walk_snoc]

theorem control_step (y : Reports p) (t : ℕ) (v : Vertex p) :
    controlMem p D y (t+1) v = transition D.1
      (control D v.val,controlMem p D y t v,
        encodeMail p (cleanMail p (received p D y v t))) := by
  simp only [controlMem,initial_succ,List.map_append,List.map_singleton,walk_snoc]

theorem memory_law {y z : Reports p} {i j : ℕ}
    (he : memory p D y i = memory p D z j) (hy : y i = z j) :
    commands p (protocol p D) y i = commands p (protocol p D) z j ∧
      memory p D y (i+1) = memory p D z (j+1) := by
  have ht (e : Edge p) : tick D.1 (clock D e.val,i) = tick D.1 (clock D e.val,j) :=
    congrArg (fun u : Memory p D => (u.1 e).val) he
  have hs (e : Edge p) : sendMem p D y (i+1) e = sendMem p D z (j+1) e := by
    have h : sendMem p D y i e = sendMem p D z j e :=
      congrArg (fun u : Memory p D => (u.2.1 e).val) he
    rw [send_step,send_step,h,observed,observed,hy]
  have hm (v : Vertex p) : received p D y v i = received p D z v j := by
    funext e
    rw [received,received,letter_mem,letter_mem,hs,ht]
  have hc (v : Vertex p) : controlMem p D y (i+1) v = controlMem p D z (j+1) v := by
    have h : controlMem p D y i v = controlMem p D z j v :=
      congrArg (fun u : Memory p D => (u.2.2 v).val) he
    rw [control_step,control_step,h,hm]
  constructor
  · funext v
    rw [command_mem,command_mem,hc]
  · refine Prod.ext (funext fun e => Fin.ext ?_) (Prod.ext
      (funext fun e => Fin.ext (hs e)) (funext fun v => Fin.ext (hc v)))
    exact tick_constant _ _ (ht e) 1

def tracker : Tracker (protocol p D) (memSize p D) where
  color y t := memEquiv p D (memory p D y t)
  start y z := congrArg (memEquiv p D) (by simp only [memory,sendMem,controlMem,initial,
    List.range_zero,List.map_nil])
  law _ _ _ _ he hy :=
    let h := memory_law p D ((memEquiv p D).injective he) hy
    ⟨h.1,congrArg (memEquiv p D) h.2⟩

end Automata

end Attainable
end
