module

public import RateReview.Proofs.Finite.Machine

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Automata
open Effective


/-- A common state bound, followed by the clocks, senders and controllers. -/
abbrev Devices := ℕ × List Machine × List Machine × List Machine

def clock (D : Devices) (e : ℕ) := D.2.1.getD e emptyMachine
def sender (D : Devices) (e : ℕ) := D.2.2.1.getD e emptyMachine
def control (D : Devices) (v : ℕ) := D.2.2.2.getD v emptyMachine

def inputSize (p : Plant) (e : ℕ) :=
  (dataAt p (p.links.getD e (0,0)).1).2.2.length

def mailCode (p : Plant) (l : List ℕ) :=
  Encodable.encode ((List.range p.links.length).map fun i => l.getD i 0 % (p.peaks.getD i 0 + 1))

def readKey (k : ℕ) := Denumerable.ofNat Effective.Request k

def output (p : Plant) (D : Devices) (k : ℕ) : ℕ :=
  let z := readKey k
  let i := z.2.1
  let t := z.2.2
  if z.1 = 0 then emit D.1 (clock D i,t)
  else if z.1 = 1 then drive D.1 (sender D i,
    (Denumerable.ofNat (List ℕ) t).map fun a => a % inputSize p i)
  else drive D.1 (control D i,(Denumerable.ofNat ReadHistory t).map (mailCode p))

def protocol (p : Plant) (D : Devices) := coded p (output p D)

@[fun_prop] theorem pr_clock : Primrec (fun t : Devices × ℕ => clock t.1 t.2) := by
  unfold clock
  fun_prop

@[fun_prop] theorem pr_sender : Primrec (fun t : Devices × ℕ => sender t.1 t.2) := by
  unfold sender
  fun_prop

@[fun_prop] theorem pr_control : Primrec (fun t : Devices × ℕ => control t.1 t.2) := by
  unfold control
  fun_prop

@[fun_prop] theorem pr_inputSize : Primrec (fun t : Plant × ℕ => inputSize t.1 t.2) := by
  unfold inputSize
  fun_prop

@[fun_prop] theorem pr_mailCode : Primrec (fun t : Plant × List ℕ => mailCode t.1 t.2) := by
  unfold mailCode
  fun_prop

@[fun_prop] theorem pr_readKey : Primrec readKey := by
  unfold readKey
  fun_prop

@[fun_prop] theorem pr_output : Primrec (fun t : Plant × Devices × ℕ => output t.1 t.2.1 t.2.2) := by
  unfold output
  fun_prop


variable (p : Plant) (D : Devices)

theorem legal (hp : Valid p) : Legal p (protocol p D) := coded_legal hp _

theorem inputSize_eq (e : Edge p) : inputSize p e.val = alphabet p e := by
  rw [inputSize,getD_fin]; rfl

def encodeMail (m : Mail p) : ℕ := Encodable.encode (List.ofFn m)

theorem mailCode_eq (m : Mail p) :
    mailCode p (List.ofFn m) = encodeMail p (cleanMail p m) := by
  apply congrArg Encodable.encode
  apply map_range_ofFn
  intro e
  rw [getD_ofFn]; rfl

theorem clock_eq (e : Edge p) (t : ℕ) :
    (protocol p D).clock e t = clip (peak p e) (emit D.1 (clock D e.val,t)) := by
  simp only [protocol,coded,output,readKey,timeKey,Denumerable.ofNat_encode,ite_true]

theorem send_eq (e : Edge p) (h : List ℕ) :
    (protocol p D).send e h = clip ((protocol p D).clock e (h.length-1))
      (drive D.1 (sender D e.val,h.map (cleanReading p e))) := by
  change clip ((protocol p D).clock e (h.length-1)) _ = _
  apply congrArg
  simp only [output,readKey,sendKey,Denumerable.ofNat_encode,one_ne_zero,ite_false,ite_true,
    inputSize_eq]
  rfl

theorem act_eq (v : Vertex p) (h : List (Mail p)) :
    (protocol p D).act v h = min ((actions p v).length-1)
      (drive D.1 (control D v.val,(h.map (cleanMail p)).map (encodeMail p))) := by
  simp only [protocol,coded,output,readKey,actKey,Denumerable.ofNat_encode,show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide,ite_false,written,List.map_map,Function.comp_def,mailCode_eq]

def start (d : ℕ) (c : Machine) : Fin (d+1) := ⟨seed d c,Nat.lt_succ_of_le (min_le_left _ _)⟩
def step (d : ℕ) (c : Machine) (q : Fin (d+1)) (a : ℕ) : Fin (d+1) :=
  ⟨transition d (c,q.val,a),Nat.lt_succ_of_le (min_le_left _ _)⟩
def pulse (d : ℕ) (c : Machine) := fun q => step d c q 0

theorem start_pulse (d : ℕ) (c : Machine) (t : ℕ) :
    ((pulse d c)^[t] (start d c)).val = tick d (c,t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',tick_succ]
    exact congrArg (fun q => transition d (c,q,0)) ih

theorem finite_clock (e : Edge p) : ClockMachine ((protocol p D).clock e) := by
  let c := clock D e.val
  apply clock_rep (start D.1 c) (pulse D.1 c) (fun q => clip (peak p e) (readout c q.val))
  intro t
  rw [clock_eq,start_pulse]; rfl

theorem finite_control (v : Vertex p) : Device (cleanMail p) ((protocol p D).act v) := by
  let c := control D v.val
  let δ := fun q m => step D.1 c q (encodeMail p m)
  apply device_rep (start D.1 c) δ (fun q => min ((actions p v).length-1) (readout c q.val))
  intro h
  rw [act_eq]
  have he (l : List (Mail p)) : walk D.1 (c,l.map (encodeMail p)) =
      (l.foldl δ (start D.1 c)).val := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l m ih =>
      rw [List.map_append,List.map_singleton,walk_snoc,ih,List.foldl_append]
      rfl
  rw [drive,he]

theorem finite_sender (e : Edge p) : Device (cleanReading p e) ((protocol p D).send e) := by
  let c := clock D e.val
  let b := sender D e.val
  let q := (start D.1 b,start D.1 c,start D.1 c)
  let δ := fun (u : Fin (D.1+1) × Fin (D.1+1) × Fin (D.1+1)) a =>
    (step D.1 b u.1 a, pulse D.1 c u.2.1,u.2.1)
  let out := fun u : Fin (D.1+1) × Fin (D.1+1) × Fin (D.1+1) =>
    clip (clip (peak p e) (readout c u.2.2.val)) (readout b u.1.val)
  apply device_rep q δ out
  intro h
  have he (l : List ℕ) : (l.foldl δ q).1.val = walk D.1 (b,l) ∧
      (l.foldl δ q).2.1.val = tick D.1 (c,l.length) ∧
      (l.foldl δ q).2.2.val = tick D.1 (c,l.length-1) := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | append_singleton l a ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
        List.length_singleton,Nat.add_sub_cancel,walk_snoc,tick_succ]
      exact ⟨congrArg (fun i => transition D.1 (b,i,a)) ih.1,
        congrArg (fun i => transition D.1 (c,i,0)) ih.2.1,ih.2.1⟩
  rw [send_eq,clock_eq,drive,emit]
  unfold out
  rw [(he _).1,(he _).2.2,List.length_map]

theorem finite : FiniteState (protocol p D) :=
  ⟨finite_clock p D,finite_sender p D,finite_control p D⟩

end Automata

end Attainable
end
