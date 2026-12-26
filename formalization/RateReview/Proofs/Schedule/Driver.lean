module

public import RateReview.Proofs.Finite.Upper
public import RateReview.Proofs.Flow.Criterion

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Schedule
open Effective Automata


/-- A public instruction gives the time's alphabet sizes and private transition tables.
Its choice may vary with time, independently of the observation history. -/
abbrev Table := List (ℕ × ℕ)
abbrev Card := List ℕ × List Table × List Table
abbrev Program := ℕ → Card
abbrev Register := ℕ × ℕ × ℕ

def blank : Card := ([],[],[])
def load (l : List Card) : Program := fun i => l.getD i blank
def size (c : Card) (e : ℕ) := c.1.getD e 0
def tx (c : Card) (i : ℕ) := c.2.1.getD i []
def rx (c : Card) (i : ℕ) := c.2.2.getD i []
def fetch (d : ℕ) (z : Table × ℕ × ℕ) :=
  let s := z.1.getD (Nat.pair z.2.1 z.2.2) (0,0)
  (min d s.1,s.2)

def run (d : ℕ) (T : ℕ → Table) (l : List ℕ) : Register :=
  l.foldl (fun a i => (a.1+1,fetch d (T a.1,a.2.1,i))) (0,0,0)

def driver (p : Plant) (d : ℕ) (P : Program) (k : ℕ) : ℕ :=
  let z := readKey k
  let i := z.2.1
  let a := z.2.2
  if z.1 = 0 then size (P a) i else
  if z.1 = 1 then (run d (fun n => tx (P n) i)
    ((Denumerable.ofNat (List ℕ) a).map fun x => x % inputSize p i)).2.2
  else (run d (fun n => rx (P n) i)
    ((Denumerable.ofNat ReadHistory a).map (mailCode p))).2.2

def play (p : Plant) (d : ℕ) (P : Program) := coded p (driver p d P)

@[fun_prop] theorem pr_load : Primrec (fun t : List Card × ℕ => load t.1 t.2) := by
  unfold load; fun_prop

@[fun_prop] theorem pr_size : Primrec (fun t : Card × ℕ => size t.1 t.2) := by
  unfold size; fun_prop

@[fun_prop] theorem pr_tx : Primrec (fun t : Card × ℕ => tx t.1 t.2) := by
  unfold tx; fun_prop

@[fun_prop] theorem pr_rx : Primrec (fun t : Card × ℕ => rx t.1 t.2) := by
  unfold rx; fun_prop

@[fun_prop] theorem pr_fetch :
    Primrec (fun t : ℕ × Table × ℕ × ℕ => fetch t.1 t.2) := by
  unfold fetch; fun_prop

@[fun_prop] theorem pr_driver :
    Primrec (fun t : Plant × ℕ × List Card × ℕ =>
      driver t.1 t.2.1 (load t.2.2.1) t.2.2.2) := by
  unfold driver run
  fun_prop

variable {p : Plant} {d : ℕ} {P Q : Program} {T U : ℕ → Table} {l : List ℕ}

theorem play_legal (hp : Valid p) : Legal p (play p d P) := coded_legal hp _

@[simp] theorem run_nil (d : ℕ) (T : ℕ → Table) : run d T [] = (0,0,0) := rfl

theorem run_time (d : ℕ) (T : ℕ → Table) (l : List ℕ) : (run d T l).1 = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton] at *
    rw [ih]

theorem run_snoc (d : ℕ) (T : ℕ → Table) (l : List ℕ) (a : ℕ) :
    run d T (l++[a]) = (l.length+1,fetch d (T l.length,(run d T l).2.1,a)) := by
  conv_rhs => rw [← run_time d T l]
  simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem run_bound (d : ℕ) (T : ℕ → Table) (l : List ℕ) : (run d T l).2.1 ≤ d := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton l a => rw [run_snoc]; exact min_le_left _ _

theorem run_congr (h : ∀ i < l.length, T i = U i) : run d T l = run d U l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [run_snoc,run_snoc,ih (fun i hi => h _ (by simp; omega)),h _ (by simp)]

theorem play_clock (p : Plant) (d : ℕ) (P : Program) (e : Edge p) (t : ℕ) :
    (play p d P).clock e t = clip (peak p e) (size (P t) e.val) := by
  simp only [play,coded,driver,readKey,timeKey,Denumerable.ofNat_encode,ite_true]

def data (p : Plant) (e : Edge p) (l : List ℕ) := l.map (cleanReading p e)
def inbox (p : Plant) (l : List (Mail p)) := (l.map (cleanMail p)).map (encodeMail p)

theorem play_send (p : Plant) (d : ℕ) (P : Program) (e : Edge p) (l : List ℕ) :
    (play p d P).send e l = clip ((play p d P).clock e (l.length-1))
      (run d (fun i => tx (P i) e.val) (data p e l)).2.2 := by
  change clip ((play p d P).clock e (l.length-1)) _ = _
  apply congrArg
  simp only [driver,readKey,sendKey,Denumerable.ofNat_encode,one_ne_zero,ite_false,ite_true,
    inputSize_eq]
  rfl

theorem play_act (p : Plant) (d : ℕ) (P : Program) (v : Vertex p) (l : List (Mail p)) :
    (play p d P).act v l = min ((actions p v).length-1)
      (run d (fun i => rx (P i) v.val) (inbox p l)).2.2 := by
  simp only [play,coded,driver,readKey,actKey,Denumerable.ofNat_encode,show (2:ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide,ite_false,written,List.map_map,Function.comp_def,mailCode_eq,
    inbox]

abbrev Memory (p : Plant) (d : ℕ) :=
  (Edge p → Fin (d+1)) × (Vertex p → Fin (d+1))

def channel (p : Plant) (d : ℕ) (P : Program) (y : Reports p) (v : Vertex p) (t : ℕ) :
    Mail p := fun e => if (p.links.get e).2 = v.val then letters p (play p d P) y t e else 0

def state (p : Plant) (d : ℕ) (P : Program) (y : Reports p) (t : ℕ) : Memory p d :=
  (fun e => ⟨(run d (fun i => tx (P i) e.val) (data p e (initial (observed p y e) t))).2.1,
    Nat.lt_succ_of_le (run_bound _ _ _)⟩,
   fun v => ⟨(run d (fun i => rx (P i) v.val) (inbox p (initial (channel p d P y v) t))).2.1,
    Nat.lt_succ_of_le (run_bound _ _ _)⟩)

def advanceTX (p : Plant) (d : ℕ) (c : Card) (q : Memory p d) (y : Vertex p → ℕ)
    (e : Edge p) := fetch d (tx c e.val,(q.1 e).val,
      cleanReading p e ((List.ofFn y).getD (p.links.get e).1 0))

theorem advance_send (p : Plant) (d : ℕ) (P : Program) (y : Reports p) (t : ℕ)
    (e : Edge p) :
    ((state p d P y (t+1)).1 e).val =
      (advanceTX p d (P t) (state p d P y t) (y t) e).1 ∧
    letters p (play p d P) y t e = clip (clip (peak p e) (size (P t) e.val))
      (advanceTX p d (P t) (state p d P y t) (y t) e).2 := by
  unfold state advanceTX
  rw [letters,play_send,play_clock]
  simp only [data,initial_succ,List.map_append,List.map_singleton,run_snoc,
    List.length_append,List.length_singleton,Nat.add_sub_cancel,List.length_map,
    length_initial,observed,true_and]
  rfl

def advanceRX (p : Plant) (d : ℕ) (c : Card) (q : Memory p d) (v : Vertex p)
    (x : Mail p) := fetch d (rx c v.val,(q.2 v).val,encodeMail p (cleanMail p x))

theorem advance_act (p : Plant) (d : ℕ) (P : Program) (y : Reports p) (t : ℕ)
    (v : Vertex p) :
    ((state p d P y (t+1)).2 v).val =
      (advanceRX p d (P t) (state p d P y t) v (channel p d P y v t)).1 ∧
    commands p (play p d P) y t v = min ((actions p v).length - 1)
      (advanceRX p d (P t) (state p d P y t) v (channel p d P y v t)).2 := by
  change _ ∧ (play p d P).act v (initial (channel p d P y v) (t+1)) = _
  unfold advanceRX state
  rw [play_act]
  simp only [inbox,initial_succ,List.map_append,List.map_singleton,run_snoc,
    List.length_map,length_initial,and_self]

theorem step_eq {y z : Reports p} {i j : ℕ} (he : state p d P y i = state p d Q z j)
    (hc : P i = Q j) (hy : y i = z j) :
    commands p (play p d P) y i = commands p (play p d Q) z j ∧
      state p d P y (i+1) = state p d Q z (j+1) := by
  have hs (e : Edge p) := advance_send p d P y i e
  have hm (v : Vertex p) : channel p d P y v i = channel p d Q z v j := by
    funext e
    rw [channel,channel,(hs e).2,(advance_send p d Q z j e).2,hc,hy,he]
  refine ⟨funext fun v => ?_,Prod.ext (funext fun e => Fin.ext ?_) (funext fun v => Fin.ext ?_)⟩
  · rw [(advance_act _ _ _ _ _ _).2,(advance_act _ _ _ _ _ _).2,hc,he,hm]
  · rw [(hs e).1,(advance_send _ _ _ _ _ _).1,he,hc,hy]
  · rw [(advance_act _ _ _ _ _ _).1,(advance_act _ _ _ _ _ _).1,hc,he,hm]

theorem state_congr {y z : Reports p} {i : ℕ} (hP : ∀ t < i, P t = Q t)
    (hy : ∀ t < i, y t = z t) : state p d P y i = state p d Q z i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (step_eq (ih (fun t ht => hP _ (by omega)) (fun t ht => hy _ (by omega)))
      (hP i (by omega)) (hy i (by omega))).2

end Schedule

end Attainable
end
