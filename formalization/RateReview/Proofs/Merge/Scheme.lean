module

public import RateReview.Proofs.Merge.Feed

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g} {t k i j n m N : ℕ}
    {r r' : Inputs g (K g)}

variable {S A : Type} {E : Screen S} {D : Law S A E} {C : Clock}
    {F : Join g} {z : ℕ → Tick C A} {f : ℕ → A} {a : A} {x : Option A}
    {b : Bool} {l : Fin C.span}

variable {L : Load F C E A} {u : Moves g (Label g C A)}
  {y : Joint g (depth C) (Label g C A)} {q : Tick C A}

namespace Load

variable (L : Load F C E A) (D : Law S A E) (f : ℕ → A) (r : Inputs g (K g))

def mark (q : Tick C A) (e : Link g) (r : Letter (K g)) :=
  decide q.fires && r (some e)

def result (F : Join g) (q : Tick C A) (e : Link g) (r : Letter (K g)) (v : View E.X) :=
  if slot E q ∧ F.used e ∧ r none = false then bit E q v else r (some e)

def scheme : Scheme g (Tick C A) (View E.X) (K g) (Label g C A) 2 where
  size := L.size
  send e := ⟨0,fun q _ l => mark q e l,
    fun q _ l v => Library.code 2 (Fan.amount (L.size q e) (result F q e l v))⟩
  act _ := ⟨seed ..,fun _ _ _ => false,fun q a m _ => ⟨q,m,advance F q a.pair m⟩⟩
  limits _ _ := L.bounds ..
  ok := by
    intro e q s l v
    have h := Fan.bounds _ (result F q e l v) (L.bounds q.bill e).1
    change 1 ≤ (Library.code 2 (Fan.amount (L.size q e) _)).val ∧
      (Library.code 2 (Fan.amount (L.size q e) _)).val ≤ L.size q e
    unfold size
    rw [code_le (h.2.trans (L.bounds ..).2)]
    exact h

def sent (e : Link g) (t : ℕ) :=
  (L.scheme.send e).state (feed C D f) (fun i => r i (src F.hg e)) t

def mail (v : Site g) := L.scheme.incoming (feed C D f) r F.hg v

theorem sent_update (e : Link g) (t) :
    (L.sent D f r e (t+1)).1 = Probe.update t (L.sent D f r e t).1
      (mark (stream C f t) e (r t (src F.hg e))) := by
  rw [sent,Reader.state_succ]; rfl

theorem letter (e : Link g) (t : ℕ) :
    (L.mail D f r (dst F.hg e) t e).val =
      Fan.amount (L.size (stream C f t) e) (result F (stream C f t) e (r t (src F.hg e))
        ((feed C D f).view t (L.sent D f r e (t+1)).1)) := by
  rw [mail,Scheme.incoming,ite_eq_left rfl,Scheme.sourceState,sent]
  simp only [Reader.state_succ]
  have hb (b) := (Fan.bounds (L.size (stream C f t) e) b (L.bounds _ _).1).2.trans (L.bounds ..).2
  rw [← code_le (hb (result F (stream C f t) e _ _))]
  rfl

theorem full (e : Link g) (t) (hh : L.size (stream C f t) e = 2) :
    flag (L.mail D f r (dst F.hg e) t) e = result F (stream C f t) e (r t (src F.hg e))
        ((feed C D f).view t (L.sent D f r e (t+1)).1) := by
  rw [flag,letter,hh]
  generalize result _ _ _ _ _ = b
  cases b <;> rfl

variable [Fintype A] (w : Channel g (K g) (Label g C A) 2 p)

def protocol := L.scheme.protocol w (feed C D f)

def run := w.moves (L.protocol D f w) r

theorem outcome (t v) :
    L.run D f r w t v =
      (Reader.step (L.scheme.act v) (feed C D f) t
        ((L.scheme.act v).state (feed C D f) (L.mail D f r v) t) (L.mail D f r v t)).2 := by
  rw [run,protocol,Scheme.moves,Scheme.receiver,Reader.state_succ]
  rfl

theorem sync : Synced (L.run D f r w) (stream C f) := by intro t v; rw [outcome]; rfl

theorem reports (t v) : (L.run D f r w t v).mail = L.mail D f r v t := by rw [outcome]; rfl

theorem echo : Echo L r (L.run D f r w) (stream C f) := by
  intro t e he h
  rw [received,reports,full _ _ _ _ _ _ he,result]
  exact ite_eq_right (by grind)

theorem step : Step F (L.run D f r w) (stream C f) := by
  intro t
  rw [pair,reports,outcome]
  cases t with
  | zero => rfl
  | succ t => rw [pair,outcome,Reader.state_succ]; rfl

end Load

end Merge

end Attainable
end
