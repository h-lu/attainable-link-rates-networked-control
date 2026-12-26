module

public import RateReview.Proofs.Merge.Recall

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


def trial (F : Join g) (C : Clock) (k : ℕ) (a b : Bits) : Inputs g (K g) :=
  fun t v j => match j with
    | none => false
    | some _ => if v=F.key then a ((t-k)/C.span) else b ((t-k)/C.span)

theorem trial_queries (F : Join g) (C : Clock) (k : ℕ) (a b : Bits) :
    queries F (trial F C k a b) C k false = a ∧ queries F (trial F C k a b) C k true = b := by
  have hn : F.node true ≠ F.key := F.diff.symm
  constructor <;> funext i <;>
    simp [queries,raw,trial,hn,show F.node false = F.key from rfl,Nat.mul_div_cancel _ C.pos]

variable [Fintype A] (w : Channel g (K g) (Label g C A) 2 p)

def trace (F : Join g) (s : Protocol p) (t : ℕ) := (w.fixed s F.key t).z

theorem key (F : Join g) (s : Protocol p) r t :
    (w.moves s r t F.key).z = trace w F s t := by rw [w.fixed_eq F.priv]; rfl

def Works (L : Load F C E A) (D : Law S A E) (s : Protocol p) :=
  ∀ r, Accept L D r (w.moves s r)

variable (hw : Works w L D s) (hl : Legal p s)
include hw

def blank (g : Net) : Inputs g (K g) := fun _ _ _ => false

theorem obeys_time : Frame.Valid (trace w F s) := valid (hw (blank g)) (key w F s _)

theorem demand (he : L.size (trace w F s t) e = 2) :
    Forced w s e t (received e) :=
  fun r hr => echo (hw r) (key w F s _) t e he (.inl hr)

include hl

theorem bound (e : Link g) (t) :
    L.size (trace w F s t) e ≤ s.clock (w.link.symm e) t := by
  by_cases he : L.size (trace w F s t) e = 2
  · rw [he]
    exact binary w hl (F.unique e) (demand w hw he)
  have hh := (L.bounds (trace w F s t).bill e).2
  unfold Load.size at *
  exact le_trans (by omega : _ ≤ 1) (hl.1 _ _).1

theorem private_view (hs : Series (trace w F s) k N f) (hi : i < N)
    (b : Bool) (hr : ∀ t, r t (F.node b) = r' t (F.node b)) :
    answers F E (w.moves s r) k b i = answers F E (w.moves s r') k b i := by
  apply congrArg (unpack E)
  funext j
  have ht := hs i hi (L.phase j)
  have hu := L.active _ (.inr (L.response j (f i) (Branch.launch f i)))
    _ ⟨b,rfl⟩
  have hh := privacy w hl (F.unique (F.port b))
    (demand w hw (t := k+i*C.span+(L.phase j).val) (by rw [ht]; exact hu))
    (r := r) (r' := r') (fun n _ => hr n)
  change received _ (w.moves s r _ (dst F.hg (F.port b))) =
    received _ (w.moves s r' _ (dst F.hg (F.port b))) at hh
  rw [F.common] at hh
  exact hh

theorem through (hs : Series (trace w F s) k N f) : D.Through f N := by
  let run (a b : Bits) := w.moves s (trial F C k a b)
  let x (a : Bits) := answers F E (run a a) k false
  let y (b : Bits) (i : ℕ) := (answers F E (run b b) k true i).here
  have hx (a b) (i) (hi : i < N) : answers F E (run a b) k false i = x a i := by
    apply private_view w hw hl hs hi
    intro t
    funext j
    cases j <;> simp [trial,show F.node false=F.key from rfl]
  have hy (a b) (i) (hi : i < N) : (answers F E (run a b) k true i).here = y b i := by
    apply congrArg View.here
    apply private_view w hw hl hs hi
    intro t
    funext j
    cases j <;> simp [trial,show F.node true ≠ F.key from F.diff.symm]
  have hf (i) (hi : i < N) : Fair D f x y i := by
    intro a b
    have hp : old f (answers F E (run a b) k false) i = old f (x a) i := by
      cases i with
      | zero => rfl
      | succ i => rw [old,old,hx a b i (by omega)]
    let r := trial F C k a b
    have hc : Clean (record L D r (run a b) (Stop C k i)) :=
      clean (watch L D) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    have hh := rule_iff (obeys_time w hw) (echo (hw r) (key w F s r))
      (step (hw r) (key w F s r)) (sync (hw r) (key w F s r)) hs hi hc
    have hr := hh.mp (tests (hw r) _)
    change Rule D (f i) (old f (answers F E (run a b) k false) i)
      (compareAt (queries F r C k false) (queries F r C k true) (i+1))
      (answers F E (run a b) k false i) (answers F E (run a b) k true i).here at hr
    rw [hp,hx _ _ _ hi,hy _ _ _ hi] at hr
    unfold r at hr
    rw [(trial_queries ..).1,(trial_queries ..).2] at hr
    exact hr
  intro i hi
  exact (Probe.recover (t := i) (fun j hj => hf _ (hj.trans_lt hi))).1 i (by omega)

theorem obeys (h : Live (trace w F s)) {u : ℕ → Option A} (hu : Emits (trace w F s) u) :
    Branch.Obeys D u := by
  refine ⟨Frame.first (obeys_time w hw) h hu,fun k N f hs => ?_⟩
  obtain ⟨_,hs⟩ := series (obeys_time w hw) h hu hs
  exact through w hw hl hs

end Merge

end Attainable
end
