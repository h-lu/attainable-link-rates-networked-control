module

public import RateReview.Proofs.Merge.Cursor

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

variable [Fintype A] (w : Channel g (K g) (Label g C A) 2 p)

theorem answered (hc : Clean (record L D r (L.run D f r w) (Stop C C.boot n)))
    (h : i*C.span+m=n*C.span) (hm : m ≤ C.span) (b) :
    answers F E (L.run D f r w) C.boot b i =
      answer D f (queries F r C C.boot b) i := by
  rw [answers,← unpack_encode E (answer D f _ i)]
  apply congrArg (unpack E)
  funext j
  apply L.gives
  exact clean_bit hc (time (L.sync D f r w)
    (across (stream_series C f (n+1)) (Nat.lt_succ_self _)) h hm j (F.node b))

theorem correct_at (hf : D.Plays f) (n)
    (hc : Clean (record L D r (L.run D f r w) (Stop C C.boot n))) :
    Test F D (record L D r (L.run D f r w) (Stop C C.boot n)) := by
  apply (rule_iff (Frame.valid ..) (L.echo D f r w) (L.step D f r w)
    (L.sync D f r w) (stream_series C f (n+1)) (Nat.lt_succ_self _) hc).mpr
  have hh (b) := L.answered D f r w hc (i := n) (Nat.add_zero _) (Nat.zero_le _) b
  have hp : old f (answers F E (L.run D f r w) C.boot false) n =
      old f (answer D f (queries F r C C.boot false)) n := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [old,old,L.answered D f r w hc (Nat.succ_mul n C.span).symm le_rfl]
  rw [hp,hh,hh]
  exact honest hf n _ _

theorem lawful (hf : D.Plays f) :
    (watch L D).watch.LegalMoves r (L.run D f r w) := by
  apply Merge.legal (Frame.valid C f) (L.sync D f r w) (L.echo D f r w) (L.step D f r w)
  intro t l a x he hl hc
  have hz : stream C f t = .row l a x := ((L.sync D f r w) t F.key).symm.trans he
  have ht : C.boot ≤ t := by
    by_contra! hh
    rw [early f hh] at hz
    contradiction
  have hu := Frame.split ht
  have hh := (block C f (rank C t) (pos C t))
  rw [← hu,hz] at hh
  have hpos : pos C t = last C := (Tick.row.inj hh.symm).1.trans
    (Fin.ext (Nat.add_right_cancel (hl.trans (end_eq C).symm)))
  rw [hpos] at hu
  generalize rank C t = n at hu
  change t = Stop C C.boot n at hu
  subst t
  exact L.correct_at D f r w hf n hc l a x he hl hc

end Load

end Merge

end Attainable
end
