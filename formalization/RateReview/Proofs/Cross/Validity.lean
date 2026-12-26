module

public import RateReview.Proofs.Cross.Record

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

variable {d h : ℕ} {u : ℕ → Bill}

variable [Nonempty U] {W : Channel g Bool U 2 p}
    {tag : U → Pulse} {read : U → Bool}

variable {V : Type}

variable [Fintype A] {L : MovesAt g E A}

def Written (F : Pair g) (D : Law S A E) (out : A → Token.Symbol)
    (r : Inputs g Bool) (L : MovesAt g E A) :=
  ∀ t, (test F D out).watch.OK r L t

def track (F : Pair g) (L : MovesAt g E A) : Time := fun i => (L i (F.head false)).time

theorem follows (q : Pulse) : Frame.Follows q Frame.Tick.start := by
  cases q
  · exact .inl rfl
  rfl

theorem chronological (D : Law S A E) (out) (r) (hs : Sync L z) :
    (∀ t, Order (z t) (book F D out r L t (F.head false)).2.1.1) ↔ Frame.Valid z := by
  constructor
  · intro ho
    constructor
    · rcases ho 0 with h|⟨_,h,_⟩
      · exact h
      rw [book,Check.old] at h; contradiction
    intro t
    by_cases hn : z (t+1) = Frame.Tick.start
    · rw [hn]; exact follows _
    obtain ⟨q,hq,h⟩ := (ho (t+1)).resolve_left hn
    rw [before _ _ (by rw [hs]; exact hn),after,step] at hq
    change some (L t (F.head false)).time = some q at hq
    rw [hs] at hq
    rw [← Option.some.inj hq] at h; exact h
  intro hv t
  by_cases hn : z t = Frame.Tick.start
  · exact .inl hn
  cases t with
  | zero => exact .inl hv.first
  | succ t =>
    refine .inr ⟨_,?_,hv.step t⟩
    rw [before _ _ (by rw [hs]; exact hn),after,step]
    exact congrArg some (hs t _)

theorem examine (D : Law S A E) (out) (hs : Sync L z) (he : Echo F r L z) (t) :
    Examine D out (z t) (book F D out r L t F.pivot).2.1.2.1
      (book F D out r L t (F.head false)).2.1.2.2 (L t (F.head false)) (L t (F.head true))
      (raw F r t false) (raw F r t true) ↔
    Examine D out (z t) (status F z r t) (past F z L t)
      (L t (F.head false)) (L t (F.head true)) (raw F r t false) (raw F r t true) := by
  by_cases hn : z t = Frame.Tick.start
  · simp [Examine,hn,Frame.Tick.start]
  rw [before _ _ (by rw [hs]; exact hn),before _ _ (by rw [hs]; exact hn),
    gate D out hs he,saved D out r hs]

theorem verified (hs : Sync L z) :
    Written F D out r L ↔ Frame.Valid z ∧ Echo F r L z ∧ Tests F D out r L z := by
  simp only [Written,Check.ok]
  change (∀ t, accept F D out (book F D out r L t)) ↔ _
  have hs' (t v) : (book F D out r L t v).1.time = z t := hs t v
  simp only [accept,hs',forall_and]
  constructor
  · rintro ⟨_,he,ho,h⟩
    exact ⟨(chronological D out r hs).mp ho,he,fun t => (examine D out hs he t).mp (h t)⟩
  rintro ⟨hv,he,h⟩
  exact ⟨fun _ _ => trivial,he,(chronological D out r hs).mpr hv,
    fun t => (examine D out hs he t).mpr (h t)⟩

theorem synchronized (h : Written F D out r L) : Sync L (track F L) :=
  fun t => ((Check.ok _ _ _ _).mp (h t)).1

end Cross

end Attainable
end
