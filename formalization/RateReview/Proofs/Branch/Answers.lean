module

public import RateReview.Proofs.Branch.Scheme

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Branch
open Effective Grid Wire Design Signal Storage Library Probe Guard

variable {g : Net} {S A : Type} {E : Screen S} {P n : ℕ} {p : Plant}

namespace Plan
variable {T : Tree g} (L : Plan T A P) (D : Law S A E) (f : ℕ → A) [Fintype A]

variable (w : Channel g (K P) (U g A E P) P p) (r : Inputs g (K P))


def stateAt (L : Plan T A P) (D : Law S A E) (f : ℕ → A) (r : Inputs g (K P))
    (v : Site g) := (listener T v).state (feed D f) (L.mail D f r v)

theorem answered (i : ℕ) (v : Site g) :
    w.moves (L.protocol D f w) r i v = (L.stateAt D f r v (i+1)).2 := by
  rw [outcome,stateAt,Reader.state_succ]

omit [Fintype A] in
theorem index (e) (he : T.branch e) (hs : selected T (dst T.hg e) = e) (i) :
    (L.stateAt D f r (dst T.hg e) (i+1)).1 - 1 =
      cursor (stream r 0 (src T.hg e)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hh := L.copy_bit D f r e he (i+1)
    rw [stateAt,Reader.state_succ]
    change Probe.update (i+1) (L.stateAt D f r (dst T.hg e) (i+1)).1
      (true && decide (((L.mail D f r (dst T.hg e) (i+1)) (selected T (dst T.hg e))).val=2))
      -1 = _
    rw [Bool.true_and,hs,hh,cursor,stream,Nat.zero_add,Probe.update,Probe.update]
    split
    · simp
    · exact ih

theorem views (e) (he : T.branch e) (hs : selected T (dst T.hg e) = e) (i : ℕ) :
    (w.moves (L.protocol D f w) r (i+1) (dst T.hg e)).cell =
      answer D f (stream r 0 (src T.hg e)) i := by
  have h := L.index D f r e he hs (i+1)
  rw [stateAt,Reader.state_succ] at h
  rw [outcome,Probe.answer,← h]
  rfl

theorem together (i : ℕ) :
    (w.moves (L.protocol D f w) r (i+1) T.center).pair =
      ((w.moves (L.protocol D f w) r i T.center).pair).step
        (digit (r (i+1) T.key)) (digit (r (i+1) T.aux)) := by
  have hb := L.copy_bit D f r T.b (Or.inr (.inl rfl)) (i+1)
  have hd := L.copy_bit D f r T.d (Or.inr (.inr (.inr rfl))) (i+1)
  rw [T.ab] at hb
  rw [T.cd,← T.join] at hd
  rw [outcome,answered,← hb,← hd]
  rfl

theorem compares (i) :
    (w.moves (L.protocol D f w) r i T.center).pair =
      compareAt (stream r 0 T.key) (stream r 0 T.aux) i := by
  induction i with
  | zero => rw [answered]; rfl
  | succ i ih =>
    rw [together,ih,compare_succ]
    simp only [stream,Nat.zero_add]

theorem lawful (h : D.Plays f) :
    (L.test D).watch.LegalMoves r (w.moves (L.protocol D f w) r) := by
  let u := w.moves (L.protocol D f w) r
  have he (i v) : (u i v).z.1 = launch f i := congrArg Prod.fst (L.signal D f w r i v)
  have hx (i) : (u (i+1) T.left).cell = answer D f (stream r 0 T.key) i :=
    L.views D f w r T.a (.inl rfl) (by simp [selected,Tree.left]) i
  have hy (i) : (u (i+1) T.right).cell = answer D f (stream r 0 T.aux) i := by
    have hn : T.right ≠ T.left := fun he => T.far _ he rfl
    exact L.views D f w r T.c (.inr (.inr (.inl rfl)))
      (ite_eq_right (show dst T.hg T.c ≠ T.left from hn)) i
  apply watch (fun v => he 0 v) (fun t v => by rw [he,launch]; simp) (L.reports D f w r)
  intro t a ha
  rw [he,launch,Option.some.injEq] at ha
  subst a
  have hm : memory T (u t) = (u t T.center).pair := by
    rw [memory,he]
    cases t with
    | zero => simp only [launch,ite_true]; exact (L.compares D f w r 0).symm
    | succ i => simp [launch]
  have hp : past T (u t) = old f (answer D f (stream r 0 T.key)) t := by
    rw [past,he]
    cases t with
    | zero => rfl
    | succ i => rw [hx]; rfl
  change condition T D _ (u t) (u (t+1))
  constructor
  · have hr := L.reports D f w r (t+1)
    change L.Report _ (u (t+1)) at hr
    rw [hm,digit_copy (e := T.b) (.inr (.inl rfl)) hr,
      digit_copy (e := T.d) (.inr (.inr (.inr rfl))) hr,T.ab,T.cd]
    exact L.together D f w r t
  rw [hp,hx,hy,show (u (t+1) T.center).pair = _ from L.compares D f w r _]
  exact honest h t _ _

end Plan

end Branch

end Attainable
end
