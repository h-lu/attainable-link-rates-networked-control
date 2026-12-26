module

public import RateReview.Proofs.Fan.Scheme

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Fan
open Effective Grid Wire Design Signal Storage Library Probe Guard Branch

variable {g : Net} {p : Plant} {e o : Link g} {s : Protocol p} {t i k N : ℕ}
namespace Load
variable {S A : Type} {E : Screen S} {F : Fork g} (L : Load F A) (D : Law S A E)
  (f : ℕ → A) [Fintype A]

open Branch.Plan
variable (w : Channel g (Link g) (U g A E 2) 2 p) (r : Inputs g (Link g))


def stateAt (L : Load F A) (D : Law S A E) (f : ℕ → A) (r : Inputs g (Link g))
    (v : Site g) := (listener F v).state (feed D f) (L.mail D f r v)

theorem answered (i : ℕ) (v : Site g) :
    w.moves (L.protocol D f w) r i v = (L.stateAt D f r v (i+1)).2 := by
  rw [outcome,stateAt,Reader.state_succ]

omit [Fintype A] in
theorem index (e) (he : e = F.a ∨ e = F.b) (hs : selected F (dst F.hg e) = e) (i) :
    (L.stateAt D f r (dst F.hg e) (i+1)).1 - 1 =
      cursor (read r 0 F e) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hh := L.copy_bit D f r e he (i+1)
    rw [stateAt,Reader.state_succ]
    change Probe.update (i+1) (L.stateAt D f r (dst F.hg e) (i+1)).1
      (true && decide (((L.mail D f r (dst F.hg e) (i+1)) (selected F (dst F.hg e))).val=2))
      -1 = _
    have he' : src F.hg e = F.key := by rcases he with rfl | rfl; rfl; exact F.same
    rw [Bool.true_and,hs,hh,he',cursor,read,Nat.zero_add,Probe.update,Probe.update]
    split
    · simp
    · exact ih

theorem views (e) (he : e = F.a ∨ e = F.b) (hs : selected F (dst F.hg e) = e) (i : ℕ) :
    (w.moves (L.protocol D f w) r (i+1) (dst F.hg e)).cell =
      answer D f (read r 0 F e) i := by
  have h := L.index D f r e he hs (i+1)
  rw [stateAt,Reader.state_succ] at h
  rw [outcome,Probe.answer,← h]
  rfl

theorem lawful (h : D.Plays f) :
    (watch L D).watch.LegalMoves r (w.moves (L.protocol D f w) r) := by
  let u := w.moves (L.protocol D f w) r
  have he (i v) : (u i v).z.1 = launch f i := congrArg Prod.fst (L.signal D f w r i v)
  have hx (i) : (u (i+1) F.left).cell = answer D f (read r 0 F F.a) i :=
    L.views D f w r F.a (.inl rfl) (by simp [selected,Fork.left]) i
  have hy (i) : (u (i+1) F.right).cell = answer D f (read r 0 F F.b) i :=
    L.views D f w r F.b (.inr rfl) (ite_eq_right F.diff) i
  apply legal (fun v => he 0 v) (fun t v => by rw [he,launch]; simp) (L.reports D f w r)
  intro t a ha
  rw [he,launch,Option.some.injEq] at ha
  subst a
  have hm : memory L D r u (t+1+1) = compareAt (read r 0 F F.a) (read r 0 F F.b) (t+1) := by
    have hs : Segment (fun i => (u i F.key).z.1) 0 (t+1) f :=
      ⟨he 0 _,fun i _ => by rw [Nat.zero_add]; exact he (i+1) _⟩
    simpa only [Nat.zero_add] using compares (r := r) (L := L) (D := D) hs le_rfl
  have hp : past F (u t) = old f (answer D f (read r 0 F F.a)) t := by
    rw [past,he]
    cases t with
    | zero => rfl
    | succ i => rw [hx]; rfl
  rw [hp,hx,hy,hm]
  exact honest h t _ _

end Load

end Fan

end Attainable
end
