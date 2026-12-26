module

public import RateReview.Proofs.Rhythm.Intervals

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rhythm
open Effective QE Grid Necessity Reel

variable {d : ℕ} {i : Fin d} {k m t n a : ℕ} {q : RatVec d}

variable {x : Vec d} {f : Tape d} {B : Amount} {X : Kind}

namespace Scene
variable (S : Scene f)

def budget (L b : Amount) (m : ℕ) :=
  2*(b m+2) + S.first (L m+(b m+2)*2^(m+1))

theorem cap (hx : 0 ≤ x) (he : ∀ i, S.E i) {L b : Amount}
    (hh : ∀ m, S.Near x m (L m) (b m)) : Cap f x (S.budget L b) := by
  intro m i a n
  apply paste_one hx
  exact fun _ _ ht => S.after (hh m) he ht i _

theorem c_budget (hs : Computable S.first) {L b : Amount} (hl : Computable L) (hb : Computable b) :
    Computable (S.budget L b) := by
  let z := fun y : ℕ × ℕ × ℕ => y.1+(y.2.1+2)*2^(y.2.2+1)
  have hz : Primrec z := by unfold z; fun_prop
  have hh : Primrec fun y : ℕ × ℕ => 2*(y.1+2)+y.2 := by fun_prop
  exact hh.to_comp.comp (hb.pair (hs.comp (hz.to_comp.comp (hl.pair (hb.pair .id)))))

theorem rates (hx : 0 ≤ x) (he : ∀ i, S.E i) {L b : Amount}
    (hh : ∀ m, S.Near x m (L m) (b m))
    (hc : X = .D → Computable S.first ∧ Computable L ∧ Computable b) :
    Achieves X f x :=
  ⟨_,S.cap hx he hh,fun h => S.c_budget (hc h).1 (hc h).2.1 (hc h).2.2⟩

end Scene

end Rhythm

end Attainable
end
