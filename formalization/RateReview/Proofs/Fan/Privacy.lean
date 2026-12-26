module

public import RateReview.Proofs.Realize.Range

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Fan
open Effective Grid Wire Design Signal Storage Library Probe Guard Branch

variable {g : Net} {p : Plant} {e o : Link g} {s : Protocol p} {t i k N : ℕ}

variable {K U : Type} [Fintype K] [Fintype U] [Nonempty U]
  (w : Channel g K U 2 p) {read : U → Bool} {j : K}
  {r r' : Inputs g K}

def Outside (hg : GraphOK g) (e : Link g) (r r' : Inputs g K) (t : ℕ) :=
  ∀ i ≤ t, ∀ v, v ≠ src hg e → r i v = r' i v

theorem third {m n l : ℕ} (hm : 1 ≤ m ∧ m ≤ 2) (hn : 1 ≤ n ∧ n ≤ 2)
    (hl : 1 ≤ l ∧ l ≤ 2) (ha : m ≠ l) (hb : n ≠ l) : m = n := by omega

omit [Nonempty U] in
theorem range (hl : Legal p s) (r t e) :
    1 ≤ w.packet s r t e ∧ w.packet s r t e ≤ 2 :=
  (w.packet_ok hl r t e).imp_right fun h =>
    (h.trans (hl.1 _ _).2).trans_eq (w.common.2 _)

theorem same_move (he : Wire.Unique g e) (ho : Outside w.graphOK e r r' t)
    (hp : ∀ i ≤ t, w.packet s r i e = w.packet s r' i e) :
    w.moves s r t (dst w.graphOK e) = w.moves s r' t (dst w.graphOK e) := by
  apply w.moves_congr
  intro i hi f hf
  by_cases ha : src w.graphOK f = src w.graphOK e
  · have hh := he f (Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hf))
    rw [hh]; exact hp i hi
  exact w.packet_congr _ (fun l hl => ho l (hl.trans hi) _ ha)

theorem saturated (hl : Legal p s) (he : Wire.Unique g e)
    (ha : ∀ u i, read (w.moves s u i (dst w.graphOK e)) = u i (src w.graphOK e) j)
    (ho : Outside w.graphOK e r r' t)
    (hb : ∀ i ≤ t, r i (src w.graphOK e) j = r' i (src w.graphOK e) j) :
    w.moves s r t (dst w.graphOK e) = w.moves s r' t (dst w.graphOK e) := by
  apply same_move w he ho
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let u : Inputs g K := fun n v =>
      if n=i ∧ v = src w.graphOK e then (fun _ => !r i v j) else r n v
    have hu : Outside w.graphOK e r u i := fun l _ v hv => by simp [u,hv]
    have hv : Outside w.graphOK e r' u i := fun l hh v h => (ho l (hh.trans hi) v h).symm.trans
      (hu l hh v h)
    have hx (l) (hh : l < i) : w.packet s r l e = w.packet s u l e :=
      w.packet_congr _ (fun k hk => by simp [u,(hk.trans_lt hh).ne])
    apply third (range w hl _ _ _) (range w hl _ _ _) (range w hl u i e)
    · intro h
      have he' := same_move w (s := s) he hu (fun l hh =>
        hh.eq_or_lt.elim (fun he' => he'.symm ▸ h) (hx _))
      have hm := congrArg read he'
      rw [ha,ha] at hm
      simp [u] at hm
    intro h
    have he' := same_move w (s := s) he hv (fun l hh =>
      hh.eq_or_lt.elim (fun he' => he'.symm ▸ h)
        (fun h' => (ih l h' (h'.le.trans hi)).symm.trans (hx l h')))
    have hm := congrArg read he'
    rw [ha,ha,← hb i hi] at hm
    simp [u] at hm

end Fan

end Attainable
end
