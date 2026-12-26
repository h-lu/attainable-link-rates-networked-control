module

public import RateReview.Proofs.Rates.Stages

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

namespace Description
variable (D : Description d β fast)

variable {D} {F : D.Cuts} {G : Grant K} {t : ℕ} {a : ℕ → ℕ}
  {B : Amount} {f : Tape d} (S : Scene f)
  (hw : Cap f x B) (he : ∀ k, S.E k)
  (hb : ∀ k, S.band k = stage F t j k (a k))
  (ha : ∀ k, select F G t j k (a k))

include hw he hb

include ha in
theorem lower_fast (hf : fast = true) : D.target j ≤ x := by
  intro i
  rw [D.simple hf]
  apply ciSup_le
  intro s
  by_contra! h
  obtain ⟨m,hm⟩ := Ledger.tolerance_small (sub_pos.mpr h)
  let k := s+B m*2^m
  have hh := S.floor hw (he k) i m (by unfold k; omega)
  rw [hb] at hh
  have hl := (late F G t hf (ha k) (Nat.le_add_right _ _) i).trans hh
  linarith

theorem lower_slow (hf : fast = false) : D.target j ≤ x := by
  intro i
  by_contra! h
  let ε := (D.target j i - x i)/2
  have hp : 0 < ε := by unfold ε; linarith
  obtain ⟨m,hm⟩ := Ledger.tolerance_small hp
  let l := B m*2^m
  obtain ⟨s,hs⟩ := F.reaches j l i hp
  let k := normal l s
  have hh := S.ceiling hw (he k) i m
  rw [hb,ordinary F t hf] at hh
  have hx := hh (Nat.succ_pos _) (Nat.le_succ l)
  dsimp only at hx
  rw [point_high] at hx
  have hl := (le_max_right ..).trans hx
  have hu := hs k (delay l s)
  unfold k at hu
  unfold ε at *
  linarith

include ha in
theorem lower : D.target j ≤ x := by
  rcases Bool.eq_false_or_eq_true fast with hf|hf
  · exact lower_fast S hw he hb ha hf
  · exact lower_slow S hw he hb hf

include ha in
theorem excludes (hf : fast = false) (hu : IsUpperSet K)
    (hx : x ∉ interior K) (hc : Computable B) : False := by
  let g (i : ℕ) := B (t+i+2)*2^(t+i+2)
  have hn : Computable (fun i => t+i+2) := by clear * - t; fun_prop
  have hp : Computable (fun i => 2^(t+i+2) : ℕ → ℕ) := by clear * - t; fun_prop
  have hg : Computable g := PR.nmul.to_comp.comp
    ((hc.comp hn).pair hp)
  apply no_bounds hg
  intro i s hs
  by_contra! h
  let k := alert i s
  have hkm : g i ≤ k+1 := by
    have hh := delay i s
    unfold k alert; omega
  have hm : ∃ u, x u ≤ point (price F t j k (a k)) u := by
    by_contra! h
    obtain ⟨z,hz,hr⟩ := licensed F G t hu (ha k)
    exact hx (Ledger.strict hu hz (fun u => by linarith [hr u,h u,tolerance_pos (t+k)]))
  obtain ⟨u,hux⟩ := hm
  have hh := S.ceiling hw (he k) u (t+i+2)
  unfold k at hh hux
  rw [hb,special F t hf hs] at hh
  have hh' := hh (Nat.succ_pos _) hkm
  simp only [point_bump,Slow.tol_half] at hh'
  linarith [tolerance_pos (t+i)]

end Description

end Rates

end Attainable
end
