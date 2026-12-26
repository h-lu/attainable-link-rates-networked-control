module

public import RateReview.Proofs.Finite.Reach

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Automata
open Effective


abbrev Verification := Fraction × Fraction × ℕ

def formalTable (p : Plant) (z : Devices × ℕ) :=
  initial (output p z.1) (limit p z.2)

def safeTable (p : Plant) (z : Devices × ℕ × Fraction) :=
  safeAtBound (p,formalTable p (z.1,z.2.1),z.2)

def nominal (p : Plant) (z : Devices × ℕ) := safeTable p (z.1,z.2,(1,0))

def cert (p : Plant) (z : Devices × Verification) :=
  let r := z.2.1
  let δ := z.2.2.1
  let n := z.2.2.2
  goodRadius .reserve r ∧ positiveF δ ∧ packingTest (p,memSize p z.1,δ,n) ∧
    safeTable p (z.1,n+1,QE.addF r δ)

@[fun_prop] theorem pr_formalTable :
    Primrec (fun z : Plant × Devices × ℕ => formalTable z.1 z.2) := by
  unfold formalTable; fun_prop

@[fun_prop] theorem pr_safeTable :
    PrimrecPred (fun z : Plant × Devices × ℕ × Fraction => safeTable z.1 z.2) := by
  unfold safeTable; fun_prop

@[fun_prop] theorem pr_nominal :
    PrimrecPred (fun z : Plant × Devices × ℕ => nominal z.1 z.2) := by
  unfold nominal; fun_prop

@[fun_prop] theorem pr_cert :
    PrimrecPred (fun z : Plant × Devices × Verification => cert z.1 z.2) := by
  unfold cert; fun_prop

variable {p : Plant} {D : Devices}

theorem safeTable_iff (hp : Valid p) (n : ℕ) (r : Fraction) :
    safeTable p (D,n,r) ↔ SafeThrough p (protocol p D) (rat r) n :=
  (agree_initial _ n (output p D)).safe hp _

theorem nominal_iff (hp : Valid p) :
    (∀ n, nominal p (D,n)) ↔ Safe p .base (protocol p D) := by
  simp only [nominal,safeTable_iff hp,Safe,Radius,SafeAt,legal p D hp,true_and]
  simp [rat]

theorem cert_sound (hp : Valid p) {w : Verification} (h : cert p (D,w)) :
    Safe p .reserve (protocol p D) := by
  obtain ⟨r,δ,n⟩ := w
  obtain ⟨hr,hδ,hpack,hs⟩ := h
  have hd : 0 < rat δ := hδ
  have hp' := (packing_iff p (memSize p D) δ n hd.le).mp hpack
  have hs' := (safeTable_iff (D := D) hp (n+1) (QE.addF r δ)).mp hs
  rw [QE.rat_addF,Rat.cast_add] at hs'
  exact ⟨rat r,hr,legal p D hp,packed_safe hp (tracker p D)
    (le_trans zero_le_one (Radius.one_le (τ := .reserve) hr)) (Rat.cast_nonneg.mpr hd.le) hp' hs'⟩

theorem cert_iff (hp : Valid p) :
    (∃ w, cert p (D,w)) ↔ Safe p .reserve (protocol p D) := by
  refine ⟨fun ⟨_,h⟩ => cert_sound hp h,?_⟩
  intro h
  obtain ⟨q,hq,hs⟩ := h.rational
  obtain ⟨s,hs₁,hss⟩ := exists_rat_btwn (show 1 < (q : ℝ) from hq)
  obtain ⟨r,rfl⟩ := fraction_surj s
  obtain ⟨δ,hδ⟩ := fraction_surj (q-rat r)
  have hd : 0 < rat δ := hδ.symm ▸ sub_pos.mpr (Rat.cast_lt.mp hss)
  obtain ⟨n,hn⟩ := packed_exists hp (memSize p D) (Rat.cast_pos.mpr hd)
  refine ⟨(r,δ,n),hs₁,hd,(packing_iff _ _ _ _ hd.le).mpr hn,?_⟩
  apply (safeTable_iff hp _ _).mpr
  rw [QE.rat_addF,hδ,add_sub_cancel]
  exact hs.2 _

end Automata

end Attainable
end
