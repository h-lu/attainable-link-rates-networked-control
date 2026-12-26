module

public import RateReview.Proofs.Speed.Bound

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score


def divBit (t : ℕ × List ℕ) :=
  if t.1 = 0 then t else (t.1 / 2,t.2 ++ [t.1 % 2])

theorem divBits (t : ℕ) (x : ℕ × List ℕ) (h : x.1 ≤ t) :
    (divBit^[t] x).2 = x.2 ++ Nat.digits 2 x.1 := by
  induction t generalizing x with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ t ih =>
    rw [Function.iterate_succ_apply,ih _ (by unfold divBit; split <;> omega)]
    unfold divBit
    split
    · rfl
    next h =>
      rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero h)]
      simp

@[fun_prop] theorem pr_binary : Primrec binaryWord := by
  have hv : Primrec divBit := by unfold divBit; fun_prop
  have hi : Primrec (fun t : ℕ => divBit^[t] (t,[])) := by
    have hh : Primrec (fun t : ℕ => Nat.rec (motive := fun _ => ℕ × List ℕ) (t,([] : List ℕ)) (fun _ y => divBit y) t) :=
      Primrec.nat_rec' (h := fun _ p => divBit p.2) .id (.pair .id (.const _))
        (hv.comp (Primrec.snd.comp .snd))
    exact hh.of_eq fun t => by
      suffices ∀ n, Nat.rec (motive := fun _ => ℕ × List ℕ) (t,([] : List ℕ)) (fun _ y => divBit y) n = divBit^[n] (t,[])
        from this t
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',← ih]
  have hd : Primrec (Nat.digits 2) :=
    (Primrec.snd.comp hi).of_eq fun t => divBits t (t,[]) le_rfl
  unfold binaryWord
  fun_prop

@[fun_prop] theorem pr_abs : Primrec Int.natAbs :=
  (Primrec.nat_add.comp pr_pos pr_neg).of_eq fun _ => by omega

def reduced (x : Fraction) (z : ℤ × ℕ) :=
  0 < z.2 ∧ z.1 * (↑(x.2+1:ℕ):ℤ) = x.1*(z.2:ℤ) ∧
  ∀ k < z.2+1, (z.1.natAbs % k ≠ 0 ∨ z.2 % k ≠ 0 ∨ k = 1)

theorem reduced_iff (x : Fraction) (z) :
    reduced x z ↔ z = ((rat x).num,(rat x).den) := by
  have he : rat x = mkRat x.1 (x.2+1) := by
    simp [rat,Rat.mkRat_eq_divInt,Rat.divInt_eq_div]
  have hc : reduced x z ↔
      0 < z.2 ∧ mkRat z.1 z.2 = rat x ∧ z.1.natAbs.Coprime z.2 := by
    by_cases hz : 0 < z.2
    · rw [he,reduced,and_iff_right hz,and_iff_right hz,Rat.mkRat_eq_iff hz.ne' (Nat.succ_ne_zero _)]
      apply and_congr_right
      intro _
      simp only [ne_eq,← Nat.dvd_iff_mod_eq_zero]
      constructor
      · intro h
        apply Nat.coprime_of_dvd'
        intro k _ hk hl
        rw [((h k (Nat.lt_succ_of_le (Nat.le_of_dvd hz hl))).resolve_left (not_not.mpr hk)).resolve_left
          (not_not.mpr hl)]
      intro h k _
      by_cases hk : k ∣ z.1.natAbs
      · right
        by_cases hl : k ∣ z.2
        · exact .inr (Nat.eq_one_of_dvd_one (by
          rw [← h.gcd_eq_one]; exact Nat.dvd_gcd hk hl))
        exact .inl hl
      exact .inl hk
    simp [reduced,hz]
  rw [hc]
  constructor
  · rintro ⟨hz,h,hc⟩
    rw [← h,Rat.num_mkRat,Rat.den_mkRat,hc.symm.gcd_eq_one]
    simp [hz.ne']
  rintro rfl
  exact ⟨(rat x).den_pos,Rat.mkRat_self _,(rat x).reduced⟩

theorem normal : Computable (fun x : Fraction => ((rat x).num,(rat x).den)) := by
  have h : PrimrecPred (fun t : Fraction × ℤ × ℕ => reduced t.1 t.2) := by
    unfold reduced; fun_prop
  obtain ⟨f,hf,he⟩ := Dial.c_choice (R := reduced) h.computablePred
    (fun x => ⟨_,(reduced_iff ..).mpr rfl⟩)
  exact hf.of_eq fun x => (reduced_iff ..).mp (he x)

theorem toWord : Computable (fun x : Fraction => rationalWord (rat x)) := by
  have hh : Primrec (fun z : ℤ × ℕ =>
      [some (decide (z.1 < 0))] ++ binaryWord z.1.natAbs ++ binaryWord z.2) := by fun_prop
  apply (hh.to_comp.comp normal).of_eq
  intro x
  simp only [rationalWord]

def input {d} (a : RatVec d) := (List.ofFn fun i => rationalWord (rat (a i))).flatten

theorem c_input {d} : Computable (input (d := d)) := by
  exact Primrec.list_flatten.to_comp.comp (Computable.list_ofFn
    (f := fun (i : Fin d) (a : RatVec d) => rationalWord (rat (a i)))
    (fun i => toWord.comp (Necessity.pr_get i).to_comp))

end Speed

end Attainable
end
