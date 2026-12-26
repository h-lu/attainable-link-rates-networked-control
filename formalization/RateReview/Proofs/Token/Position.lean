module

public import RateReview.Proofs.Token.Stages

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Token
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}
    {T : ℕ × List ℕ → Prop} {X : Kind}

variable {A : Type} {p : A → Symbol} {u : ℕ → Option A} {v : ℕ → A}
    {w : Trace} {e d : Bool} {δ : ℝ}

variable {z : ℕ → ℕ → ℕ} {s : ℕ}

theorem tile_eq (f n j) (hi : i < n+2) :
    tile n f ((n+2)*j+i) = (f j, kind n i) := by
  rw [tile,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem site_succ (n s j) : site n s (j+1) = site n s j+(n+2) := by
  rw [site,site,Nat.mul_succ,Nat.add_assoc]

theorem room (hj : j ≤ s) (hi : i < n+2) : (n+2)*j+i < width n s := by
  have he := Nat.mul_le_mul_left (n+2) hj
  unfold width; rw [Nat.mul_succ]; omega

theorem slot (z : ℕ → ℕ → ℕ) (hj : j ≤ s) (hi : i < n+2) :
    write n z (site n s j + i) = some (Ternary.word (z s) j,kind n i) := by
  rw [site,Nat.add_assoc,inside (room hj hi),tile_eq _ _ _ hi]

theorem whole (n z) (hj : j ≤ s) : Block (write n z) (site n s j) n (Ternary.word (z s) j) := by
  refine ⟨slot z hj (by omega : 0 < n+2),fun r hr => ?_,?_⟩
  · rw [Nat.add_assoc,slot z hj (by omega : r+1<n+2),kind,ite_eq_right (by omega),
      ite_eq_right (by omega)]
  rw [Nat.add_assoc,slot z hj (by omega : n+1<n+2),kind,ite_eq_right (by omega),ite_eq_left rfl]

theorem locate {y : Stamp} (hw : write n z t = some y) :
    ∃ s j i, j ≤ s ∧ i < n+2 ∧ t = site n s j+i ∧ y = (Ternary.word (z s) j,kind n i) := by
  let s := stage n t
  have hu := stage_upper n t
  have hl := stage_lower n t
  let v := t-startAt n s
  have ht : t = startAt n s+v := by unfold v s; omega
  have hi : v < width n s := by
    by_contra! hh
    rw [start_next] at hu
    have he : t = startAt n s+width n s := by unfold v s at *; omega
    rw [he,reset] at hw; contradiction
  let q := n+2
  have hb : v/q ≤ s := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr
    (by rw [Nat.mul_comm]; exact hi))
  have hr := Nat.mod_lt v (show 0 < q by omega)
  have he : t = site n s (v/q)+v%q := by
    rw [site,Nat.add_assoc,show (n+2)*(v/q)+v%q = v by
      exact (Nat.div_add_mod _ _).trans rfl]
    exact ht
  rw [he,slot z hb hr] at hw
  exact ⟨_,_,_,hb,hr,he,(Option.some.inj hw).symm⟩

theorem timed (n z) : Timed n (write n z) := by
  intro t e he
  obtain ⟨s,j,i,hj,hi,rfl,h⟩ := locate he
  obtain ⟨rfl,hf⟩ := Prod.mk.inj h
  have hh : i=n+1 := by unfold kind at hf; split_ifs at hf <;> first | assumption | contradiction
  rw [hh,← Nat.add_assoc]
  exact ⟨_,rfl,whole n z hj⟩

theorem from_site (h : Block (write n z) a m e) :
    m=n ∧ ∃ s j, j ≤ s ∧ a = site n s j := by
  obtain ⟨s,j,i,hj,hi,rfl,he⟩ := locate h.first
  obtain ⟨rfl,hb⟩ := Prod.mk.inj he
  have hi' : i=0 := by unfold kind at hb; split_ifs at hb <;> first | assumption | contradiction
  subst i
  refine ⟨?_,_,_,hj,rfl⟩
  have hh := whole n z hj
  rcases lt_trichotomy m n with hl|hl|hl
  · have := h.last.symm.trans (hh.body _ hl)
    simp [finish,rest] at this
  · exact hl
  have := hh.last.symm.trans (h.body _ hl)
  simp [finish,rest] at this

theorem consecutive (n z t) : next (write n z t) (write n z (t+1)) := by
  cases h : write n z t with
  | none => cases write n z (t+1) <;> trivial
  | some y =>
    obtain ⟨s,j,i,hj,hi,rfl,rfl⟩ := locate h
    rw [Nat.add_assoc]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hl
    · rw [← site_succ]
      rcases hj.eq_or_lt with rfl|hj
      · rw [at_end,reset]; trivial
      rw [(whole n z hj).first,next,ite_eq_left (by simp [kind])]
    rw [slot z hj (by omega : i+1<n+2),next]
    have ha : kind n i ≠ finish := by simp [kind,hl.ne]; split <;> decide
    have hb : kind n (i+1) ≠ birth := by simp [kind]; split <;> decide
    rw [ite_eq_right ha]; exact ⟨hb,rfl⟩

theorem count (hj : j ≤ s) (hu : ∀ i < (n+2)*k, write n z (site n s j+i) ≠ none) :
    j+k ≤ s+1 := by
  by_contra! h
  let i := (n+2)*(s+1-j)
  have hi : i < (n+2)*k := index_lt (by omega : s+1-j<k)
  apply hu i hi
  rw [site,Nat.add_assoc,show (n+2)*j + i = width n s by
    rw [show i = _ from rfl,← Nat.mul_add,Nat.add_sub_of_le (by omega)]; rfl,reset]

theorem legal (S : Ternary.Samples T X n) : good T (write n S.data) := by
  refine ⟨consecutive _ _,?_⟩
  intro a r k e hb hu
  obtain ⟨rfl,s,j,hj,rfl⟩ := from_site hb
  have hk := count hj hu
  have he : initial (scan (write r S.data) (site r s j) r) k =
      initial (fun t => Ternary.word (S.data s) (j+t)) k := by
    apply initial_congr
    intro i hi
    rw [scan,show site r s j+(r+2)*i = site r s (j+i) by rw [site,site,Nat.mul_add,Nat.add_assoc],
      (whole r S.data (show j+i ≤ s by omega)).first]
    rfl
  rw [he]
  exact Ternary.factor (fun i hi => S.valid s _ (by omega)) j

end Token

end Attainable
end
