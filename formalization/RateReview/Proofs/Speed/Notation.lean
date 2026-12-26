module

public import RateReview.Proofs.Speed.Device

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

open Turing TM2


variable {Y : Type} [Fintype Y]

def radix (Y : Type) [Fintype Y] := Fintype.card Y + 1

def tag (a : Y) := (Fintype.equivFin Y a).val + 1

def serial : List Y → ℕ :=
  List.foldr (fun a k => tag a + radix Y*k) 0

@[simp] theorem nil : serial ([] : List Y) = 0 := rfl

theorem push (a : Y) (l) : serial (a :: l) = tag a + radix Y*serial l := rfl

theorem append (l r : List Y) :
    serial (l++r) = serial l + (radix Y)^l.length*serial r := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.cons_append,push,push,ih,List.length_cons,pow_succ]; ring

theorem injective : Function.Injective (serial (Y := Y)) := by
  have lt (a : Y) : tag a < radix Y := Nat.succ_lt_succ (Fintype.equivFin Y a).isLt
  intro l
  induction l with
  | nil =>
    rintro (_|⟨a,l⟩) h
    · rfl
    rw [nil,push] at h
    unfold tag at h; omega
  | cons a l ih =>
    rintro (_|⟨b,r⟩) h
    · rw [nil,push] at h; unfold tag at h; omega
    rw [push,push] at h
    have he : tag a = tag b := by
      have := congrArg (· % radix Y) h
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lt _)] using this
    have hab := (Fintype.equivFin Y).injective (Fin.ext (Nat.succ.inj he))
    rw [he] at h
    rw [hab,ih (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel h))]

namespace Device

variable (D : Device)
def code (l : List Letter) := serial (l.map D.output.symm)
theorem decode : Function.Injective D.code := fun _ _ he =>
  List.map_injective_iff.mpr D.output.symm.injective (injective he)

theorem pr_code : Primrec D.code := by
  have h : Primrec (fun a : Letter => tag (D.output.symm a)) := Primrec.dom_finite _
  have he (l : List Letter) : D.code l =
      l.foldr (fun a k => tag (D.output.symm a) + radix (D.T.Γ D.T.k₁)*k) 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change tag _ + _ * D.code l = _
      rw [ih]; rfl
  rw [funext he]
  change Primrec (fun l : List Letter =>
    l.foldr (fun a k => tag (D.output.symm a) + radix (D.T.Γ D.T.k₁)*k) 0)
  apply PR.foldr (h := fun _ a k => tag (D.output.symm a) + radix (D.T.Γ D.T.k₁)*k)
    (.id) (.const _)
  exact PR.nadd.comp ((h.comp (Primrec.fst.comp .snd)).pair
    (Primrec.nat_mul.comp (Primrec.const _) (Primrec.snd.comp .snd)))

end Device

end Speed

end Attainable
end
