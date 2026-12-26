module

public import RateReview.Proofs.Speed.Local

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

open Turing TM2


abbrev Letter := Option Bool

structure Device where
  T : FinTM2
  input : T.Γ T.k₀ ≃ Letter
  output : T.Γ T.k₁ ≃ Letter
  finite : ∀ k, Finite (T.Γ k)

attribute [scoped instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace Device
variable (D : Device)

instance symbol (k) : Fintype (D.T.Γ k) := @Fintype.ofFinite _ (D.finite k)

abbrev S := Stacks D.T.Γ
abbrev State := Cfg D.T.Γ D.T.Λ D.T.σ
abbrev Face := Option D.T.Λ × D.T.σ
def face (x : D.State) : D.Face := (x.l,x.var)
def origin : D.Face := (some D.T.main,D.T.initialState)
def stop : D.Face := (none,D.T.initialState)
def first (l : List Letter) : D.State := initList D.T (l.map D.input.symm)
def last (l : List Letter) : D.State := haltList D.T (l.map D.output.symm)

def insert (l : List Letter) : D.S :=
  Function.update (fun _ => []) D.T.k₀ (l.map D.input.symm)

theorem first_stk (l) : (D.first l).stk = D.insert l := by
  funext i
  by_cases hi : i = D.T.k₀
  · subst i; simp [first,initList,insert]
  simp [first,initList,insert,hi]

theorem last_stk (l) : (D.last l).stk D.T.k₁ = l.map D.output.symm := by
  simp [last,haltList]

def bound := ∑ i, depth (D.T.m i)

theorem le_bound (i) : depth (D.T.m i) ≤ D.bound :=
  Finset.single_le_sum (f := fun i => depth (D.T.m i)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _)

abbrev Chunk (i) := {l : List (D.T.Γ i) // l.length ≤ D.bound}

instance chunk (i) : Fintype (D.Chunk i) := by
  let f (l : D.Chunk i) (j : Fin D.bound) := l.val[j.val]?
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply List.ext_getElem?
    intro j
    by_cases hj : j < D.bound
    · exact congrFun h ⟨j,hj⟩
    rw [List.getElem?_eq_none (x.property.trans (le_of_not_gt hj)),
      List.getElem?_eq_none (y.property.trans (le_of_not_gt hj))]
  exact Fintype.ofInjective f hf

abbrev Tile := D.T.Λ × D.T.σ × (∀ i, D.Chunk i)
abbrev Row := ∀ i, Option (D.T.Γ i)

def cut (u : D.S) (i) : D.Chunk i := ⟨(u i).take D.bound,by simp⟩
def more (u : D.S) : D.S := fun i => (u i).drop D.bound

def src (a : D.Tile) : D.Face := (some a.1,a.2.1)
def pre (a : D.Tile) : D.S := fun i => (a.2.2 i).val
def after (a : D.Tile) : D.State := stepAux (D.T.m a.1) a.2.1 (D.pre a)
def active (a : D.Tile) (u v : D.S) :=
  u = concat (D.pre a) v ∧ Covers (D.pre a) v D.bound

theorem exact_cut (u : D.S) (i s) : D.active (i,s,D.cut u) u (D.more u) := by
  constructor
  · funext k
    exact (List.take_append_drop _ _).symm
  intro k
  by_cases hh : D.bound ≤ (u k).length
  · exact .inl (by simp [pre,cut,hh])
  exact .inr (by simp [more,(lt_of_not_ge hh).le])

theorem execute {x : D.State} {a : D.Tile} {v : D.S}
    (hf : D.face x = D.src a) (ha : D.active a x.stk v) :
    step D.T.m x = some (extra (D.after a) v) := by
  rcases x with ⟨l,s,u⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
  obtain ⟨he,h⟩ := ha
  change u = _ at he
  subst u
  exact congrArg some (local_step _ _ (h.smaller (D.le_bound a.1)))

end Device

end Speed

end Attainable
end
