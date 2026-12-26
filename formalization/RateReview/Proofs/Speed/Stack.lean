module

public import RateReview.Proofs.Speed.Invariant

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

open Turing TM2

namespace Device
variable (D : Device)

abbrev Walk := D.reader.Walk
abbrev box (n a : ℕ) (l : List Letter) (y : D.State) (w : D.S) : D.Frame :=
  ⟨.drive (D.face y),n,a,0,l,y.stk,w⟩

theorem add {x y t} (h : D.Walk x y t) (a) (ha : D.allow a y) :
    D.Walk x (D.tick a y) (t+1) := .add _ h ha

theorem start (l : List Letter) (m) :
    D.Walk (D.initial (D.code l))
      (D.box (D.code l) m l (D.first (l++List.replicate m none)) D.blank)
      (m+1+l.length+1) := by
  let n := D.code l
  let x (i) : D.Frame := ⟨.measure,n,i,0,[],D.insert (List.replicate i none),D.blank⟩
  have hh (i) : D.Walk (D.initial n) (x i) i := by
    induction i with
    | zero =>
      have he : D.insert [] = D.blank := by simp [insert,Function.update_eq_self]; rfl
      simp only [x,List.replicate_zero,he]
      exact .refl _
    | succ i ih =>
      have he : D.tick .more (x i) = x (i+1) := by simp [tick,x,extend_input,List.replicate_succ]
      rw [← he]
      exact D.add ih _ rfl
  let y (r) : D.Frame :=
    ⟨.prepare,n,m,0,r,D.insert (r++List.replicate m none),D.blank⟩
  have hi (r : List Letter) : D.Walk (D.initial n) (y r) (m+1+r.length) := by
    induction r with
    | nil => exact D.add (hh m) .layout rfl
    | cons a r ih =>
      have he : D.tick (.letter a) (y r) = y (a::r) := by simp [tick,y,extend_input]
      rw [← he]
      exact D.add ih _ rfl
  have he : D.tick .start (y l) =
      D.box (D.code l) m l (D.first (l++List.replicate m none)) D.blank := by
    unfold tick box
    rw [first_stk]; rfl
  rw [← he]
  exact D.add (hi l) _ ⟨rfl,rfl⟩

theorem stack {w : D.S} {t} (n a l y) (hw : ∀ i, (w i).length ≤ t) :
    D.Walk (D.box n a l y D.blank) (D.box n a l y w) t := by
  induction t generalizing w with
  | zero =>
    have he : w = D.blank := funext fun i => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hw i))
    subst w; exact .refl _
  | succ t ih =>
    let v (i) := (w i).tail
    let r (i) := (w i).head?
    have hh : ∀ i, (v i).length ≤ t := by
      intro i; rw [show v i = (w i).tail from rfl,List.length_tail]
      have := hw i; omega
    have he : D.put r v = w := by
      funext i; unfold put r v; cases w i <;> rfl
    have hx := D.add (ih hh) (.write (D.face y) r) rfl
    simp only [tick,box,he] at hx
    exact hx

theorem one_step {x y : D.State} (h : TM2.step D.T.m x = some y)
    (n a l) {t} (ht : ∀ i, (x.stk i).length ≤ t) :
    D.Walk (D.box n a l x D.blank) (D.box n a l y D.blank) (t+1) := by
  rcases x with ⟨_|i,s,u⟩
  · contradiction
  let w : D.Tile := (i,s,D.cut u)
  let z : D.State := ⟨some i,s,u⟩
  have hv : ∀ k, (D.more u k).length ≤ t :=
    fun k => by rw [more,List.length_drop]; exact (Nat.sub_le _ _).trans (ht k)
  have hx := D.add (D.stack n a l z hv) (.apply w) ⟨rfl,D.exact_cut ..⟩
  have he := Option.some.inj (h.symm.trans (D.execute (v := D.more u) (a := w)
    rfl (D.exact_cut ..)))
  subst y
  exact hx

end Device

namespace Device
variable (D : Device)

theorem simulate {x : D.State} {l : List Letter} {t B} (h : D.run l t = some x)
    (hB : l.length + t*D.bound ≤ B) (n a r) :
    D.Walk (D.box n a r (D.first l) D.blank) (D.box n a r x D.blank) (t*(B+1)) := by
  induction t generalizing x with
  | zero =>
    rw [Nat.zero_mul,Option.some.inj ((D.run_zero l).symm.trans h)]
    exact .refl _
  | succ t ih =>
    rw [run_succ] at h
    rw [Nat.succ_mul] at hB
    rw [Nat.succ_mul]
    cases he : D.run l t with
    | none => rw [he] at h; contradiction
    | some y =>
      rw [he] at h
      have hh : l.length + t*D.bound ≤ B := by omega
      exact (ih he hh).trans (D.one_step (x := y) h n a r (fun i => (D.space he i).trans hh))

end Device

end Speed

end Attainable
end
