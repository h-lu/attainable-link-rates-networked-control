module

public import RateReview.Proofs.Schedule.Graph

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Schedule
open Effective Automata


variable {p : Plant} {d : ℕ} {P Q : Program} {i t n : ℕ} {r δ : ℝ}

def Fine (p : Plant) (δ : ℝ) (c : State p → ℕ) :=
  (range c).Finite ∧ ∀ x ∈ target p, ∀ y ∈ target p, c x = c y → dist x y ≤ δ

theorem fine_exists (hp : Valid p) (hδ : 0 < δ) : ∃ c, Fine p δ c := by
  have hc : IsCompact (target p) := hp.2.2.2.2.2.2.2
  obtain ⟨s,_,hs,hcov⟩ := hc.finite_cover_balls (half_pos hδ)
  let := hs.fintype
  let e := Fintype.equivFin s
  have h (x : target p) : ∃ a : s, dist x.val a.val < δ/2 := by
    obtain ⟨a,ha,ha'⟩ := mem_iUnion₂.mp (hcov x.property)
    exact ⟨⟨a,ha⟩,ha'⟩
  choose f hf using h
  let c := fun x => if h : x ∈ target p then (e (f ⟨x,h⟩)).val else 0
  refine ⟨c,(finite_Iic (Fintype.card s)).subset ?_,fun x hx y hy he => ?_⟩
  · rintro _ ⟨x,rfl⟩
    change c x ≤ _
    unfold c
    split
    · exact (Fin.isLt _).le
    · exact Nat.zero_le _
  · simp only [c,dite_eq_left hx,dite_eq_left hy] at he
    have he' : f ⟨x,hx⟩ = f ⟨y,hy⟩ := e.injective (Fin.ext he)
    apply (dist_triangle_right _ _ (f ⟨x,hx⟩).val).trans
    exact (add_lt_add (hf ⟨x,hx⟩) (by rw [he']; exact hf ⟨y,hy⟩)).le.trans_eq (add_halves δ)

def Seen (p : Plant) (d : ℕ) (P : Program) (R : ℝ) (i : ℕ) (s : Memory p d)
    (z : State p) := ∃ w y, Trial p d P R i w y ∧ state p d P y i = s ∧ w i = z

def Post (p : Plant) (d : ℕ) (P : Program) (R r : ℝ) (i : ℕ)
    (s : Memory p d) (z : State p) :=
  ∃ x y, Seen p d P R i (state p d P y i) x ∧
    (∀ v, Reading p v (x v) (y i v)) ∧
    InCube p r (update p x (commands p (play p d P) y i)) z ∧ state p d P y (i+1) = s

def image (p : Plant) (d : ℕ) (P : Program) (R r : ℝ) (c : State p → ℕ) (i : ℕ) :
    Set (Memory p d × ℕ) :=
  {t | ∃ x, Post p d P R r i t.1 x ∧ c x = t.2}

variable {x z : State p} {s : Memory p d} {R : ℝ} {y : Reports p} {c : State p → ℕ}

theorem image_finite (d : ℕ) (P : Program) (R r : ℝ) (hc : (range c).Finite) :
    (range (image p d P R r c)).Finite := by
  apply (finite_univ.prod hc).powerset.subset
  rintro _ ⟨i,rfl⟩ t ⟨x,_,he⟩
  exact ⟨trivial,⟨x,he⟩⟩

theorem Seen.start (P : Program) (R : ℝ) (hx : x ∈ target p) (y : Reports p) :
    Seen p d P R 0 (state p d Q y 0) x :=
  ⟨fun _ => x,y,⟨hx,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,rfl,rfl⟩

theorem Seen.depth (hs : SafeAt p (play p d P) R) (h : Seen p d P R (i+1) s x) :
    AtDepth p x := by
  obtain ⟨w,y,⟨h0,hr⟩,_,rfl⟩ := h
  exact hs.2 _ w y h0 hr i (Nat.lt_succ_self _)

theorem Post.arrive (h : Post p d P (r+δ) r i s x) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hz : dist z x ≤ δ) : Seen p d P (r+δ) (i+1) s z := by
  obtain ⟨_,y,⟨w,u,hw,he,rfl⟩,hy,hx,rfl⟩ := h
  obtain ⟨Q,w',u',hq,hq',⟨h₀,ht⟩,hm,hw'⟩ := extend_trial hw he hy (redirect hr hd hx hz)
  have hc (k) (hk : k < i+1) : Q k = P k := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · exact hq _ h
    exact hq'
  refine ⟨w',u',⟨h₀,?_⟩,(state_congr hc (fun _ _ => rfl)).symm.trans hm,hw'⟩
  intro j hj
  rw [← command_eq (P := Q) (y := u') (fun k hk => hc k (by omega)) (fun _ _ => rfl)]
  exact ht j hj

theorem Post.join (hp : Valid p) (hr : 0 ≤ r) (hd : 0 ≤ δ) (hf : Fine p δ c)
    (hs : SafeAt p (play p d P) (r+δ)) (h : Post p d P (r+δ) r i s x)
    (he : image p d P (r+δ) r c i = image p d P (r+δ) r c t) :
    Seen p d P (r+δ) (t+1) s x := by
  have hx := (h.arrive hr hd (show dist x x ≤ δ by simpa using hd)).depth hs
  have hmem : (s,c x) ∈ image p d P (r+δ) r c i := ⟨x,h,rfl⟩
  rw [he] at hmem
  obtain ⟨z,hz,hc⟩ := hmem
  have hz' := (hz.arrive hr hd (show dist z z ≤ δ by simpa using hd)).depth hs
  exact hz.arrive hr hd (hf.2 _ (hx.mem hp) _ (hz'.mem hp) hc.symm)

theorem Seen.step (h : Seen p d P R i (state p d Q y t) x)
    (hc : P i = Q t) (hy : ∀ v, Reading p v (x v) (y t v))
    (hz : InCube p r (update p x (commands p (play p d Q) y t)) z) :
    Post p d P R r i (state p d Q y (t+1)) z := by
  obtain ⟨w,u,⟨h₀,hw⟩,he,rfl⟩ := h
  let u' (j : ℕ) := if j = i then y t else u j
  have hu (j) (hj : j < i) : u' j = u j := ite_eq_right hj.ne
  have hm := (state_congr (P := P) (Q := P) (fun _ _ => rfl) hu).trans he
  have hj : u' i = y t := ite_eq_left rfl
  have hstep := step_eq hm hc hj
  exact ⟨w i,u',⟨w,u,⟨h₀,hw⟩,(state_congr (fun _ _ => rfl) hu).symm,rfl⟩,
    by rw [hj]; exact hy,by rw [hstep.1]; exact hz,hstep.2⟩

end Schedule

end Attainable
end
