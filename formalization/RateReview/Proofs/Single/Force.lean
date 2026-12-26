module

public import RateReview.Proofs.Single.Device

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score

open Cell

variable {I A : Type} [Fintype I] {g : Net} (D : Machine I A (1/4)) (B : Body I) (L : Link g)

variable {n : ℕ}

def next (n : ℕ) (x : Space I) (m : Mode A) (a z : Bool) : Space I :=
  if m = none then
    space (sign a) (-sign z) (sign z * 1001) (11 + dot D.minus (payload x)) (fun _ => -3)
  else
    space (sign a) (10*x fresh) (sign z * 1000) 0 (fun i => storeRule D n (payload x) i m + 1)

theorem next_cube (x : Space I) (u : Site g → Cmd A) (a : Bool) :
    Cube 1 (transition (plan D B L) n x u) (next D n x (u L.src).1 a (u L.dst).2) := by
  intro i
  unfold next
  split
  · next h =>
    cases i <;> simp only [transition,plan,rule,home,h,ite_true,space,storeRule] <;>
      (try norm_num)
    cases (u L.dst).2 <;> norm_num [sign]
  · next h =>
    cases i <;> simp [transition,plan,rule,home,h,space]

omit [Fintype I] in
theorem corner_cube (a b : Bool) (r : ℝ) :
    Cube 1 (space (sign a) (-sign b) (sign b*1001) (11+r) (fun _ : I => -3)) (corner a b r) := by
  intro i
  cases i <;> cases a <;> cases b <;> norm_num [space,corner,sign]

theorem forced {x : Space I} {m : Mode A} {a z r : Bool} (hx : x fresh = sign r)
    (h : Deep (plan D B L) n (next D n x m a z)) :
    (m = none → dot D.minus (payload x) ≤ 0) ∧ (m ≠ none → z = r) := by
  constructor
  · intro hm
    rw [next,ite_eq_left hm] at h
    by_contra! he
    exact B.reject a z _ he (h _ (corner_cube a z _))
  · intro hm
    have ht : B.ok (next D n x m a z) := h.inside
    rw [next,ite_eq_right hm] at ht
    by_contra he
    apply B.separate _ _ _ ht
    · cases r <;> cases z <;> first | contradiction | norm_num [space,hx,sign]
    · cases z <;> norm_num [space,sign]

def Covers (n : ℕ) (x : Space I) := ∃ l, D.column n l ≤ payload x

theorem covers_start (b : Bool) : Covers D n (startAt b) :=
  ⟨[],fun i => (le_abs_self _).trans (D.column_abs n [] i)⟩

theorem covers_next {x : Space I} (h : Covers D n x) (m : Mode A)
    (hm : m ≠ none) (a z : Bool) : Covers D n (next D n x m a z) := by
  rw [next,ite_eq_right hm]
  obtain ⟨l,hl⟩ := h
  rcases m with _|_|b
  · contradiction
  · exact ⟨[],fun i => by simp [payload,space,storeRule]⟩
  · refine ⟨l++[b],fun i => ?_⟩
    rw [Machine.column_append]
    simp only [payload,space,storeRule,sub_add_cancel]
    exact dot_mono (D.mono _ _) hl

theorem must_work (hn : ¬ Halts n) {x : Space I} (hx : Covers D n x)
    {m : Mode A} {a z r : Bool} (hr : x fresh = sign r)
    (h : Deep (plan D B L) n (next D n x m a z)) : z = r ∧ Covers D n (next D n x m a z) := by
  obtain ⟨hf,hz⟩ := forced D B L hr h
  have hne : m ≠ none := by
    intro he
    obtain ⟨l,hl⟩ := hx
    exact (D.minus_pos n hn l).not_ge ((dot_mono D.minus_nonneg hl).trans (hf he))
  exact ⟨hz hne,covers_next D hx _ hne a z⟩

end Single

end Attainable
end
