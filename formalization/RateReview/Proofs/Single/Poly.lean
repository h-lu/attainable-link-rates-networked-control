module

public import RateReview.Proofs.Single.Space

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score


open Cell
variable {I : Type}

def radius : Cell I → ℚ
  | .fresh => 4
  | .raw => 1005
  | .quote => 1004
  | .mark => 12
  | .store _ => 6

def untwist (x : Space I) : Space I
  | .raw => x raw - x quote
  | i => x i

def twist {R : Type} [Add R] (x : Cell I → R) : Cell I → R
  | .raw => x raw + x quote
  | i => x i

def shear : Space I →ₗ[ℝ] Space I where
  toFun := twist
  map_add' x y := by funext j; cases j <;> simp [twist]; ring
  map_smul' r x := by funext j; cases j <;> simp [twist,mul_add]

def poly (x : Space I) := ∀ j, |untwist x j| ≤ (radius j : ℝ)

theorem poly_iff (x : Space I) : poly x ↔ |x fresh| ≤ 4 ∧ |x raw - x quote| ≤ 1005 ∧
    |x quote| ≤ 1004 ∧ |x mark| ≤ 12 ∧ ∀ i, |x (store i)| ≤ 6 := by
  constructor
  · intro h
    exact ⟨by simpa [untwist,radius] using h fresh,
      by simpa [untwist,radius] using h raw,
      by simpa [untwist,radius] using h quote,
      by simpa [untwist,radius] using h mark,fun i => by simpa [untwist,radius] using h (store i)⟩
  · rintro ⟨ha,hb,hz,hd,hy⟩ j
    cases j <;> simp [radius,untwist,ha,hb,hz,hd,hy]

theorem poly_hull [Fintype I] : Hull {x : Space I | poly x} := by
  let u : Cell I → ℚ := radius
  have hu : -u ≤ u := by intro i; cases i <;> norm_num [u,radius]
  have he : {x : Space I | poly x} = shear '' Icc (Design.real (-u)) (Design.real u) := by
    ext x
    constructor
    · intro hx
      refine ⟨untwist x,⟨fun j => ?_,fun j => (abs_le.mp (hx j)).2⟩,?_⟩
      · simpa [Design.real,u] using (abs_le.mp (hx j)).1
      · change twist (untwist x) = x
        funext j
        cases j <;> simp [twist,untwist]
    · rintro ⟨y,⟨h,h'⟩,rfl⟩ j
      have hi : untwist (shear y) j = y j := by
        change untwist (twist y) j = _
        cases j <;> simp [twist,untwist]
      rw [hi]
      exact abs_le.mpr ⟨by simpa [Design.real,u] using h j,h' j⟩
  rw [he]
  apply (hull_box _ _ hu).linear shear twist
  intro x
  change twist (Design.real x) = Design.real (twist x)
  funext i
  cases i <;> simp [twist,Design.real]

theorem poly_interior [Fintype I] : (interior {x : Space I | poly x}).Nonempty := by
  refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
  have h (j : Cell I) : Continuous fun x : Space I => |untwist x j| := by
    cases j <;> unfold untwist <;> fun_prop
  apply eventually_all.mpr
  intro j
  exact (h j).continuousAt.eventually (ge_mem_nhds (by cases j <;> norm_num [untwist,radius]))

def polyBody (I : Type) [Fintype I] : Body I where
  ok := poly
  closed := poly_hull.compact
  formula k args hx := by
    apply test_all
    intro j
    have hu : Expr k args (fun _ x => untwist x j) := by
      cases j <;> first | exact hx _ | exact (hx raw).sub (hx quote)
    exact (((rational (-radius j)).le hu).and (hu.le (rational (radius j)))).iff
      fun n x => by simp [abs_le]
  start b := (poly_iff _).mpr (by norm_num [startAt,space])
  small x h := ((poly_iff x).mp h).1.trans (by norm_num)
  active x h := by
    rw [poly_iff]
    unfold Active slack at h
    exact ⟨h.1.trans (by norm_num),h.2.1.trans (by norm_num),h.2.2.1.trans (by norm_num),
      h.2.2.2.1.trans (by norm_num),h.2.2.2.2⟩
  last d hd _ := by
    refine ⟨min d slack,lt_min hd slack_pos,fun x h => ?_⟩
    have he := min_le_left d slack
    have he' := min_le_right d slack
    have hδ : slack ≤ 1/4 := by norm_num [slack]
    exact (poly_iff x).mpr ⟨h.1.trans (by linarith),h.2.1.trans (by linarith),
      h.2.2.1.trans (by linarith),h.2.2.2.1.trans (by linarith),
      fun i => (h.2.2.2.2 i).trans (by linarith)⟩
  separate x hb _ h := by linarith [((poly_iff x).mp h).2.1]
  reject a b r hr h := by
    have hd : |12+r| ≤ 12 := ((poly_iff _).mp h).2.2.2.1
    linarith [(abs_le.mp hd).2]

end Single

end Attainable
end
