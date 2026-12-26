module

public import RateReview.Proofs.Offerings.Rows

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offerings
open Effective Grid Scroll Rhythm Gauge Speed Offer Ledger License Rates

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j k n m : ℕ} {U : Set (Vec d)} {s en : Bool} {D E : RangeData d}
    {τ : Attainable.Row} {X : Kind}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
    {R T : Menu d} {a : ℕ → ℕ} {e : ℕ → Deal d} {f : Tape d} {B : Amount}

structure Series (d : ℕ) where
  accept : Page → Prop
  band : Page → Band d
  ca : ComputablePred accept
  cb : Computable band
  good : ∀ w, Good (band w)

namespace Series

variable (F : Series d) (en : Bool)

def menu : Menu d where
  en := en
  accept := F.accept
  item w := (F.band w,en,false,false,0,0,0)
  ca := F.ca
  ci := F.cb.pair (.const _)
  good _ _ := ⟨F.good _,fun h => h,by simp [arm]⟩

theorem uniform : Uniform en (F.menu en) := ⟨rfl,fun _ => rfl⟩

theorem sound (H : Data h β s D) (t : ℕ)
    (ha : ∀ w, F.accept w → Inside D.K (point (F.band w).1) (tolerance (t+w.2.length)))
    (hs : ∀ X, X ≠ .S → ∀ x ∈ box d h, x ∉ interior D.K → ∀ j a,
      (∀ k, F.accept (note j a k)) → (X = .C ∨ X = .D → Dominated a) →
      ∀ B, (X = .D → Computable B) → ∀ {f : Tape d} (S : Scene f), Cap f x B →
      (∀ k, S.E k) → (∀ k, S.band k = F.band (note j a k)) → x ∈ D.U X) :
    Sound M P (F.menu en) .base h β s D := by
  have hh (w) (hw : F.accept w) : Inside (extend β D.K) (point (F.band w).1)
      (tolerance (t+w.2.length)) := by
    obtain ⟨z,hz,he⟩ := ha w hw
    exact ⟨z,in_extend hz,he⟩
  refine ⟨⟨fun w hw _ => (hh w hw).cover (tolerance_pos _).le H.small,?_⟩,
    fun _ _ _ _ _ _ _ h => (Bool.false_ne_true h).elim,?_⟩
  · intro k
    refine ⟨min (tolerance (t+k)) (1-(β:ℝ)),lt_min (tolerance_pos _) (sub_pos.mpr H.small),
      min_le_right ..,fun w hw _ _ hl => ?_⟩
    obtain ⟨z,hz,he⟩ := hh w hw
    exact ⟨z,hz,fun i => (add_le_add le_rfl ((min_le_left ..).trans
      (Slow.tol_down (Nat.add_le_add_left hl t)))).trans (he i)⟩
  intro X _ x hx ho j a B f S hw
  exact hs X hw.unending x hx
    (fun h => ho (interior_mono (fun _ hz => in_extend hz) h))
    j a hw.accept hw.dominated B hw.modulus S hw.rates hw.installed hw.band

theorem presents (M : Meter I A) (P : Meter J C) (hX : X ≠ .S)
    (hc : X = .C ∨ X = .D → Computable a) (ha : ∀ k, F.accept (note j a k))
    (hs : ∀ {f : Tape d} (S : Scene f), (∀ k, S.E k) → (∀ k, S.band k = F.band (note j a k)) →
      (X = .D → Computable S.first) → Achieves X f x) :
    Presents M P (F.menu en) .base X x := by
  refine ⟨j,a,fun k => (F.menu en).item (note j a k),fun k _ => ha k,fun _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ h => (Bool.false_ne_true h).elim,
    hc,fun h => (hX h).elim,?_⟩
  intro f S hE
  exact hs S (by rw [hE]; exact fun _ _ _ => rfl)

end Series

end Offerings

end Attainable
end
