module

public import RateReview.Proofs.Schedule.World

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Schedule
open Effective Automata


variable {p : Plant} {d : ℕ} {P Q : Program} {B : Bank} {r δ : ℝ}
    {v : ℕ → ℕ} {c : State p → ℕ}

structure Captures (P : Program) (B : Bank) (v : ℕ → ℕ) : Prop where
  valid : proper B
  start : B.2.1 = v 0
  first : B.2.2.1 = P 0
  edges : ∀ a, a ∈ B.2.2.2 ↔ ∃ i, a = (v i,v (i+1),P (i+1))

theorem finite_graph {α : Type} {s : ℕ → α} (h : (range s).Finite)
    (hf : (range P).Finite) :
    ∃ B v, Captures P B v ∧ ∀ i j, v i = v j → s i = s j := by
  let := h.fintype
  let e := Fintype.equivFin (range s)
  let N := Fintype.card (range s)
  let v (i : ℕ) := (e ⟨s i,mem_range_self _⟩).val
  have hv (i : ℕ) : v i < N := Fin.isLt _
  let a (i : ℕ) : Arrow := (v i,v (i+1),P (i+1))
  have ha : (range a).Finite := by
    apply ((finite_Iio N).prod ((finite_Iio N).prod hf)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨hv _,hv _,mem_range_self _⟩
  let l := ha.toFinset.toList
  have hl (u : Arrow) : u ∈ l ↔ ∃ i, u = a i := by
    simp only [l,Finset.mem_toList,Set.Finite.mem_toFinset,mem_range,eq_comm]
  refine ⟨(N,v 0,P 0,l),v,⟨⟨hv 0,?_⟩,rfl,rfl,hl⟩,fun i j he =>
    congrArg Subtype.val (e.injective (Fin.ext he))⟩
  intro u hu
  obtain ⟨i,rfl⟩ := (hl u).mp hu
  exact ⟨hv _,hv _⟩

theorem Captures.walk (h : Captures P B v) (p : Plant) :
    ∃ w, Walk (graph p.links.length B) w ∧ along w = P := by
  let a (i) : Arrow := (v i,v (i+1),P (i+1))
  have hm (i) := (h.edges (a i)).mpr ⟨i,rfl⟩
  choose f hf using fun i => List.mem_iff_get.mp (hm i)
  let w : ℕ → Arc (graph p.links.length B) :=
    fun i => ⟨(f i).val,by simp [graph]⟩
  have he (i) : arrow (w i) = a i := hf i
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · rw [end_eq,he]
    exact List.mem_singleton.mpr h.start.symm
  · intro t
    rw [end_eq,end_eq,he,he]
  · funext t
    cases t with
    | zero => exact h.first
    | succ i => rw [along,he]

theorem Captures.sound (hp : Valid p) (h : Captures P B v)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hf : Fine p δ c) (hs : SafeAt p (play p d P) (r+δ))
    (he : ∀ i j, v i = v j → image p d P (r+δ) r c i = image p d P (r+δ) r c j) :
    Sound p d B r := by
  intro _ m _ Q q hq x y hx hy
  obtain ⟨u,hu,_,ha⟩ := hq
  have hj (i : ℕ) (hi : i < m) : ∃ j, u (i+1) = v j ∧
      Post p d P (r+δ) r j (state p d Q y (i+1)) (x (i+1)) := by
    induction i with
    | zero =>
      have h₀ := ha 0 hi
      rw [hu] at h₀
      rcases List.mem_cons.mp h₀ with h₀ | h₀
      · have hu' := congrArg (fun a : Arrow => a.2.1) h₀
        have he' := congrArg (fun a : Arrow => a.2.2) h₀
        refine ⟨0,hu'.trans h.start,?_⟩
        exact (Seen.start (Q := Q) P (r+δ) hx y).step
          (he'.trans h.first).symm (hy 0 hi).1 (hy 0 hi).2
      · exact (lt_irrefl _ (h.valid.2 _ h₀).1).elim
    | succ i ih =>
      obtain ⟨j,hj,hp'⟩ := ih (by omega)
      have hu' := (h.valid.bound _ (ha i (by omega))).2
      rcases List.mem_cons.mp (ha (i+1) hi) with h₀ | h₀
      · exact (hu'.ne (congrArg Prod.fst h₀)).elim
      obtain ⟨k,hk⟩ := (h.edges _).mp h₀
      obtain ⟨hjk,he'⟩ := Prod.mk.inj hk
      obtain ⟨hv,hc⟩ := Prod.mk.inj he'
      have hw := hp'.join hp hr hd hf hs (he j k (hj.symm.trans hjk))
      exact ⟨k+1,hv,hw.step hc.symm (hy _ hi).1 (hy _ hi).2⟩
  intro i hi
  obtain ⟨j,_,hz⟩ := hj i hi
  exact (hz.join hp hr hd hf hs rfl).depth hs

theorem represented {n : ℕ} (hp : Valid (readPlant n)) (hb : CommonPeak (readPlant n) 2)
    {s : Protocol (readPlant n)} (hf : (range P).Finite)
    (hs : Safe (readPlant n) .reserve (play (readPlant n) d P))
    (he : ∀ e i, (play (readPlant n) d P).clock e i = s.clock e i) :
    ∃ i w, Walk (propose (n,i)) w ∧ MatchesWalk s (propose (n,i)) w := by
  obtain ⟨R,hR,hs⟩ := hs
  obtain ⟨r,hr,hR'⟩ := exists_between (show 1 < R from hR)
  let δ := R-r
  have hd : 0 < δ := sub_pos.mpr hR'
  obtain ⟨c,hc⟩ := fine_exists hp hd
  obtain ⟨B,v,hB,hv⟩ := finite_graph (image_finite d P (r+δ) r hc.1) hf
  have hs' : SafeAt (readPlant n) (play (readPlant n) d P) (r+δ) := by
    rwa [show r+δ = R by unfold δ; ring]
  have ht := hB.sound hp (zero_le_one.trans hr.le) hd.le hc hs' hv
  obtain ⟨w,hw⟩ := (accepts_iff hp).mpr ⟨hB.valid,r,hr,ht⟩
  let i := Encodable.encode ((d,B,w) : Submission)
  have hi : propose (n,i) = graph (readPlant n).links.length B := by
    simp only [propose,i,unpack_encode,ite_eq_left hw]
  refine ⟨i,?_⟩
  rw [hi]
  obtain ⟨u,hu,hu'⟩ := hB.walk (readPlant n)
  refine ⟨u,hu,?_⟩
  have hm := along_matches hb d u
  rw [hu'] at hm
  simpa only [MatchesWalk,cost,he] using hm

end Schedule

end Attainable
end
