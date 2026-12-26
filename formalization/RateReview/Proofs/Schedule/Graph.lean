module

public import RateReview.Proofs.Schedule.Reach

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Schedule
open Effective Automata


variable {p : Plant} {d : ℕ} {B : Bank} {P : Program} {m q t n : ℕ}

def accepts (p : Plant) (z : ℕ × Bank × Verification) : Prop :=
  let B := z.2.1
  let r := z.2.2.1
  let δ := z.2.2.2.1
  let n := z.2.2.2.2
  proper B ∧ goodRadius .reserve r ∧ positiveF δ ∧
    packingTest (p,capacity p z.1 B,δ,n) ∧ audit p (z.1,B,QE.addF r δ,n+1)

@[fun_prop] theorem pr_accepts :
    PrimrecPred (fun t : Plant × ℕ × Bank × Verification => accepts t.1 t.2) := by
  unfold accepts; dsimp only; fun_prop

theorem accepts_iff (hp : Valid p) :
    (∃ w, accepts p (d,B,w)) ↔ proper B ∧ ∃ r : ℝ, 1 < r ∧ Sound p d B r := by
  constructor
  · rintro ⟨⟨r,δ,n⟩,hB,hr,hδ,hpack,hs⟩
    have hd : 0 < rat δ := hδ
    have hp' := (packing_iff p (capacity p d B) δ n hd.le).mp hpack
    have hs' := (audit_iff (d := d) (n := n+1) hp hB (QE.addF r δ)).mp hs
    rw [QE.rat_addF,Rat.cast_add] at hs'
    exact ⟨hB,rat r,hr,check_sufficient hp hB
      (zero_le_one.trans (Radius.one_le (τ := .reserve) hr)) (Rat.cast_nonneg.mpr hd.le) hp' hs'⟩
  · rintro ⟨hB,R,hR,hs⟩
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hR
    obtain ⟨r,rfl⟩ := fraction_surj q
    obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (sub_pos.mpr hq')
    obtain ⟨δ,rfl⟩ := fraction_surj v
    have hδ := Rat.cast_pos.mp hv
    obtain ⟨n,hn⟩ := packed_exists hp (capacity p d B) hv
    refine ⟨(r,δ,n),hB,hq,hδ,(packing_iff _ _ _ _ hδ.le).mpr hn,?_⟩
    apply (audit_iff hp hB _).mpr
    intro m hm P q h
    rw [QE.rat_addF,Rat.cast_add]
    exact (hs _ m hm P q h).mono (by linarith)

def bitCost (c : Card) (i : ℕ) := clip 2 (size c i) - 1

def priceArrow (m : ℕ) (a : Arrow) :=
  (a.1,a.2.1,initial (bitCost a.2.2) m)

def graph (m : ℕ) (B : Bank) : TestGraph :=
  (B.1,[B.2.1],B.2.2.2.map (priceArrow m))

def blankGraph : TestGraph := (0,[],[])

abbrev Submission := ℕ × Bank × Verification
def unpack (i : ℕ) := Denumerable.ofNat Submission i
@[fun_prop] theorem pr_unpack : Primrec unpack := Primrec.ofNat _

@[simp] theorem unpack_encode (W : Submission) : unpack (Encodable.encode W) = W := by
  exact Denumerable.ofNat_encode _

def propose (z : ℕ × ℕ) :=
  let p := readPlant z.1
  let W := unpack z.2
  if accepts p W then graph p.links.length W.2.1 else blankGraph

@[fun_prop] theorem pr_bitCost : Primrec (fun z : Card × ℕ => bitCost z.1 z.2) := by
  unfold bitCost; fun_prop

@[fun_prop] theorem pr_priceArrow : Primrec (fun z : ℕ × Arrow => priceArrow z.1 z.2) := by
  unfold priceArrow; fun_prop

@[fun_prop] theorem pr_graph : Primrec (fun z : ℕ × Bank => graph z.1 z.2) := by
  unfold graph; fun_prop

theorem pr_choice (U : ℕ → Submission) (hU : Primrec U) : PrimrecPred (fun z : ℕ × ℕ => accepts (readPlant z.1) (U z.2)) := by
  have h : Primrec (fun z : ℕ × ℕ => U z.2) := hU.comp .snd
  have h' : Primrec (fun z : ℕ × ℕ => readPlant z.1) := pr_readPlant.comp .fst
  exact pr_accepts.comp (h'.pair h)

theorem pr_visible (U : ℕ → Submission) (hU : Primrec U) : Primrec (fun z : ℕ × ℕ =>
    graph (readPlant z.1).links.length (U z.2).2.1) := by
  have h : Primrec (fun z : ℕ × ℕ => U z.2) := hU.comp .snd
  have h' : Primrec (fun z : ℕ × ℕ => readPlant z.1) := pr_readPlant.comp .fst
  exact pr_graph.comp ((Primrec.list_length.comp (pr_links.comp h')).pair
    (Primrec.fst.comp (.comp .snd h)))

theorem pr_propose : Primrec propose := by
  unfold propose
  dsimp only
  exact Primrec.ite (pr_choice unpack pr_unpack) (pr_visible unpack pr_unpack) (.const blankGraph)

theorem graph_ok (hB : proper B) (m : ℕ) : TestOK m (graph m B) := by
  refine ⟨fun u hu => ?_,fun a ha => ?_⟩
  · have h : u = B.2.1 := List.mem_singleton.mp hu
    exact h.symm ▸ hB.1
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  refine ⟨(hB.2 _ he).1,(hB.2 _ he).2,length_initial _ _,?_⟩
  intro k hk
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
  exact Nat.sub_le_sub_right (min_le_left 2 _) 1

def arrow (a : Arc (graph m B)) := B.2.2.2[a.val]'(by simpa [graph] using a.isLt)

theorem arrow_mem (a : Arc (graph m B)) : arrow a ∈ B.2.2.2 := List.getElem_mem _

theorem arc_eq (a : Arc (graph m B)) :
    (graph m B).2.2.get a = priceArrow m (arrow a) := by
  rw [List.get_eq_getElem]
  change (B.2.2.2.map (priceArrow m))[a.val]'(by exact a.isLt) = _
  erw [List.getElem_map]; rfl

theorem end_eq (a : Arc (graph m B)) :
    endpoints (graph m B) a = ((arrow a).1,(arrow a).2.1) := by
  rw [endpoints,arc_eq]; rfl

theorem cost_eq (a : Arc (graph m B)) (e : ℕ) (he : e < m) :
    arcCost (graph m B) a e = bitCost (arrow a).2.2 e := by
  rw [arcCost,arc_eq]
  exact getD_initial he _

def along (w : ℕ → Arc (graph m B)) : Program
  | 0 => B.2.2.1
  | t+1 => (arrow (w t)).2.2

theorem along_matches (hb : CommonPeak p 2) (d : ℕ) (w : ℕ → Arc (graph p.links.length B)) :
    MatchesWalk (play p d (along w)) (graph p.links.length B) w := by
  intro t e
  rw [cost,play_clock,hb.2 e,cost_eq _ _ e.isLt,along,bitCost]
  have h := clip_spec (b := 2) (by decide) (size (arrow (w t)).2.2 e.val)
  have hlog : Real.logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  generalize clip 2 _ = k at *
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> norm_num [hlog]

theorem along_route {w : ℕ → Arc (graph m B)} (h : Walk (graph m B) w) (n : ℕ) :
    ∃ q, Route B (along w) n q := by
  let v (i : ℕ) := if i = 0 then B.1 else (endpoints (graph m B) (w (i-1))).1
  refine ⟨v n,v,rfl,rfl,?_⟩
  rintro (_|i) _
  · have he : (endpoints (graph m B) (w 0)).1 = B.2.1 := List.mem_singleton.mp h.1
    simp only [v,ite_true,Nat.sub_self,he,along]
    exact List.mem_cons_self
  · simp only [v,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,along]
    rw [← h.2 i,end_eq]
    exact List.mem_cons_of_mem _ (arrow_mem (w i))

theorem along_periodic {w : ℕ → Arc (graph m B)} (h : PeriodicTail w) :
    PeriodicTail (along w) := by
  obtain ⟨a,n,hn,h⟩ := h
  refine ⟨a+1,n,hn,?_⟩
  rintro (_|i) hi
  · omega
  rw [Nat.succ_add,along,along,h i (by omega)]

def Admitted (p : Plant) (g : TestGraph) :=
  TestOK p.links.length g ∧ ∀ w, Walk g w → ∃ s : Protocol p,
    Safe p .reserve s ∧ MatchesWalk s g w ∧ (PeriodicTail w → FiniteState s)

theorem propose_sound (hp : Valid (readPlant n)) (hb : CommonPeak (readPlant n) 2) (i : ℕ) :
    Admitted (readPlant n) (propose (n,i)) := by
  dsimp only [propose]
  generalize unpack i = W
  obtain ⟨d,B,w⟩ := W
  by_cases ha : accepts (readPlant n) (d,B,w)
  · rw [ite_eq_left ha]
    obtain ⟨hB,r,hr,hs⟩ := (accepts_iff (d := d) (B := B) hp).mp ⟨w,ha⟩
    refine ⟨graph_ok hB _,fun u hu => ⟨play _ d (along u),
      ⟨r,hr,play_legal hp,fun k => ?_⟩,along_matches hb d u,fun h => play_finite (along_periodic h)⟩⟩
    obtain ⟨q,hq⟩ := along_route hu k
    exact hs k k le_rfl _ q hq
  · rw [ite_eq_right ha]
    exact ⟨by simp [TestOK,blankGraph],fun w => Fin.elim0 (w 0)⟩

end Schedule

end Attainable
end
