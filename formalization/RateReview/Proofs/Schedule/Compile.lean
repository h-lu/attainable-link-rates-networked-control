module

public import RateReview.Proofs.Schedule.Quotient

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Schedule
open Effective Automata


/-- The private memory is finite but its transition rule may depend on time. -/
def Timed {α : Type} (u : α → α) (f : List α → ℕ) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (q : List α → Q),
    ∀ l k a b, l.length = k.length → q l = q k → u a = u b →
      q (l++[a]) = q (k++[b]) ∧ f (l++[a]) = f (k++[b])

def Bounded {p : Plant} (s : Protocol p) : Prop :=
  (∀ e, Timed (cleanReading p e) (s.send e)) ∧
    ∀ v, Timed (cleanMail p) (s.act v)

theorem finite_table {I : Type} [Finite I] {key : I → ℕ} (h : Function.Injective key)
    (f : I → ℕ × ℕ) : ∃ l : Table, ∀ a, l.getD (key a) (0,0) = f a := by
  obtain ⟨N,hN⟩ := (finite_range key).bddAbove
  refine ⟨initial (Function.extend key f (fun _ => (0,0))) (N+1),fun a => ?_⟩
  rw [getD_initial (Nat.lt_succ_of_le (hN (mem_range_self a))),h.extend_apply]

theorem timed_compile {α : Type} {u : α → α} {enc : α → ℕ} {f : List α → ℕ} {b : ℕ}
    (hu : (range u).Finite) (he : Function.Injective enc) (hf : Timed u f)
    (hb : ∀ l, l ≠ [] → f l ≤ b) :
    ∀ᶠ d in atTop, ∃ T : ℕ → Table, (range T).Finite ∧
      ∀ l, l ≠ [] → (run d T ((l.map u).map enc)).2.2 = f l := by
  obtain ⟨Q,hQ,q,hq⟩ := hf
  let _ := Fintype.ofFinite Q
  let _ := hu.fintype
  let e := Fintype.equivFin Q
  let zero : Fin (Fintype.card Q) := ⟨0,Fin.pos (e (q []))⟩
  let code := e.trans (Equiv.swap (e (q [])) zero)
  have hc : (code (q [])).val = 0 := by simp [code,zero]
  let I := Q × range u
  let J := Q × Fin (b+1)
  let key (z : I) := Nat.pair (code z.1).val (enc z.2.val)
  have hk : Function.Injective key := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp h
    exact Prod.ext (code.injective (Fin.ext h₁)) (Subtype.ext (he h₂))
  choose table ht using fun F : I → J => finite_table hk
    (fun z => ((code (F z).1).val,(F z).2.val))
  have hF (t : ℕ) (z : I) : ∃ j : J,
      ∀ l a, l.length = t → q l = z.1 → u a = z.2.val →
        j.1 = q (l++[a]) ∧ j.2.val = f (l++[a]) := by
    by_cases h : ∃ l a, l.length = t ∧ q l = z.1 ∧ u a = z.2.val
    · obtain ⟨l,a,hl,hq',ha⟩ := h
      refine ⟨(q (l++[a]),⟨f (l++[a]),Nat.lt_succ_of_le (hb _ (by simp))⟩),?_⟩
      exact fun k b hk he hb => hq _ _ _ _ (hl.trans hk.symm) (hq'.trans he.symm) (ha.trans hb.symm)
    exact ⟨(q [],0),fun l a hl hq ha => (h ⟨l,a,hl,hq,ha⟩).elim⟩
  choose F hF using hF
  let T (t) := table (F t)
  filter_upwards [eventually_ge_atTop (Fintype.card Q)] with d hd
  refine ⟨T,(finite_range table).subset (range_comp_subset_range _ _),?_⟩
  have hstep (l : List α) (a : α) :
      fetch d (T l.length,(code (q l)).val,enc (u a)) =
        ((code (q (l++[a]))).val,f (l++[a])) := by
    let z : I := (q l,⟨u a,mem_range_self _⟩)
    have hz := hF l.length z l a rfl rfl rfl
    change (min d ((table (F l.length)).getD (key z) (0,0)).1,
      ((table (F l.length)).getD (key z) (0,0)).2) = _
    rw [ht]
    simp only [hz.1,hz.2,min_eq_right ((code (q (l++[a]))).isLt.le.trans hd)]
  have hrun (l : List α) :
      let z := run d T ((l.map u).map enc)
      z.2.1 = (code (q l)).val ∧ (l ≠ [] → z.2.2 = f l) := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨hc.symm,fun h => (h rfl).elim⟩
    | append_singleton l a ih =>
      simp only [List.map_append,List.map_singleton,run_snoc,List.length_map,ih.1,hstep]
      exact ⟨trivial,fun _ => trivial⟩
  exact fun l => (hrun l).2

theorem ofFn_range_finite {α : Type} {n : ℕ} (f : Fin n → ℕ → α)
    (hf : ∀ i, (range (f i)).Finite) :
    (range (fun t => List.ofFn fun i => f i t)).Finite := by
  apply ((Set.Finite.pi' hf).image List.ofFn).subset
  rintro _ ⟨t,rfl⟩
  exact ⟨fun i => f i t,fun _ => mem_range_self _,rfl⟩

variable {p : Plant} {s : Protocol p}

theorem compile (hp : Valid p) (hl : Legal p s) (h : Bounded s) :
    ∃ d P, (range P).Finite ∧ (∀ e t, (play p d P).clock e t = s.clock e t) ∧
      (∀ e l, l ≠ [] → (play p d P).send e l = s.send e l) ∧
      ∀ v l, l ≠ [] → (play p d P).act v l = s.act v l := by
  have hs := eventually_all.mpr (fun e => timed_compile (finite_cleanReading hp e)
    Function.injective_id (h.1 e) (b := peak p e) (fun l hn =>
      (hl.2.1 _ l hn).2.trans (hl.1 _ _).2))
  have ha := eventually_all.mpr (fun v => timed_compile (finite_cleanMail p)
    (show Function.Injective (encodeMail p) from
      Encodable.encode_injective.comp List.ofFn_injective) (h.2 v)
    (b := (actions p v).length) (fun l hn => (hl.2.2 v l hn).le))
  obtain ⟨d,hs,ha⟩ := (hs.and ha).exists
  choose S hS hs using hs
  choose A hA ha using ha
  let P (t : ℕ) : Card :=
    (List.ofFn (fun e => s.clock e t),List.ofFn (fun e => S e t),List.ofFn (fun v => A v t))
  have hc : (range (fun t => List.ofFn (fun e => s.clock e t))).Finite :=
    ofFn_range_finite s.clock fun e => (finite_Iic (peak p e)).subset
      (by rintro _ ⟨i,rfl⟩; exact (hl.1 e i).2)
  have hf : (range P).Finite := by
    apply (hc.prod ((ofFn_range_finite S hS).prod (ofFn_range_finite A hA))).subset
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨t,rfl⟩,⟨t,rfl⟩,⟨t,rfl⟩⟩
  have ht (e : Edge p) t : (play p d P).clock e t = s.clock e t := by
    rw [play_clock,show size (P t) e.val = _ from getD_ofFn _ _ e,clip_eq (hl.1 e t)]
  refine ⟨d,P,hf,ht,fun e l hn => ?_,fun v l hn => ?_⟩
  · have he : (fun i => tx (P i) e.val) = S e := funext fun _ => getD_ofFn _ _ e
    have h' := hs e l hn
    rw [List.map_id] at h'
    rw [play_send,ht,he,data,h',clip_eq (hl.2.1 _ _ hn)]
  · have he : (fun i => rx (P i) v.val) = A v := funext fun _ => getD_ofFn _ _ v
    rw [play_act,he,inbox,ha v l hn]
    exact min_eq_right (Nat.le_sub_one_of_lt (hl.2.2 _ _ hn))

def Compression :=
  ∀ p, IndependentPlant p → ∀ s : Protocol p, Safe p .reserve s →
    ∃ z, Safe p .reserve z ∧ Bounded z ∧ z.clock = s.clock

theorem enumeration (h : Compression) : Flow.Enumeration := by
  refine ⟨propose,pr_propose.to_comp,fun n hp => ⟨propose_sound hp.1 hp.2.1,?_⟩⟩
  intro s hs
  obtain ⟨z,hz,hb,hc⟩ := h _ hp s hs
  obtain ⟨d,P,hf,ht,hsend,hact⟩ := compile hp.1 hz.legal hb
  have he (y : Reports (readPlant n)) (t : ℕ) :
      letters (readPlant n) (play _ d P) y t = letters _ z y t :=
    funext fun e => hsend _ _ (by simp [← List.length_pos_iff])
  have he' (y : Reports (readPlant n)) (t : ℕ) :
      commands (readPlant n) (play _ d P) y t = commands _ z y t := by
    funext v
    simp only [commands,he]
    exact hact _ _ (by simp [← List.length_pos_iff])
  apply represented (n := n) (P := P) (d := d) hp.1 hp.2.1 hf _ (fun e i => by rw [ht,hc])
  obtain ⟨r,hr,h⟩ := hz
  refine ⟨r,hr,play_legal hp.1,?_⟩
  simpa only [SafeThrough,he'] using h.2

end Schedule

end Attainable
end
