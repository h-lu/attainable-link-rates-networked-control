module

public import RateReview.Proofs.Reset

/-! Periodic reuse of a finite table, with explicit realizations by the separate
autonomous clocks, sensors and controllers of the frozen model. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable


variable {α : Type} {m : ℕ} {p : Plant} {s : Protocol p}

def blockStart (m t : ℕ) := t - t % m

theorem blockStart_le (m t : ℕ) : blockStart m t ≤ t := Nat.sub_le _ _

theorem blockStart_add (t : ℕ) {i : ℕ} (hi : i < m) :
    blockStart m (blockStart m t + i) = blockStart m t := by
  have hu : blockStart m t % m = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub_mod _)
  unfold blockStart at *
  rw [← Nat.mod_add_mod, hu, zero_add, Nat.mod_eq_of_lt hi, Nat.add_sub_cancel]

theorem sub_start (m t : ℕ) : t - blockStart m t = t % m := by
  exact Nat.sub_sub_self (Nat.mod_le _ _)

def trim (m : ℕ) (h : List α) : List α := h.drop (blockStart m (h.length-1))

theorem trim_length (h : List α) (hh : 0 < h.length) :
    (trim m h).length = (h.length-1) % m + 1 := by
  rw [trim,List.length_drop,blockStart]
  have hl := Nat.mod_le (h.length-1) m
  omega

theorem trim_le (hm : 0 < m) (h : List α) : (trim m h).length ≤ m := by
  rcases h with _ | ⟨a,l⟩
  · simp [trim]
  · rw [trim_length _ (by simp)]
    exact Nat.mod_lt _ hm

theorem trim_append (hm : 0 < m) (h : List α) (a : α) :
    trim m (h ++ [a]) = if (trim m h).length = m then [a] else trim m h ++ [a] := by
  have he : trim m (h ++ [a]) = h.drop (blockStart m h.length) ++ [a] := by
    simp only [trim,List.length_append,List.length_singleton,Nat.add_sub_cancel]
    rw [List.drop_append_of_le_length (blockStart_le _ _)]
  rw [he]
  rcases eq_or_ne h [] with rfl | hn
  · simp [trim]
  have hh := List.length_pos_iff.mpr hn
  rw [trim_length _ hh]
  have hmod : h.length % m = ((h.length-1) % m + 1) % m := by
    rw [Nat.mod_add_mod,Nat.sub_add_cancel hh]
  split
  · next heq =>
    rw [heq,Nat.mod_self] at hmod
    simp [blockStart,hmod]
  · next hne =>
    have hl := Nat.mod_lt (h.length-1) hm
    rw [Nat.mod_eq_of_lt (show (h.length-1) % m + 1 < m by omega)] at hmod
    have hb : blockStart m h.length = blockStart m (h.length-1) := by
      unfold blockStart
      omega
    rw [hb, trim]

theorem finite_trim {u : α → α} (hu : (range u).Finite) (hm : 0 < m) :
    (range fun h : List α => (trim m h).map u).Finite := by
  let S (i : ℕ) := {g : Fin i → α | ∀ j, g j ∈ range u}
  have hs (i : ℕ) : (S i).Finite := Set.Finite.pi' fun _ => hu
  apply ((finite_Iic m).biUnion (t := fun i => List.ofFn '' S i)
    fun i _ => (hs i).image _).subset
  rintro _ ⟨l,rfl⟩
  let w := (trim m l).map u
  have hw : w.length ≤ m := by simpa [w] using trim_le hm l
  refine mem_iUnion₂.mpr ⟨w.length,hw,w.get,?_,List.ofFn_get _⟩
  intro j
  have hj : w.get j ∈ w := List.get_mem _ _
  exact (List.mem_map.mp hj).imp fun _ h => h.2

/-- Realize a bounded memory representation by a finite device. Its transition
is total even on symbols outside the range of the normalization. -/
theorem device_of_rep {u : α → α} {f : List α → ℕ} (v : List α → List α)
    (δ : List α → α → List α) (g : List α → ℕ)
    (hfin : (range v).Finite)
    (hstep : ∀ h a, v (h ++ [a]) = δ (v h) (u a))
    (hout : ∀ h, f h = g (v h)) : Device u f := by
  let := hfin.fintype
  let e := Fintype.equivFin (range v)
  let st (h : List α) := e ⟨v h, mem_range_self _⟩
  let step (q : Fin (Fintype.card (range v))) (a : α) :=
    if hw : δ (e.symm q).val a ∈ range v then e ⟨_,hw⟩ else st []
  have hδ (l : List α) (a : α) : step (st l) (u a) = st (l ++ [a]) := by
    have hw : δ (e.symm (st l)).val (u a) = v (l ++ [a]) := by
      simp [st,hstep]
    unfold step
    split
    · exact congrArg e (Subtype.ext hw)
    · next h => exact (h (hw.symm ▸ mem_range_self (l ++ [a]))).elim
  have hfold (l : List α) : (l.map u).foldl step (st []) = st l := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.map_append,List.foldl_append,ih]
      exact hδ l a
  refine ⟨_,st [],step,fun q => g (e.symm q).val,?_⟩
  intro l
  rw [hfold,hout]
  simp [st]

theorem device_trim {u : α → α} (hu : (range u).Finite) (hm : 0 < m) (g : List α → ℕ) :
    Device u (fun h => g ((trim m h).map u)) := by
  refine device_of_rep _ (fun l a => if l.length = m then [a] else l ++ [a]) g
    (finite_trim hu hm) ?_ (fun _ => rfl)
  intro h a
  rw [trim_append hm,List.length_map]
  split <;> simp

theorem clock_mod (hm : 0 < m) (f : ℕ → ℕ) : ClockMachine (fun i => f (i%m)) := by
  let step (x : Fin m) : Fin m := ⟨(x.val+1)%m,Nat.mod_lt _ hm⟩
  let q : Fin m := ⟨0,hm⟩
  refine ⟨m,q,step,fun x => f x.val,?_⟩
  intro t
  apply congrArg f
  induction t with
  | zero => exact Nat.zero_mod m
  | succ t ih =>
    rw [← Nat.mod_add_mod, ih]

def periodicTable (s : Protocol p) (m : ℕ) : Protocol p :=
  restart (fun _ => s) (blockStart m)

theorem periodic_clock (s : Protocol p) (m : ℕ) (e : Edge p) (t : ℕ) :
    (periodicTable s m).clock e t = s.clock e (t%m) := by
  simp only [periodicTable,restart,sub_start]

theorem periodic_finite (hp : Valid p) (s : Protocol p) (hm : 0 < m) :
    FiniteState (periodicTable s m) := by
  refine ⟨fun e => ?_, fun e => device_trim (finite_cleanReading hp e) hm (s.send e),
    fun v => device_trim (finite_cleanMail p) hm (s.act v)⟩
  rw [show (periodicTable s m).clock e = _ from funext (periodic_clock s m e)]
  exact clock_mod hm _

theorem periodic_safe (hp : Valid p) {r : ℝ} (hr : 0 ≤ r) (hl : Legal p s)
    (hm : 0 < m) (h : SafeThrough p s r m) : SafeAt p (periodicTable s m) r := by
  refine ⟨restart_legal (fun _ => hl) (blockStart_le m),fun n => restart_safe hp hr ?_⟩
  intro t _
  refine ⟨blockStart m t, t%m, m, s, (Nat.sub_add_cancel (Nat.mod_le t m)).symm,
    Nat.mod_lt _ hm,hl,h,fun j hj => ⟨rfl,blockStart_add t (hj.trans_lt (Nat.mod_lt _ hm))⟩⟩

theorem periodic_cost (s : Protocol p) (m : ℕ) (e : Edge p) (t : ℕ) :
    cost (periodicTable s m) e t = cost s e (t%m) := by
  simp only [cost,periodic_clock]

theorem periodic_mean (hl : Legal p s) (hm : 0 < m) (e : Edge p) :
    longRate (cost (periodicTable s m) e) = average (cost s e) 0 m := by
  have h : Legal p (periodicTable s m) := restart_legal (fun _ => hl) (blockStart_le m)
  have hper : ∀ i ≥ 0, cost (periodicTable s m) e (i+m) = cost (periodicTable s m) e i := by
    intro i _
    simp only [periodic_cost,Nat.add_mod_right]
  rw [periodic_rate (h.cost_nonneg e) (h.cost_le e) hm hper]
  unfold average blockCost
  congr 1
  exact Finset.sum_congr rfl fun t ht => by
    rw [Nat.zero_add,periodic_cost,Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]

end Attainable
end
