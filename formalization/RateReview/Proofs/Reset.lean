module

public import RateReview.Proofs.Periodic

/-! Restarting a safe table at an arbitrary time. The new local histories remove the
entire earlier prefix. Normalization affects only padded, physically impossible inputs. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

variable {p : Plant} {τ : Row} {s : Protocol p} {n : ℕ} {r r' : ℝ}

theorem SafeThrough.mono (h : SafeThrough p s r n) (hr : r' ≤ r) :
    SafeThrough p s r' n := by
  intro x y hx hw
  apply h x y hx
  intro t ht
  exact ⟨(hw t ht).1, fun v j => ((hw t ht).2 v j).trans hr⟩

theorem SafeAt.mono (h : SafeAt p s r) (hr : r' ≤ r) : SafeAt p s r' :=
  ⟨h.1, fun m => (h.2 m).mono hr⟩

theorem Safe.rational (h : Safe p τ s) :
    ∃ q : ℚ, Radius τ q ∧ SafeAt p s q := by
  obtain ⟨r,hr,hs⟩ := h
  cases τ with
  | base =>
    change r = 1 at hr
    subst r
    exact ⟨1, Rat.cast_one, by simpa using hs⟩
  | reserve =>
    obtain ⟨q,hq,hqr⟩ := exists_rat_btwn (show 1 < r from hr)
    exact ⟨q,hq,hs.mono hqr.le⟩

theorem Radius.one_le (h : Radius τ r) : 1 ≤ r := by
  cases τ with
  | base => exact (show r = 1 from h).ge
  | reserve => exact (show 1 < r from h).le

theorem Safe.base (h : Safe p τ s) : Safe p .base s := by
  obtain ⟨r,hr,hs⟩ := h
  exact ⟨1,rfl,hs.mono hr.one_le⟩

theorem AtDepth.mem (hp : Valid p) {x : State p} (hx : AtDepth p x) : x ∈ target p := by
  apply hx
  intro v j
  rw [sub_self,abs_zero]
  exact_mod_cast hp.2.2.2.2.1.le

@[simp] theorem length_initial {α : Type} (f : ℕ → α) (n : ℕ) :
    (initial f n).length = n := by simp [initial]

theorem initial_succ {α : Type} (f : ℕ → α) (n : ℕ) :
    initial f (n+1) = initial f n ++ [f n] := by simp [initial, List.range_succ]

theorem initial_add {α : Type} (f : ℕ → α) (a n : ℕ) :
    initial f (a+n) = initial f a ++ initial (fun i => f (a+i)) n := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    rw [← Nat.add_assoc, initial_succ, ih, initial_succ, List.append_assoc]

theorem initial_tail {α : Type} (f : ℕ → α) (a n : ℕ) :
    (initial f (a+n)).drop a = initial (fun i => f (a+i)) n := by
  rw [initial_add, List.drop_append]
  simp

theorem initial_congr {α : Type} {f g : ℕ → α} (he : ∀ i < n, f i = g i) :
    initial f n = initial g n :=
  List.map_congr_left fun i hi => he i (List.mem_range.mp hi)

theorem map_initial {α β : Type} (u : α → β) (f : ℕ → α) (n : ℕ) :
    (initial f n).map u = initial (fun i => u (f i)) n := by
  simp [initial,Function.comp_def]

/-- At global time t, run table F t starting at tick d t. -/
def restart (F : ℕ → Protocol p) (d : ℕ → ℕ) : Protocol p where
  clock e t := (F t).clock e (t - d t)
  send e h :=
    let t := h.length - 1
    (F t).send e ((h.drop (d t)).map (cleanReading p e))
  act v h :=
    let t := h.length - 1
    (F t).act v ((h.drop (d t)).map (cleanMail p))

theorem restart_legal {F : ℕ → Protocol p} {d : ℕ → ℕ}
    (hf : ∀ t, Legal p (F t)) (hd : ∀ t, d t ≤ t) : Legal p (restart F d) := by
  refine ⟨fun e t => (hf t).1 e _, ?_, ?_⟩
  · intro e h hh
    have hl := List.length_pos_iff.mpr hh
    have hle := hd (h.length-1)
    have hn : ((h.drop (d (h.length-1))).map (cleanReading p e)) ≠ [] := by
      rw [← List.length_pos_iff,List.length_map,List.length_drop]
      omega
    have hw := (hf (h.length-1)).2.1 e _ hn
    rw [List.length_map,List.length_drop, Nat.sub_right_comm] at hw
    exact hw
  · intro v h hh
    have hl := List.length_pos_iff.mpr hh
    have hle := hd (h.length-1)
    apply (hf (h.length-1)).2.2
    rw [← List.length_pos_iff,List.length_map,List.length_drop]
    omega

theorem letters_le (hs : Legal p s) (y : ℕ → Vertex p → ℕ) (t : ℕ) (e : Edge p) :
    letters p s y t e ≤ peak p e := by
  unfold letters
  exact (hs.2.1 _ _ (by simp [← List.length_pos_iff])).2.trans (hs.1 _ _).2

theorem restart_letters (hp : Valid p) {F : ℕ → Protocol p} {d : ℕ → ℕ}
    {a t : ℕ} (ht : F (a+t) = s) (hd : d (a+t) = a)
    {x : ℕ → State p} {y : ℕ → Vertex p → ℕ}
    (hy : ∀ i ≤ t, ∀ v, Reading p v (x (a+i) v) (y (a+i) v)) :
    letters p (restart F d) y (a+t) = letters p s (fun i => y (a+i)) t := by
  funext e
  simp only [letters,restart,length_initial, Nat.add_sub_cancel,ht,hd]
  rw [Nat.add_assoc a t 1, initial_tail, map_initial]
  apply congrArg (s.send e)
  apply initial_congr
  intro i hi
  have hj := tail_lt hp e
  unfold cleanReading
  rw [alphabet_eq hp, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
  exact Nat.mod_eq_of_lt (hy i (by omega) _).1

theorem restart_act (F : ℕ → Protocol p) (d : ℕ → ℕ) (v : Vertex p) (h : List (Mail p)) :
    (restart F d).act v h =
      (F (h.length-1)).act v ((h.drop (d (h.length-1))).map (cleanMail p)) := rfl

theorem restart_commands (hp : Valid p) (hs : Legal p s) {F : ℕ → Protocol p}
    {d : ℕ → ℕ} {a t : ℕ} (ht : ∀ i ≤ t, F (a+i) = s ∧ d (a+i) = a)
    {x : ℕ → State p} {y : ℕ → Vertex p → ℕ}
    (hy : ∀ i ≤ t, ∀ v, Reading p v (x (a+i) v) (y (a+i) v)) :
    commands p (restart F d) y (a+t) = commands p s (fun i => y (a+i)) t := by
  funext v
  simp only [commands,restart_act,length_initial,Nat.add_sub_cancel,(ht t le_rfl).1,
    (ht t le_rfl).2]
  rw [Nat.add_assoc a t 1, initial_tail, map_initial]
  apply congrArg (s.act v)
  apply initial_congr
  intro i hi
  have hit : i ≤ t := by omega
  funext e
  unfold cleanMail
  rw [restart_letters hp (ht i hit).1 (ht i hit).2
    (fun j hj => hy j (hj.trans hit))]
  dsimp only
  split
  · exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (letters_le hs _ i e))
  · exact Nat.zero_mod _

theorem commands_congr {y z : ℕ → Vertex p → ℕ} {t : ℕ}
    (h : ∀ i ≤ t, y i = z i) : commands p s y t = commands p s z t := by
  funext v
  apply congrArg (s.act v)
  apply initial_congr
  intro i hi
  funext e
  split
  · apply congrArg (s.send e)
    apply initial_congr
    intro j hj
    rw [h j (by omega)]
  · rfl

theorem SafeThrough.pred (hp : Valid p) (hr : 0 ≤ r) (hs : SafeThrough p s r (n+1)) :
    SafeThrough p s r n := by
  intro x y hx hw t ht
  choose y₀ hy₀ using fun v => (hp.2.2.2.1 v).2.2.2.2.2.2 (x n v)
  let z (i : ℕ) := if i = n then y₀ else y i
  let w (i : ℕ) := if i = n+1 then update p (x n) (commands p s z n) else x i
  have he : ∀ i ≤ n, w i = x i := fun i hi => ite_eq_right (by omega)
  have hstep : ∀ i < n+1, (∀ v, Reading p v (w i v) (z i v)) ∧
      InCube p r (update p (w i) (commands p s z i)) (w (i+1)) := by
    intro i hi
    rw [he i (by omega)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · have hz : ∀ j ≤ i, z j = y j := fun j hj => ite_eq_right (by omega)
      rw [hz i le_rfl, he (i+1) h, commands_congr hz]
      exact hw i h
    · refine ⟨by simpa [z] using hy₀, ?_⟩
      intro v j
      simpa [w] using hr
  rw [← he (t+1) ht]
  exact hs w z ((he 0 (Nat.zero_le _)).symm ▸ hx) hstep t (by omega)

theorem SafeThrough.prefix (hp : Valid p) (hr : 0 ≤ r) {m : ℕ}
    (hs : SafeThrough p s r m) (hn : n ≤ m) : SafeThrough p s r n := by
  induction m, hn using Nat.le_induction with
  | base => exact hs
  | succ _ _ ih => exact ih (hs.pred hp hr)

/-- It suffices to cover every tick by the corresponding prefix of a safe table.
No independence between the node states is used at a boundary. -/
theorem restart_safe (hp : Valid p) (hr : 0 ≤ r) {F : ℕ → Protocol p} {d : ℕ → ℕ}
    (h : ∀ t < n, ∃ (a i m : ℕ) (s : Protocol p), t = a+i ∧ i < m ∧
      Legal p s ∧ SafeThrough p s r m ∧ ∀ j ≤ i, F (a+j) = s ∧ d (a+j) = a) :
    SafeThrough p (restart F d) r n := by
  intro x y hx hw t ht
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    obtain ⟨a,i,m,s,rfl,hi,hl,hs,ha⟩ := h t ht
    have hxa : x a ∈ target p := by
      cases a with
      | zero => exact hx
      | succ a => exact (ih a (by omega) (by omega)).mem hp
    have hy : ∀ j ≤ i, ∀ v, Reading p v (x (a+j) v) (y (a+j) v) :=
      fun j hj => (hw _ (by omega : a+j < n)).1
    -- Only i+1 ticks of the current table are needed. Extend the trial after
    -- that prefix by total readings and an undisturbed update.
    have hprefix : SafeThrough p s r (i+1) := by
      exact hs.prefix hp hr (by omega)
    have hres := hprefix (fun j => x (a+j)) (fun j => y (a+j)) (by simpa using hxa)
    apply hres _ i (Nat.lt_succ_self i)
    intro j hj
    have hji : j ≤ i := by omega
    refine ⟨hy j hji, ?_⟩
    have hc := restart_commands hp hl (a := a) (t := j) (F := F) (d := d)
      (fun l hl => ha l (hl.trans hji)) (fun l hl => hy l (hl.trans hji))
    rw [← hc, ← Nat.add_assoc]
    exact (hw _ (by omega : a+j < n)).2

end Attainable
end
