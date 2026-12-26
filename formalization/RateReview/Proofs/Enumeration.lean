module

public import RateReview.Proofs.Validity

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


variable {α β : Type}

def words (l : List α) (n : ℕ) : List (List α) :=
  (fun s : List (List α) => l.flatMap fun a => s.map (a :: ·))^[n] [[]]

theorem mem_words {l u : List α} {n : ℕ} :
    u ∈ words l n ↔ u.length = n ∧ ∀ i ∈ u, i ∈ l := by
  induction n generalizing u with
  | zero => simp [words]; intro h; simp [h]
  | succ n ih =>
    rw [show words l (n+1) = l.flatMap fun a => (words l n).map (a :: ·)
        from Function.iterate_succ_apply' _ _ _,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hu⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
      obtain ⟨hr,hc⟩ := ih.mp hb
      simpa [hr,ha] using hc
    · rintro ⟨he,h⟩
      cases u with
      | nil => simp at he
      | cons a u =>
        exact ⟨a,h _ (by simp),List.mem_map.mpr ⟨u,ih.mpr ⟨Nat.succ.inj he,
          fun i hi => h _ (List.mem_cons_of_mem _ hi)⟩,rfl⟩⟩

theorem mem_words_initial {f : ℕ → α} {l : List α} {n : ℕ} (h : ∀ i < n, f i ∈ l) :
    initial f n ∈ words l n := by
  refine mem_words.mpr ⟨length_initial _ _,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact h _ (List.mem_range.mp hi)

theorem getD_initial {f : ℕ → α} {i n : ℕ} (hi : i < n) (d : α) :
    (initial f n).getD i d = f i := get_range _ _ _ hi

theorem initial_getD (l : List α) (d : α) : initial (fun i => l.getD i d) l.length = l := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [initial,List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hi]

theorem mem_words_ofFn {n : ℕ} {f : Fin n → α} {l : List α} (h : ∀ i, f i ∈ l) :
    List.ofFn f ∈ words l n := by
  refine mem_words.mpr ⟨List.length_ofFn,?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact h i

@[fun_prop] theorem pr_words [Primcodable α] :
    Primrec (fun t : List α × ℕ => words t.1 t.2) := by
  unfold words; fun_prop

@[fun_prop] theorem pr_initial [Primcodable α] [Primcodable β] {f : α → ℕ → β} {n : α → ℕ}
    (hf : Primrec (fun z : α × ℕ => f z.1 z.2)) (hn : Primrec n) :
    Primrec (fun a => initial (f a) (n a)) := by unfold initial; fun_prop

@[fun_prop] theorem pr_min : Primrec (fun z : ℕ × ℕ => min z.1 z.2) := Primrec.nat_min
@[fun_prop] theorem pr_max : Primrec (fun z : ℕ × ℕ => max z.1 z.2) := Primrec.nat_max

def mass (p : Plant) := p.peaks.sum + (p.nodes.map fun d => d.1.length + d.2.2.length).sum
def symbols (p : Plant) := List.range (mass p + 1)
def mails (p : Plant) := words (symbols p) p.links.length
def observations (p : Plant) := words (symbols p) p.nodes.length
def histories (p : Plant) (n : ℕ) := words (observations p) n

@[fun_prop] theorem pr_mass : Primrec mass := by
  unfold mass
  fun_prop

@[fun_prop] theorem pr_symbols : Primrec symbols := by
  unfold symbols
  fun_prop

@[fun_prop] theorem pr_mails : Primrec mails := by
  unfold mails
  fun_prop

@[fun_prop] theorem pr_observations : Primrec observations := by
  unfold observations
  fun_prop

@[fun_prop] theorem pr_histories : Primrec (fun t : Plant × ℕ => histories t.1 t.2) := by
  unfold histories
  fun_prop

variable {p : Plant}

theorem peak_le (p : Plant) (e : Edge p) : peak p e ≤ mass p := by
  unfold peak mass
  by_cases h : e.val < p.peaks.length
  · rw [List.getD_eq_getElem _ _ h]
    exact (List.le_sum_of_mem (List.getElem_mem _)).trans (Nat.le_add_right _ _)
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

theorem local_le (p : Plant) (v : Vertex p) :
    (actions p v).length + (fibers p v).length ≤ mass p := by
  apply le_trans _ (Nat.le_add_left _ _)
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨_,List.get_mem p.nodes v,rfl⟩)

theorem action_le (p : Plant) (v : Vertex p) : (actions p v).length ≤ mass p :=
  (Nat.le_add_right _ _).trans (local_le p v)

theorem reading_le {v : Vertex p} {x : Vec (dim p v)} {i : ℕ} (h : Reading p v x i) :
    i ≤ mass p := h.1.le.trans ((Nat.le_add_left _ _).trans (local_le p v))

theorem mem_symbols {a : ℕ} : a ∈ symbols p ↔ a ≤ mass p := by simp [symbols]

theorem reading_history {n : ℕ} {x : ℕ → State p} {y : ℕ → Vertex p → ℕ}
    (h : ∀ t < n, ∀ v, Reading p v (x t v) (y t v)) :
    initial (fun t => List.ofFn (y t)) n ∈ histories p n := by
  apply mem_words_initial
  intro t ht
  exact mem_words_ofFn fun v => mem_symbols.mpr (reading_le (h t ht v))

end Effective

end Attainable
end
