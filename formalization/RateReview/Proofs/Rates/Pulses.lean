module

public import RateReview.Proofs.Rates.Choice

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

open Nat.Partrec

def ran (i s : ℕ) := (Code.evaln s (Denumerable.ofNat Code i) 0).isSome = true
def stops (i s : ℕ) := ran i s ∧ ∀ t < s, ¬ran i t

@[fun_prop] theorem pr_ran : PrimrecPred fun z : ℕ × ℕ => ran z.1 z.2 := by
  unfold ran; fun_prop

@[fun_prop] theorem pr_stops : PrimrecPred fun z : ℕ × ℕ => stops z.1 z.2 := by
  unfold stops; fun_prop

theorem stop_iff (i) : halts i ↔ ∃ s, stops i s := by
  have he : halts i ↔ ∃ s, ran i s := by
    simp [halts,ran,Code.eval_eq_rfindOpt,Nat.rfindOpt_dom,Option.isSome_iff_exists]
  rw [he]
  exact ⟨fun h => ⟨_,Nat.find_spec h,fun _ hl => Nat.find_min h hl⟩,
    fun h => h.imp fun _ ht => ht.1⟩

theorem unique {i s t} (hs : stops i s) (ht : stops i t) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact (ht.2 s h hs.1).elim
  · exact h
  exact (hs.2 t h ht.1).elim

theorem no_bounds {g : ℕ → ℕ} (hg : Computable g) (h : ∀ i s, stops i s → s ≤ g i) :
    False := by
  have hc : ComputablePred fun i => ∃ s < g i + 1, stops i s :=
    c_exists (Primrec.succ.to_comp.comp hg) pr_stops.computablePred
  apply undecidable_halts
  apply hc.of_eq
  intro i
  rw [stop_iff]
  exact ⟨fun he => he.imp fun _ ht => ht.2,
    fun he => he.imp fun _ ht => ⟨Nat.lt_succ_of_le (h _ _ ht),ht⟩⟩

def row (k : ℕ) := (k/2).unpair.1
def index (k : ℕ) := (k/2).unpair.2
def normal (i s : ℕ) := 2 * Nat.pair i s
def alert (i s : ℕ) := normal i s + 1
def flash (k : ℕ) := k%2 ≠ 0 ∧ stops (row k) (index k)

@[fun_prop] theorem pr_row : Primrec row := by unfold row; fun_prop
@[fun_prop] theorem pr_index : Primrec index := by unfold index; fun_prop
@[fun_prop] theorem pr_flash : PrimrecPred flash := by unfold flash; fun_prop

@[simp] theorem normal_row (i s) : row (normal i s) = i := by simp [row,normal,Nat.unpair_pair]
@[simp] theorem normal_even (i s) : normal i s % 2 = 0 := by simp [normal]
theorem delay (i s) : s ≤ normal i s := by unfold normal; have := Nat.right_le_pair i s; omega
@[simp] theorem alert_row (i s) : row (alert i s) = i := by
  simp [row,alert,normal,show (2*Nat.pair i s+1)/2 = Nat.pair i s by omega,Nat.unpair_pair]

theorem flashing {i s} (h : stops i s) : flash (alert i s) := by
  simpa [flash,alert_row,index,show alert i s / 2 = Nat.pair i s by
    unfold alert normal; omega,Nat.unpair_pair,show alert i s % 2 ≠ 0 by unfold alert normal; omega]

theorem fade (m) : ∃ k, ∀ n ≥ k, flash n → m ≤ row n := by
  let t (i) := if h : halts i then ((stop_iff i).mp h).choose else 0
  let g i := alert i (t i)
  obtain ⟨k,hk⟩ := ((Finset.range m).finite_toSet.image g).bddAbove
  refine ⟨k+1,fun n hn h => ?_⟩
  by_contra! hx
  have hle := hk (mem_image_of_mem g (Finset.mem_range.mpr hx))
  have he := (stop_iff _).mpr ⟨_,h.2⟩
  have ht : t (row n) = index n := by
    unfold t
    rw [dite_eq_left he]
    exact unique (Exists.choose_spec _) h.2
  have hh : Nat.pair (row n) (index n) = n/2 := Nat.pair_unpair _
  have hz : g (row n) = n := by
    unfold g
    rw [ht,alert,normal,hh]
    have := h.1; omega
  omega

end Rates

end Attainable
end
