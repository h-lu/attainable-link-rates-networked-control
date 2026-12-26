module

public import RateReview.Proofs.Ternary.Lower

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ternary
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}

variable {T : ℕ × List ℕ → Prop} {w : List Bool} {z : List ℕ}

def Branch (T : ℕ × List ℕ → Prop) (n : ℕ) := ∃ x : ℕ → ℕ, ∀ i, T (n,initial x i)

/-- A computable sequence of finite guesses need not have a computable
limit. Only the class with an effective window bound requires a modulus. -/
structure Samples (T : ℕ × List ℕ → Prop) (X : Kind) (n : ℕ) where
  data : ℕ → ℕ → ℕ
  budget : ℕ → ℕ
  valid : ∀ s i, i ≤ s → T (n,initial (data s) i)
  size : ∀ k s, budget k ≤ s → reserve (data s) k ≤ budget k
  effective : X = .C ∨ X = .D → Computable fun z : ℕ × ℕ => data z.1 z.2
  modulus : X = .D → Computable budget

theorem stable {X} (h : ∀ i, T (n,initial x i)) (hc : X = .C ∨ X = .D → Computable x) :
    Nonempty (Samples T X n) :=
  ⟨⟨fun _ => x,reserve x,fun _ i _ => h i,fun _ _ _ => le_rfl,
    fun hx => (hc hx).comp .snd,fun hx => c_reserve (hc (.inr hx))⟩⟩

theorem approximations {d : ℕ → ℕ → ℕ}
    (hv : ∀ s i, i ≤ s → T (n,initial (d s) i))
    (hc : Computable fun z : ℕ × ℕ => d z.1 z.2)
    (h : ∀ i, ∀ᶠ s in atTop, d s i = x i) : Nonempty (Samples T .C n) := by
  have hb (k) : ∃ b, ∀ s ≥ b, reserve (d s) k ≤ b := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp ((eventually_all_finset (Finset.range k)).mpr
      (fun i _ => h i))
    refine ⟨m+reserve x k,fun s hs => ?_⟩
    rw [reserve_congr (y := x) fun i hi => hm s (by omega) i (Finset.mem_range.mpr hi)]
    exact Nat.le_add_left _ _
  choose b hb using hb
  exact ⟨⟨d,b,hv,hb,fun _ => hc,by simp⟩⟩

def Encodes (T : ℕ × List ℕ → Prop) (X : Kind) (U : ℕ → Prop) : Prop :=
  PrimrecPred T ∧ (∀ n, Branch T n → U n) ∧ (∀ n, U n → Nonempty (Samples T X n))

open Contest Index

def chosen (x : ℕ → ℕ) (i : ℕ) := (x i).unpair.1

def arbitrary (v : ℕ × List ℕ) :=
  v.2 = [] ∨ done (node v.1 (initial (chosen (table v.2)) (v.2.length-1)))
    (v.2.getD (v.2.length-1) 0).unpair.2

theorem arbi (x : ℕ → ℕ) (n i) :
    arbitrary (n,initial x (i+1)) ↔ done (node n (initial (chosen x) i)) (x i).unpair.2 := by
  have he : initial (chosen (table (initial x (i+1)))) i = initial (chosen x) i :=
    initial_congr fun j hj => by simp only [chosen,table,getD_initial (by omega : j < i+1)]
  have hn : initial x (i+1) ≠ [] := by simp [initial_succ]
  simp only [arbitrary,length_initial,Nat.add_sub_cancel,hn,he,getD_initial (Nat.lt_succ_self _),false_or]

theorem analytic : Encodes arbitrary .A Analytic := by
  refine ⟨by unfold arbitrary chosen; fun_prop,fun n h => ?_,fun n h => ?_⟩
  · obtain ⟨x,hx⟩ := h
    exact ⟨chosen x,fun i => (halts_iff _).mpr ⟨_,(arbi ..).mp (hx (i+1))⟩⟩
  obtain ⟨x,hx⟩ := h
  choose b hb using fun i => (halts_iff _).mp (hx i)
  let y := fun i => Nat.pair (x i) (b i)
  have he : chosen y = x := by funext i; simp [chosen,y]
  apply stable (x := y) _ (by simp)
  rintro (_|i)
  · exact Or.inl rfl
  rw [arbi,he]; simpa only [y,Nat.unpair_pair] using hb i

def fast (v : ℕ × List ℕ) :=
  v.2.length < 2 ∨ done (slice v.1 (Nat.pair (v.2.getD 0 0) (v.2.length-2)))
    (v.2.getD (v.2.length-1) 0)

theorem fast_iff (x : ℕ → ℕ) (n i) :
    fast (n,initial x (i+2)) ↔ done (slice n (Nat.pair (x 0) i)) (x (i+1)) := by
  simp only [fast,length_initial,show ¬ i+2 < 2 by omega,false_or,Nat.add_sub_cancel,
    show i+2-1=i+1 by omega,getD_initial (by omega : 0 < i+2),
    getD_initial (by omega : i+1 < i+2)]

theorem third_level : Encodes fast .D Third := by
  refine ⟨by unfold fast; fun_prop,fun n h => ?_,fun n h => ?_⟩
  · obtain ⟨x,hx⟩ := h
    exact ⟨x 0,fun i => (halts_iff _).mpr ⟨_,(fast_iff ..).mp (hx (i+2))⟩⟩
  obtain ⟨a,ha⟩ := h
  obtain ⟨w,hw,he⟩ := c_search (P := fun i t => done (slice n (Nat.pair a i)) t)
    (by fun_prop) (fun i => (halts_iff _).mp (ha i))
  let x (i : ℕ) := if i = 0 then a else w (i-1)
  have hc : Computable x := c_ite (by fun_prop) (.const _) (hw.comp (by fun_prop))
  apply stable (x := x) _ (fun _ => hc)
  rintro (_|(_|i))
  · exact .inl (by simp)
  · exact .inl (by simp)
  rw [fast_iff]
  simpa [x] using he i

end Ternary

end Attainable
end
