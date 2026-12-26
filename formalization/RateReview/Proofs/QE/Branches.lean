module

public import RateReview.Proofs.QE.Univariate

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


/-- A table row is enabled by a conjunction of sign requirements on the parameters. -/
abbrev Guard := Tests Poly
abbrev Cases (α : Type) := List (Guard × α)

def active (x : List ℝ) (g : Guard) := checks g fun f => (sign (polyValue f x) : ℤ)

variable {α β γ : Type}

def out (a : α) : Cases α := [([],a)]

def bindC (t : Cases α) (f : α → Cases β) : Cases β :=
  t.flatMap fun s => (f s.2).map fun u => (s.1 ++ u.1,u.2)

def signC (f : Poly) : Cases ℤ := ([-1,0,1] : List ℤ).map fun z => ([(f,z)],z)

/-- Exactly one enabled output. The table may contain redundant rows. -/
def Runs (x : List ℝ) (t : Cases α) (a : α) : Prop :=
  ∀ b, (∃ g, (g,b) ∈ t ∧ active x g) ↔ b = a

section
variable [Primcodable α] [Primcodable β] [Primcodable γ]

@[fun_prop] theorem pr_out : Primrec (@out α) := by unfold out; fun_prop

@[fun_prop] theorem pr_bindC {t : γ → Cases α} {f : γ → α → Cases β}
    (ht : Primrec t) (hf : Primrec (fun p : γ × α => f p.1 p.2)) :
    Primrec (fun a => bindC (t a) (f a)) := by
  unfold bindC
  fun_prop

@[fun_prop] theorem pr_signC : Primrec signC := by unfold signC; fun_prop

@[fun_prop] theorem pr_active : PrimrecPred (active []) := by
  refine (show PrimrecPred (fun g : Guard => ∀ t ∈ g, signInt (ground t.1).1 = t.2)
    by fun_prop).of_eq ?_
  intro g
  simp only [active,checks,← sign_fraction,ground_eq]

end

variable {x : List ℝ} {t : Cases α} {a : α} {b : β}

@[simp] theorem active_nil : active x [] := by simp [active,checks]

@[simp] theorem active_append (g h : Guard) :
    active x (g ++ h) ↔ active x g ∧ active x h := by simp only [active,checks,List.forall_mem_append]

theorem runs_out (x : List ℝ) (a : α) : Runs x (out a) a := by intro b; simp [out]

theorem Runs.mem (h : Runs x t a) : ∃ g, (g,a) ∈ t ∧ active x g := (h a).mpr rfl

theorem Runs.unique (h : Runs x t a) {g : Guard} {b : α} (hm : (g,b) ∈ t)
    (ha : active x g) : b = a := (h b).mp ⟨g,hm,ha⟩

theorem Runs.bind {f : α → Cases β} (h : Runs x t a) (hf : Runs x (f a) b) :
    Runs x (bindC t f) b := by
  intro c
  constructor
  · rintro ⟨g,hm,ha⟩
    obtain ⟨⟨u,i⟩,hu,hg⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨v,j⟩,hv,he⟩ := List.mem_map.mp hg
    change (u ++ v,j) = (g,c) at he
    cases he
    obtain ⟨hau,hav⟩ := (active_append _ _).mp ha
    have hi := h.unique hu hau
    subst i
    exact hf.unique hv hav
  · rintro rfl
    obtain ⟨u,hu,hau⟩ := h.mem
    obtain ⟨v,hv,hav⟩ := hf.mem
    exact ⟨u ++ v,List.mem_flatMap.mpr ⟨(u,a),hu,List.mem_map.mpr ⟨(v,c),hv,rfl⟩⟩,
      (active_append _ _).mpr ⟨hau,hav⟩⟩

theorem runs_sign (x : List ℝ) (p : Poly) :
    Runs x (signC p) (sign (polyValue p x) : ℤ) := by
  intro b
  constructor
  · rintro ⟨g,hm,ha⟩
    obtain ⟨z,_,he⟩ := List.mem_map.mp hm
    change ([(p,z)],z) = (g,b) at he
    cases he
    exact (ha (p,b) (by simp)).symm
  · intro h
    refine ⟨[(p,b)],List.mem_map.mpr ⟨b,?_,rfl⟩,?_⟩
    · rw [h]
      rcases (sign (polyValue p x)).trichotomy with hs | hs | hs <;> simp [hs]
    · intro t ht
      rw [List.mem_singleton.mp ht]
      exact h.symm

theorem Runs.iterate {f : α → Cases α} {s : α → α}
    (h : ∀ a, Runs x (f a) (s a)) (ht : Runs x t a) (n : ℕ) :
    Runs x ((fun u => bindC u f)^[n] t) (s^[n] a) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' s]
    exact ih.bind (h _)

end Attainable.QE
end
