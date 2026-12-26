module

public import RateReview.Proofs.Design.Polynomial

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective QE


def meet (s t : Formula) : Formula := s.flatMap fun l => t.map fun r => l ++ r

@[fun_prop] theorem pr_meet : Primrec (fun z : Formula × Formula => meet z.1 z.2) := by
  unfold meet
  fun_prop

variable {k : ℕ} {s t : Formula}

theorem syntax_meet (h : SyntaxOK k s) (h' : SyntaxOK k t) : SyntaxOK k (meet s t) := by
  intro l hl a ha
  obtain ⟨i,hi,hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact (List.mem_append.mp ha).elim (h i hi a) (h' j hj a)

theorem syntax_append (h : SyntaxOK k s) (h' : SyntaxOK k t) : SyntaxOK k (s ++ t) :=
  fun l hl => (List.mem_append.mp hl).elim (h l) (h' l)

theorem holds_meet (s t : Formula) (l : List ℝ) :
    Holds (meet s t) l ↔ Holds s l ∧ Holds t l := by
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨i,hi,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    exact ⟨⟨i,hi,fun a ha => h a (List.mem_append_left _ ha)⟩,
      ⟨j,hj,fun a ha => h a (List.mem_append_right _ ha)⟩⟩
  · rintro ⟨⟨i,hi,h⟩,⟨j,hj,h'⟩⟩
    exact ⟨i++j,List.mem_flatMap.mpr ⟨_,hi,List.mem_map.mpr ⟨_,hj,rfl⟩⟩,
      fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)⟩

theorem holds_append (s t : Formula) (l : List ℝ) :
    Holds (s ++ t) l ↔ Holds s l ∨ Holds t l := by
  simp only [Holds,List.mem_append,or_and_right,exists_or]

variable {X J : Type} {args : X → List ℝ} {f g : ℕ → X → ℝ} {P Q : ℕ → X → Prop}

def Test (k : ℕ) (args : X → List ℝ) (P : ℕ → X → Prop) :=
  ∃ E : ℕ → Formula, Primrec E ∧ (∀ n, SyntaxOK k (E n)) ∧
    ∀ n x, Holds (E n) (args x) ↔ P n x

theorem Test.iff (h : Test k args P) (he : ∀ n x, P n x ↔ Q n x) : Test k args Q :=
  (funext fun n => funext fun x => propext (he n x) : P = Q) ▸ h

theorem test_true : Test k args (fun _ _ => True) :=
  ⟨_,.const [[]],fun _ => by simp [SyntaxOK],fun _ _ => by simp [Holds]⟩
theorem test_false : Test k args (fun _ _ => False) :=
  ⟨_,.const [],fun _ => by simp [SyntaxOK],fun _ _ => by simp [Holds]⟩

theorem test_const (P : Prop) : Test k args (fun _ _ => P) := by
  by_cases h : P
  · exact test_true.iff fun _ _ => iff_of_true trivial h
  · exact test_false.iff fun _ _ => iff_of_false id h

theorem Expr.nonneg (h : Expr k args f) : Test k args (fun n x => 0 ≤ f n x) := by
  obtain ⟨E,hE,hk,he⟩ := h
  exact ⟨fun n => [[(0,E n)]],by fun_prop,fun _ => by simp [SyntaxOK,hk],
    fun _ _ => by simp [Holds,he]⟩

theorem Expr.pos (h : Expr k args f) : Test k args (fun n x => 0 < f n x) := by
  obtain ⟨E,hE,hk,he⟩ := h
  exact ⟨fun n => [[(1,E n)]],by fun_prop,fun _ => by simp [SyntaxOK,hk],
    fun _ _ => by simp [Holds,he]⟩

theorem Expr.le (h : Expr k args f) (h' : Expr k args g) :
    Test k args (fun n x => f n x ≤ g n x) := (h'.sub h).nonneg.iff fun _ _ => sub_nonneg

theorem Expr.lt (h : Expr k args f) (h' : Expr k args g) :
    Test k args (fun n x => f n x < g n x) := (h'.sub h).pos.iff fun _ _ => sub_pos

theorem Test.and (h : Test k args P) (h' : Test k args Q) :
    Test k args (fun n x => P n x ∧ Q n x) := by
  obtain ⟨E,hE,hk,he⟩ := h
  obtain ⟨F,hF,hk',he'⟩ := h'
  exact ⟨fun n => meet (E n) (F n),by fun_prop,fun n => syntax_meet (hk n) (hk' n),
    fun _ _ => by rw [holds_meet,he,he']⟩

theorem Test.or (h : Test k args P) (h' : Test k args Q) :
    Test k args (fun n x => P n x ∨ Q n x) := by
  obtain ⟨E,hE,hk,he⟩ := h
  obtain ⟨F,hF,hk',he'⟩ := h'
  exact ⟨fun n => E n ++ F n,by fun_prop,fun n => syntax_append (hk n) (hk' n),
    fun _ _ => by rw [holds_append,he,he']⟩

theorem test_all [Fintype J] {P : J → ℕ → X → Prop} (h : ∀ j, Test k args (P j)) :
    Test k args (fun n x => ∀ j, P j n x) := by
  suffices ∀ s : Finset J, Test k args (fun n x => ∀ j ∈ s, P j n x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (test_true (k := k) (args := args))
  | insert i s _ ih => simpa using (h i).and ih

theorem test_some [Fintype J] {P : J → ℕ → X → Prop} (h : ∀ j, Test k args (P j)) :
    Test k args (fun n x => ∃ j, P j n x) := by
  suffices ∀ s : Finset J, Test k args (fun n x => ∃ j ∈ s, P j n x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (test_false (k := k) (args := args))
  | insert i s _ ih => simpa using (h i).or ih

end Design

end Attainable
end
