module

public import RateReview.Proofs.Independent.Ports

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Independent
open Effective Automata Schedule


variable {p : Plant} {s : Protocol p} {e : Edge p} {v : Vertex p} {t n : ℕ}

variable {α : Type} (s : Protocol p) (F : Edge p → List ℕ → α) (e : Edge p)

/-- The receiver can track a family of possible sender types. -/
def family (l : List ℕ) : Set α := {z | ∃ h, sent s e h = l ∧ F e h = z}

def chooseWord (n : ℕ) (Y : Set α) : List ℕ :=
  if h : ∃ w : List ℕ, w.length = n ∧ family s F e w = Y
  then h.choose else List.replicate n 0

def chooseHistory (n : ℕ) (Y : Set α) (x : α) : List ℕ :=
  if h : ∃ l, sent s e l = chooseWord s F e n Y ∧ F e l = x
  then h.choose else List.replicate n 0

def shrinkWord (l : List ℕ) : List ℕ := chooseWord s F e l.length (family s F e l)

def shrink (l : List ℕ) : List ℕ :=
  chooseHistory s F e l.length (family s F e (sent s e l)) (F e l)

theorem word_spec (l : List ℕ) :
    (shrinkWord s F e l).length = l.length ∧
      family s F e (shrinkWord s F e l) = family s F e l := by
  unfold shrinkWord chooseWord
  split
  · next h => exact h.choose_spec
  · next h => exact (h ⟨l,rfl,rfl⟩).elim

theorem shrink_spec (l : List ℕ) :
    sent s e (shrink s F e l) = shrinkWord s F e (sent s e l) ∧
      F e (shrink s F e l) = F e l := by
  have h : F e l ∈ family s F e (shrinkWord s F e (sent s e l)) := by
    rw [(word_spec s F e _).2]
    exact ⟨l,rfl,rfl⟩
  unfold shrink chooseHistory shrinkWord
  rw [sent_length]
  split
  · next h => exact h.choose_spec
  · next h' =>
    unfold family shrinkWord at h
    rw [sent_length] at h
    exact (h' h).elim

@[simp] theorem shrink_length (l : List ℕ) : (shrink s F e l).length = l.length := by
  simpa only [sent_length] using (congrArg List.length (shrink_spec s F e l).1).trans
    (word_spec s F e _).1

@[simp] theorem word_length (l : List ℕ) : (shrinkWord s F e l).length = l.length :=
  (word_spec s F e l).1

def remember (l : List ℕ) : List ℕ :=
  (l.map (cleanReading p e)).foldl (fun h a => shrink s F e (h++[a])) []

def recalled (l : List (Mail p)) : List ℕ :=
  l.foldl (fun w m => shrinkWord s F e (w ++ [cleanMail p m e])) []

theorem remember_add (l : List ℕ) (a : ℕ) :
    remember s F e (l++[a]) = shrink s F e (remember s F e l ++ [cleanReading p e a]) := by
  simp only [remember,List.map_append,List.map_singleton,List.foldl_append,
    List.foldl_cons,List.foldl_nil]

theorem recalled_add (l : List (Mail p)) (m : Mail p) :
    recalled s F e (l++[m]) = shrinkWord s F e (recalled s F e l ++ [cleanMail p m e]) := by
  simp only [recalled,List.foldl_append,List.foldl_cons,List.foldl_nil]

@[simp] theorem remember_length (l : List ℕ) : (remember s F e l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => simp [remember_add,ih]

@[simp] theorem recalled_length (l : List (Mail p)) : (recalled s F e l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => simp [recalled_add,ih]

theorem remember_fixed (l : List ℕ) :
    shrink s F e (remember s F e l) = remember s F e l := by
  induction l using List.reverseRecOn with
  | nil => exact List.length_eq_zero_iff.mp (shrink_length _ _ _ [])
  | append_singleton l a =>
    rw [remember_add]
    conv_lhs => rw [shrink]
    rw [shrink_length,(shrink_spec s F e _).1,(word_spec s F e _).2,(shrink_spec s F e _).2]
    rfl

theorem recalled_fixed (l : List (Mail p)) :
    shrinkWord s F e (recalled s F e l) = recalled s F e l := by
  induction l using List.reverseRecOn with
  | nil => exact List.length_eq_zero_iff.mp (word_length _ _ _ [])
  | append_singleton l a =>
    rw [recalled_add]
    conv_lhs => rw [shrinkWord]
    rw [word_length,(word_spec s F e _).2]
    rfl

theorem remember_eq {l k : List ℕ} (hl : l.length = k.length)
    (hy : family s F e (sent s e (remember s F e l)) = family s F e (sent s e (remember s F e k)))
    (hx : F e (remember s F e l) = F e (remember s F e k)) :
    remember s F e l = remember s F e k := by
  exact (remember_fixed s F e l).symm.trans ((show shrink s F e (remember s F e l) =
    shrink s F e (remember s F e k) by simp only [shrink,remember_length,hl,hy,hx]).trans
      (remember_fixed s F e k))

theorem recalled_eq {l k : List (Mail p)} (hl : l.length = k.length)
    (hy : family s F e (recalled s F e l) = family s F e (recalled s F e k)) :
    recalled s F e l = recalled s F e k := by
  exact (recalled_fixed s F e l).symm.trans ((show shrinkWord s F e (recalled s F e l) =
    shrinkWord s F e (recalled s F e k) by simp only [shrinkWord,recalled_length,hl,hy]).trans
      (recalled_fixed s F e k))

end Independent

end Attainable
end
