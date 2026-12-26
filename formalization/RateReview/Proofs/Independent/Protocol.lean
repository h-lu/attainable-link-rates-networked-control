module

public import RateReview.Proofs.Independent.Families

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Independent
open Effective Automata Schedule

variable {p : Plant} {s : Protocol p} {e : Edge p} {v : Vertex p} {t n : ℕ}

variable {α : Type} (s : Protocol p) (F : Edge p → List ℕ → α)

def outgoing (e : Edge p) (l : List ℕ) :=
  s.send e (remember s F e (l.take (l.length - 1)) ++ [cleanReading p e (l.getD (l.length-1) 0)])

def driven (v : Vertex p) (e : Edge p) (l : List (Mail p)) :=
  s.act v ((recalled s F e (l.take (l.length-1)) ++
    [cleanMail p (l.getD (l.length-1) 0) e]).map (mask p e))

def compressed : Protocol p where
  clock := s.clock
  send := outgoing s F
  act v l := if h : atHead p v then driven s F v h.choose l else idle s v l.length

theorem outgoing_add (e : Edge p) (l : List ℕ) (a : ℕ) :
    (compressed s F).send e (l++[a]) = s.send e (remember s F e l ++ [cleanReading p e a]) := by
  simp [compressed,outgoing]

theorem driven_add (v : Vertex p) (e : Edge p) (l : List (Mail p)) (m : Mail p) :
    driven s F v e (l++[m]) =
      s.act v ((recalled s F e l ++ [cleanMail p m e]).map (mask p e)) := by
  simp [driven]

theorem legal_compressed (hs : Legal p s) : Legal p (compressed s F) := by
  refine ⟨hs.1,?_,?_⟩
  · intro e l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l a =>
      intro _
      rw [outgoing_add]
      simpa only [List.length_append,List.length_singleton,remember_length,compressed] using
        hs.2.1 e (remember s F e l ++ [cleanReading p e a]) (by simp)
  · intro v l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l m =>
      intro _
      simp only [compressed]
      split
      · rw [driven_add]
        exact hs.2.2 _ _ (by simp)
      · exact hs.2.2 _ _ (by simp)

theorem bounded_compressed [Finite α] : Schedule.Bounded (compressed s F) := by
  constructor
  · intro e
    refine ⟨Set α × α,inferInstance,fun l =>
      (family s F e (sent s e (remember s F e l)),F e (remember s F e l)),?_⟩
    intro l k a b hl h ha
    have hh := remember_eq s F e hl (congrArg Prod.fst h) (congrArg Prod.snd h)
    simp only [remember_add,outgoing_add,hh,ha,and_self]
  · intro v
    by_cases hv : atHead p v
    · refine ⟨Set α,inferInstance,fun l => family s F hv.choose (recalled s F hv.choose l),?_⟩
      intro l k a b hl h ha
      have hh := recalled_eq s F hv.choose hl h
      simp only [compressed,dite_eq_left hv,recalled_add,driven_add,hh,ha,and_self]
    · refine ⟨Unit,inferInstance,fun _ => (),?_⟩
      intro l k a b hl _ _
      simp [compressed,hv,hl]

def inbox (v : Vertex p) (y : Reports p) (t : ℕ) : Mail p :=
  fun i => if (p.links.get i).2 = v.val then letters p s y t i else 0

theorem inbox_clean (hs : Legal p s) (he : (p.links.get e).2 = v.val)
    (y : Reports p) (n : ℕ) :
    cleanMail p (inbox s v y n) e = letters p s y n e := by
  rw [cleanMail,inbox,ite_eq_left he,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (letters_le hs _ _ _))]

theorem word_sync (hs : Legal p s) (he : (p.links.get e).2 = v.val)
    (y : Reports p) (n : ℕ) :
    sent s e (remember s F e (history p y e n)) =
      recalled s F e (initial (inbox (compressed s F) v y) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : letters p (compressed s F) y n e =
        (compressed s F).send e (history p y e (n+1)) := rfl
    rw [hist_add,remember_add,(shrink_spec s F e _).1,sent_add,ih,initial_succ,
      recalled_add,inbox_clean _ (legal_compressed s F hs) he,ht,hist_add,outgoing_add]

theorem obs_clean (hp : Valid p) (e : Edge p) {y : Reports p} {x : State p}
    (hr : ∀ v, Reading p v (x v) (y t v)) :
    cleanReading p e (observed p y e t) = observed p y e t := by
  rw [cleanReading,obs_eq hp,alphabet_eq hp]
  exact Nat.mod_eq_of_lt (hr (source hp e)).1

theorem compressed_cmd (hp : IndependentPlant p) (hs : Legal p s) (he : incident p e v)
    {y : Reports p} {x : State p} (hr : ∀ v, Reading p v (x v) (y t v)) :
    commands p (compressed s F) y t v =
      respond s v e (remember s F e (history p y e t) ++ [observed p y e t]) := by
  change (compressed s F).act v (initial (inbox (compressed s F) v y) (t+1)) = _
  rw [initial_succ,respond]
  change (if h : atHead p v then driven s F v h.choose _ else idle s v _) = _
  split
  · next h =>
    have ha := h.choose_spec
    rw [show h.choose = e from head_chosen hp h he] at ha ⊢
    rw [ite_eq_left ha,driven_add,inbox_clean _ (legal_compressed s F hs) ha,
        ← word_sync s F hs ha,sent_add]
    change s.act v ((_ ++ [(compressed s F).send e (history p y e (t+1))]).map _) = _
    rw [hist_add,outgoing_add,obs_clean hp.1 e hr]
  · next h =>
    rw [ite_eq_right (fun hh => h ⟨e,hh⟩)]
    simp

theorem idle_compressed (hv : ¬atHead p v) (y : Reports p) (t : ℕ) :
    commands p (compressed s F) y t v = idle s v (t+1) := by
  rw [command_idle hv]
  simp [idle,compressed,hv]

theorem compressed_first (hp : IndependentPlant p) (hs : Legal p s)
    {y : Reports p} {x : State p} (hr : ∀ v, Reading p v (x v) (y 0 v)) :
    commands p (compressed s F) y 0 = commands p s y 0 := by
  funext v
  by_cases hv : atHead p v
  · have he : incident p hv.choose v := .inr hv.choose_spec
    rw [compressed_cmd s F hp hs he hr,command_local hp he,hist_add]
    rfl
  · rw [idle_compressed s F hv,command_idle hv]

end Independent

end Attainable
end
