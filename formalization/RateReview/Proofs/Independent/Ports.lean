module

public import RateReview.Proofs.Schedule.Compile

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Independent
open Effective Automata Schedule


variable {p : Plant} {s : Protocol p} {e : Edge p} {v : Vertex p} {t n : ℕ}


def incident (p : Plant) (e : Edge p) (v : Vertex p) : Prop :=
  (p.links.get e).1 = v.val ∨ (p.links.get e).2 = v.val
def source (hp : Valid p) (e : Edge p) : Vertex p := ⟨_,tail_lt hp e⟩
def atHead (p : Plant) (v : Vertex p) := ∃ e, (p.links.get e).2 = v.val

theorem end_at (p : Plant) (e : Edge p) :
    ends (network p) e.val = p.links.get e := getD_fin _ _ _

theorem unique (hp : IndependentPlant p) {a b : Edge p}
    (ha : incident p a v) (hb : incident p b v) : a = b := by
  by_contra h
  apply hp.2.2
  refine ⟨a.val,b.val,⟨a.isLt,b.isLt,fun he => h (Fin.ext he)⟩,?_⟩
  rw [end_at,end_at]
  rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h,h'] <;> tauto

theorem head_chosen (hp : IndependentPlant p) (h : atHead p v) (he : incident p e v) :
    Classical.choose h = e :=
  unique hp (.inr (Classical.choose_spec h)) he

theorem src_inc (hp : Valid p) (e : Edge p) : incident p e (source hp e) := .inl rfl

theorem obs_eq (hp : Valid p) (y : Reports p) (e : Edge p) (t : ℕ) :
    observed p y e t = y t (source hp e) := getD_ofFn _ _ (source hp e)

def history (p : Plant) (y : Reports p) (e : Edge p) (n : ℕ) :=
  initial (observed p y e) n

@[simp] theorem hist_length (p : Plant) (y : Reports p) (e : Edge p) (n : ℕ) :
    (history p y e n).length = n := length_initial _ _

theorem hist_add (p : Plant) (y : Reports p) (e : Edge p) (n : ℕ) :
    history p y e (n+1) = history p y e n ++ [observed p y e n] := initial_succ _ _

theorem take_history {α : Type} (f : ℕ → α) (h : t ≤ n) :
    (initial f n).take t = initial f t := by
  rw [initial,← List.map_take,List.take_range,min_eq_left h]; rfl

def sent (s : Protocol p) (e : Edge p) (l : List ℕ) :=
  initial (fun t => s.send e (l.take (t+1))) l.length

@[simp] theorem sent_length (s : Protocol p) (e : Edge p) (l : List ℕ) :
    (sent s e l).length = l.length := length_initial _ _

theorem sent_add (s : Protocol p) (e : Edge p) (l : List ℕ) (a : ℕ) :
    sent s e (l++[a]) = sent s e l ++ [s.send e (l++[a])] := by
  rw [sent,List.length_append,List.length_singleton,initial_succ,sent]
  have he : (l ++ [a]).take (l.length+1) = l++[a] := by simp
  rw [he]
  congr 1
  exact initial_congr fun i hi => congrArg _ (List.take_append_of_le_length hi)

def mask (p : Plant) (e : Edge p) (a : ℕ) : Mail p := fun i => if i = e then a else 0
def idle (s : Protocol p) (v : Vertex p) (n : ℕ) := s.act v (List.replicate n 0)

def respond (s : Protocol p) (v : Vertex p) (e : Edge p) (l : List ℕ) :=
  if (p.links.get e).2 = v.val then s.act v ((sent s e l).map (mask p e))
  else idle s v l.length

theorem incoming_eq (hp : IndependentPlant p) (he : (p.links.get e).2 = v.val)
    (s : Protocol p) (y : Reports p) (n : ℕ) :
    initial (fun t i => if (p.links.get i).2 = v.val then letters p s y t i else 0) n =
      (sent s e (history p y e n)).map (mask p e) := by
  rw [sent,hist_length,map_initial]
  apply initial_congr
  intro t ht
  funext i
  rw [mask]
  by_cases hi : (p.links.get i).2 = v.val
  · have h := unique hp (b := e) (.inr hi) (.inr he)
    subst i
    simp only [he,ite_true,letters,history,take_history _ ht]
    rfl
  · have h : i ≠ e := by rintro rfl; contradiction
    rw [ite_eq_right hi,ite_eq_right h]

theorem command_idle (h : ¬atHead p v) (s : Protocol p) (y : Reports p) (t : ℕ) :
    commands p s y t v = idle s v (t+1) := by
  have he (a : ℕ) :
      (fun i => if (p.links.get i).2 = v.val then letters p s y a i else 0) = (0 : Mail p) :=
    funext fun i => ite_eq_right (fun h' => h ⟨i,h'⟩)
  rw [commands,funext he]
  simp [idle,initial]

theorem command_local (hp : IndependentPlant p) (he : incident p e v)
    (s : Protocol p) (y : Reports p) (t : ℕ) :
    commands p s y t v = respond s v e (history p y e (t+1)) := by
  unfold respond
  split
  · next h => rw [commands,incoming_eq hp h]
  · next h =>
    have hn : ¬atHead p v := by
      rintro ⟨i,hi⟩
      obtain rfl := unique hp (.inr hi) he
      contradiction
    rw [command_idle hn,hist_length]

theorem command_hist (hp : IndependentPlant p) (he : incident p e v)
    {y z : Reports p} (h : history p y e n = history p z e n) (ht : t < n) :
    commands p s y t v = commands p s z t v := by
  rw [command_local hp he,command_local hp he]
  exact congrArg _ (by simpa [history,take_history _ ht] using congrArg (List.take (t+1)) h)

end Independent

end Attainable
end
