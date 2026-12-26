module

public import RateReview.Proofs.Flow.Limit

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Flow
open Effective QE


variable {g : TestGraph} {b : List Fraction}

variable {u v z : ℕ} {l m : List (Arc g)} {a : Arc g}

inductive Path (g : TestGraph) : ℕ → List (Arc g) → ℕ → Prop
  | nil (u : ℕ) : Path g u [] u
  | cons {u v z : ℕ} {a : Arc g} {l : List (Arc g)} : endpoints g a = (u,v) → Path g v l z → Path g u (a::l) z

theorem single (a : Arc g) : Path g (endpoints g a).1 [a] (endpoints g a).2 :=
  .cons rfl (.nil _)

theorem Path.append (h : Path g u l v) (h' : Path g v m z) : Path g u (l++m) z := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem of_via {U : Arc g → Prop} (h : Via g U u v) : ∃ l, Path g u l v := by
  induction h with
  | refl => exact ⟨_,.nil _⟩
  | tail _ he ih =>
    obtain ⟨a,_,ha⟩ := he
    obtain ⟨l,hl⟩ := ih
    exact ⟨l++[a],hl.append (.cons ha (.nil _))⟩

theorem Path.split (h : Path g u l v) (ha : a ∈ l) :
    ∃ p q, l = p ++ a :: q ∧ Path g u p (endpoints g a).1 ∧ Path g (endpoints g a).2 q v := by
  induction h with
  | nil => simp at ha
  | cons he h ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ⟨[],_,rfl,by rw [he]; exact .nil _,by rw [he]; exact h⟩
    · obtain ⟨p,q,he',hp,hq⟩ := ih hm
      exact ⟨_::p,q,by rw [he']; rfl,.cons he hp,hq⟩

theorem list_sum_count {R : Type} [AddCommMonoid R] (l : List (Arc g)) (f : Arc g → R) :
    (l.map f).sum = ∑ a, l.count a • f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq,
      add_smul,Finset.sum_add_distrib,ite_smul,one_smul,zero_smul]
    simp [add_comm]

theorem count_sum (l : List (Arc g)) : ∑ a, l.count a = l.length := by
  simpa using (list_sum_count l (fun _ => (1:ℕ))).symm

def degree (g : TestGraph) (f : Arc g → ℕ) (t : Arc g → ℕ) (v : ℕ) :=
  ∑ a, if t a = v then f a else 0

def outgoing (g : TestGraph) (f : Arc g → ℕ) (v : ℕ) :=
  degree g f (fun a => (endpoints g a).1) v

def incoming (g : TestGraph) (f : Arc g → ℕ) (v : ℕ) :=
  degree g f (fun a => (endpoints g a).2) v

def used (l : List (Arc g)) (a : Arc g) := l.count a

theorem degree_cons (l : List (Arc g)) (a : Arc g) (t : Arc g → ℕ) (v : ℕ) :
    degree g (used (a::l)) t v = degree g (used l) t v + if t a = v then 1 else 0 := by
  simp only [degree,used,List.count_cons,beq_iff_eq]
  have h (i : Arc g) : (if t i = v then l.count i + (if a = i then 1 else 0) else 0) =
      (if t i = v then l.count i else 0) + if a = i then (if t i = v then 1 else 0) else 0 := by
    split <;> simp_all
  simp [h,Finset.sum_add_distrib]

theorem Path.diff (h : Path g u l v) (x : ℕ) :
    outgoing g (used l) x + (if v = x then 1 else 0) =
    incoming g (used l) x + (if u = x then 1 else 0) := by
  induction h with
  | nil => simp [outgoing,incoming,degree,used]
  | cons he h ih =>
    unfold outgoing incoming at *
    rw [degree_cons,degree_cons,he]
    dsimp only
    omega

theorem degree_mono {f k : Arc g → ℕ} (h : k ≤ f) (t : Arc g → ℕ) (v : ℕ) :
    degree g k t v ≤ degree g f t v :=
  Finset.sum_le_sum fun a _ => by split; exact h a; exact le_rfl

def MaximalPath (g : TestGraph) (f : Arc g → ℕ) (l : List (Arc g)) :=
  used l ≤ f ∧ ∀ u m v, Path g u m v → used m ≤ f → m.length ≤ l.length

variable {f : Arc g → ℕ}

theorem maximal_exists (g : TestGraph) (f : Arc g → ℕ) :
    ∃ u l v, Path g u l v ∧ MaximalPath g f l := by
  let P (n : ℕ) := ∃ u l v, Path g u l v ∧ used l ≤ f ∧ l.length = n
  let N := ∑ a, f a
  have h0 : P 0 := ⟨0,[],0,.nil _,fun _ => Nat.zero_le _,rfl⟩
  obtain ⟨u,l,v,h,hs,he⟩ := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨u,l,v,h,hs,fun x m y hm h' => ?_⟩
  rw [he]
  have hN : m.length ≤ N := by rw [← count_sum m]; exact Finset.sum_le_sum fun i _ => h' i
  exact Nat.le_findGreatest hN ⟨x,m,y,hm,h',rfl⟩

theorem MaximalPath.full (h : MaximalPath g f l) (hp : Path g u l v)
    {a : Arc g} (he : (endpoints g a).1 = v) : used l a = f a := by
  by_contra hne
  have hlt := (h.1 a).lt_of_ne hne
  have he' := single a
  rw [he] at he'
  have h' : used (l ++ [a]) ≤ f := by
    intro i
    by_cases hia : i = a
    · subst i
      simpa [used] using hlt
    simpa [used,hia,Ne.symm hia] using h.1 i
  have := h.2 _ _ _ (hp.append he') h'
  simp at this

def Balanced (g : TestGraph) (f : Arc g → ℕ) := ∀ v : Fin g.1,
  outgoing g f v.val = incoming g f v.val

theorem MaximalPath.closed {d : ℕ} (hg : TestOK d g) (hb : Balanced g f)
    (h : MaximalPath g f l) (hp : Path g u l v) : u = v := by
  by_contra hne
  have hv : v < g.1 := by
    clear h
    induction hp with
    | nil => exact (hne rfl).elim
    | @cons u w z a l he hp ih =>
      by_cases h : w = z
      · have hv := (arc_ok hg a).2.1
        rwa [he,h] at hv
      exact ih h
  have hfull : outgoing g (used l) v = outgoing g f v := by
    unfold outgoing degree
    apply Finset.sum_congr rfl
    intro a _
    split
    · next he => exact h.full hp he
    · rfl
  have hdiff := hp.diff v
  have hle : incoming g (used l) v ≤ incoming g f v := degree_mono h.1 _ _
  simp only [hne,ite_false,ite_true,hfull,hb ⟨v,hv⟩] at hdiff
  omega

theorem MaximalPath.rotate (h : MaximalPath g f l) (hp : Path g u l u)
    (ha : a ∈ l) : ∀ i, (endpoints g i).1 = (endpoints g a).2 → used l i = f i := by
  obtain ⟨p,q,rfl,hp',hq⟩ := hp.split ha
  have hr := hq.append (hp'.append (single a))
  have he : used (q ++ (p ++ [a])) = used (p ++ a::q) := by
    ext i
    simp [used,List.count_cons]
    omega
  have hl : (q ++ (p ++ [a])).length = (p ++ a::q).length := by simp; omega
  have hr' : MaximalPath g f (q ++ (p ++ [a])) :=
    ⟨he.symm ▸ h.1,fun x m y hm h' => (h.2 x m y hm h').trans_eq hl.symm⟩
  intro i hi
  rw [← he]
  exact hr'.full hr hi

theorem MaximalPath.saturates (h : MaximalPath g f l) (hp : Path g u l u)
    (ha : a ∈ l) {v : ℕ} (hr : Via g (fun b => 0 < f b) (endpoints g a).2 v) :
    ∀ i, (endpoints g i).1 = v → used l i = f i := by
  induction hr with
  | refl => exact h.rotate hp ha
  | tail _ he ih =>
    obtain ⟨b,hb,hb'⟩ := he
    have hm : b ∈ l := List.count_pos_iff.mp (show 0 < used l b by
      rw [ih b (by rw [hb'])]; exact hb)
    intro i hi
    exact h.rotate hp hm i (by rw [hb']; exact hi)

theorem euler {d : ℕ} (hg : TestOK d g) (hb : Balanced g f)
    (hs : supported g (fun a => 0 < f a)) :
    ∃ u v p l, u ∈ g.2.1 ∧ Path g u p v ∧ Path g v l v ∧ 0 < l.length ∧ used l = f := by
  obtain ⟨v,l,z,hp,h⟩ := maximal_exists g f
  obtain rfl := h.closed hg hb hp
  obtain ⟨⟨u,hu,c,hc,hr⟩,hs⟩ := hs
  have hc' : used [c] ≤ f := by
    intro i
    by_cases hi : i = c
    · subst i; simpa [used] using (show 1 ≤ f c from hc)
    simp [used,Ne.symm hi]
  have hl : 0 < l.length := h.2 _ _ _ (single c) hc'
  obtain ⟨a,ha,hav⟩ : ∃ a ∈ l, (endpoints g a).1 = v := by
    cases hp with
    | nil => simp at hl
    | @cons u v z a l he _ => exact ⟨a,by simp,by rw [he]⟩
  have hfa := lt_of_lt_of_le (List.count_pos_iff.mpr ha) (h.1 a)
  have hv := (hr.trans (via_arc (a := c) trivial)).trans
    (via_mono (fun _ _ => trivial) (hs c a hc hfa))
  rw [hav] at hv
  obtain ⟨p,hp'⟩ := of_via hv
  refine ⟨u,v,p,l,hu,hp',hp,hl,funext fun i => ?_⟩
  rcases Nat.eq_zero_or_pos (f i) with hz | hi
  · exact (h.1 i).antisymm (hz.symm ▸ Nat.zero_le _)
  exact h.saturates hp ha (hs _ _ hfa hi) i rfl

end Flow

end Attainable
end
