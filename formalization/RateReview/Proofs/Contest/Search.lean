module

public import RateReview.Proofs.Contest.Diagonal

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Contest
open Effective Grid Relay Reel Script Nat.Partrec

variable {n m k t : ℕ} {u : ℕ → Move}

theorem strategy {X : Type} [Primcodable X] (G : Game Move X) (f : X → Move)
    (hc : Computable f) (I : X → Prop) (R : Move → Prop)
    (hi : I (G.start n)) (h : ∀ x, I x → G.allow (f x) x ∧ I (G.act (f x) x) ∧ R (f x)) :
    ∃ u, G.Path n u ∧ Regular u ∧ ∀ i, R (u i) := by
  let g (x : X) := G.act (f x) x
  have hg : Computable g := c_cases (regular hc) G.step
  let s (i : ℕ) := g^[i] (G.start n)
  have hs : Computable s := c_rec (step := fun z => g z.2) (hg.comp .snd)
    (fun _ => Function.iterate_succ_apply' ..)
  have hI (i) : I (s i) := by
    induction i with
    | zero => exact hi
    | succ i ih =>
      unfold s
      rw [Function.iterate_succ_apply']
      exact (h _ ih).2.1
  have he (i) : G.state n (f ∘ s) i = s i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Game.state,ih]
      exact (Function.iterate_succ_apply' g i (G.start n)).symm
  exact ⟨f ∘ s,fun i => by rw [he]; exact (h _ (hI i)).1,regular (hc.comp hs),fun i =>
    (h _ (hI i)).2.2⟩

def basic (a : Move) := a = .work ∨ a = .commit ∨ (∃ b, a = .bit b) ∨ a = .finish

theorem solves (h : Third n) :
    ∃ u, (test .algo).Path n u ∧ Regular u ∧ ∀ i, basic (u i) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨v,hv,hv'⟩ := c_search (P := fun k i => done (slice n (Nat.pair m k)) i)
    (by fun_prop) (fun k => (halts_iff _).mp (hm k))
  let limit (k : ℕ) := if k = 0 then m else v (k-1)
  have hl : Computable limit :=
    c_ite (by fun_prop) (.const _) (hv.comp (by fun_prop))
  let pick (z : ℕ × ℕ) : Move := if z.2 < z.1 then .bit (key z.1 z.2) else .commit
  have hp : Primrec pick := by
    have hb : Primrec Move.bit := Primrec.dom_finite _
    unfold pick; fun_prop
  let f (x : Store) := pick (limit x.2.2.1,x.2.2.2.length)
  have hf : Computable f := hp.to_comp.comp
    ((hl.comp (by fun_prop)).pair (by fun_prop))
  let I (x : Store) := x.1 = n ∧ (x.2.2.1 ≠ 0 → x.2.1 = m) ∧
    x.2.2.2.length ≤ limit x.2.2.1 ∧ x.2.2.2 = initial (key (limit x.2.2.1)) x.2.2.2.length
  apply strategy _ f hf I
  · exact ⟨rfl,fun hh => False.elim (hh rfl),Nat.zero_le _,rfl⟩
  rintro ⟨n',w,k,l⟩ ⟨hn,hw,hle,he⟩
  change n' = n at hn
  subst n'
  change l = initial (key (limit k)) l.length at he
  change l.length ≤ limit k at hle
  change (k ≠ 0 → w = m) at hw
  change valid .algo (pick (limit k,l.length)) _ ∧ I (next .algo (pick (limit k,l.length)) _) ∧
    basic (pick (limit k,l.length))
  simp only [pick]
  split
  · next hi =>
    have hx : l ++ [key (limit k) l.length] = initial (key (limit k)) (l.length+1) :=
      by rw [initial_succ]; exact congrArg (· ++ [_]) he
    exact ⟨show Tree _ by rw [hx]; exact key_works hi,
      ⟨rfl,hw,by simpa [next,update],by simpa [next,update]⟩,Or.inr (.inr (.inl ⟨_,rfl⟩))⟩
  · next hi =>
    have ht : l.length = limit k := le_antisymm hle (not_lt.mp hi)
    refine ⟨?_,⟨rfl,?_,Nat.zero_le _,rfl⟩,Or.inr (.inl rfl)⟩
    · change k = 0 ∨ done (slice n (Nat.pair w (k-1))) l.length
      by_cases h : k = 0
      · exact .inl h
      simp only [ht,hw h,limit,ite_eq_right h]
      exact .inr (hv' _)
    · intro _
      change (if k=0 then l.length else w) = m
      split <;> simp_all [limit]

end Contest

end Attainable
end
