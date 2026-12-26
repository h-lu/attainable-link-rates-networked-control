module

public import RateReview.Proofs.Speed.History

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

open Turing TM2


def bits (v : List Bool) := v.map some ++ [none]
def rational (s : Bool) (a b : List Bool) := some s :: (bits a ++ bits b)

theorem split_bits {a b : List Bool} {l r : List Letter}
    (h : bits a ++ l = bits b ++ r) : a = b ∧ l = r := by
  induction a generalizing b with
  | nil => cases b <;> simp [bits] at h ⊢; exact h
  | cons x a ih =>
    cases b with
    | nil => simp [bits] at h
    | cons y b =>
      obtain ⟨he,h'⟩ := List.cons.inj h
      obtain rfl := Option.some.inj he
      obtain ⟨rfl,rfl⟩ := ih h'
      exact ⟨rfl,rfl⟩

theorem split_rational {s t a b c d} (h : rational s a b = rational t c d) :
    a = c ∧ b = d := by
  obtain ⟨ha,hb⟩ := split_bits (List.cons.inj h).2
  exact ⟨ha,(split_bits (l := []) (r := []) (by simpa using hb)).1⟩

namespace Device
variable (D : Device)

def History (l : List Letter) (x : D.Frame) : Prop :=
  match x.p with
  | .measure => x.main = D.insert (List.replicate x.a none) ∧ x.tape = [] ∧ x.temp = D.blank
  | .prepare => x.main = D.insert (x.tape ++ List.replicate x.a none) ∧ x.temp = D.blank
  | .drive p => D.At (l++List.replicate x.a none) p x.main
  | .bottom => D.Below l x.a x.main ∧ ∃ v, x.tape = bits v ∧ x.b = v.length+1
  | .top => ∃ m u v, D.Below l m x.main ∧ x.tape = bits u ++ bits v ∧
      x.a = m+u.length ∧ x.b = v.length+1
  | .tally => ∃ m s u v, D.Below l m x.main ∧ x.tape = rational s u v ∧
      u ≠ [] ∧ x.a = m+u.length ∧ v.length < x.b

theorem first_history (l) (n) : D.History l (D.initial n) := by
  simp [History,initial,insert,Function.update_eq_self]; rfl

theorem keep {l : List Letter} {x} (h : D.History l x) (hn : x.n = D.code l)
    (a) (ha : D.allow a x) : D.History l (D.tick a x) := by
  unfold History at *
  cases a <;> simp only [allow] at ha <;> simp only [tick]
  case start =>
    have he := D.decode (ha.2.trans hn)
    rw [ha.1] at h
    exact ⟨0,_,D.run_zero _,rfl,by rw [D.first_stk,h.1,he]⟩
  case apply w =>
    rw [ha.1] at h
    exact D.progress h rfl ha.2
  all_goals simp only [ha] at h ⊢
  · exact ⟨by rw [h.1,D.extend_input,List.replicate_succ],h.2⟩
  · exact ⟨by rw [h.2.1,List.nil_append,h.1],h.2.2⟩
  · exact ⟨by rw [h.1,D.extend_input,List.cons_append],h.2⟩
  · exact h
  · exact ⟨h,[],rfl,rfl⟩
  · obtain ⟨hh,v,hv,hb⟩ := h
    rename_i b
    exact ⟨hh,b::v,by rw [hv]; rfl,by rw [hb]; rfl⟩
  · obtain ⟨hh,v,hv,hb⟩ := h
    exact ⟨_,[],v,hh,by rw [hv]; rfl,rfl,hb⟩
  · obtain ⟨m,u,v,hh,hv,h₁,h₂⟩ := h
    rename_i b
    exact ⟨m,b::u,v,hh,by rw [hv]; rfl,by rw [h₁]; rfl,h₂⟩
  · obtain ⟨m,u,v,hh,hv,h₁,h₂⟩ := h
    rename_i b s
    exact ⟨m,s,b::u,v,hh,by rw [hv]; rfl,by simp,by rw [h₁]; rfl,by
      simp only [h₂]; omega⟩
  obtain ⟨m,s,u,v,hh,hv,he,h₁,h₂⟩ := h
  exact ⟨m,s,u,v,hh,hv,he,h₁,Nat.lt_succ_of_lt h₂⟩

theorem extract {l : List Letter} {t} (h : D.reader.Solves (D.code l) t) :
    ∃ m s u v, u ≠ [] ∧ v.length < m+u.length ∧
      ∃ w, D.Below l m w ∧ w D.T.k₁ = (rational s u v).map D.output.symm := by
  obtain ⟨y,hw,hd⟩ := h
  have hy : D.History l y ∧ y.n = D.code l := by
    clear hd
    induction hw with
    | refl => exact ⟨D.first_history ..,rfl⟩
    | add a _ ha ih =>
      exact ⟨D.keep ih.1 ih.2 a ha,by cases a <;> exact ih.2⟩
  change D.done y at hd
  have hh := hy.1
  rw [History,hd.1] at hh
  obtain ⟨m,s,u,v,hv,he,h₀,h₁,h₂⟩ := hh
  exact ⟨m,s,u,v,h₀,h₁ ▸ hd.2.1.symm ▸ h₂,_,hv,he ▸ hd.2.2⟩
end Device

end Speed

end Attainable
end
