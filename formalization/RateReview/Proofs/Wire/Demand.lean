module

public import RateReview.Proofs.Wire.Ports

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Wire
open Design Effective Signal Storage

variable {g : Net} {K U : Type} [Fintype K] [Fintype U] [Nonempty U]
  {P : ℕ} {p : Plant}

namespace Channel
variable (w : Channel g K U P p)


variable {s : Protocol p} {e : Link g} {t : ℕ} {r r' : Inputs g K}

theorem unique_input (he : Unique g e)
    (hp : ∀ i < t, r i = r' i)
    (hr : ∀ v, v ≠ src w.graphOK e → r t v = r' t v)
    (hm : w.packet s r t e = w.packet s r' t e) :
    w.moves s r t (dst w.graphOK e) = w.moves s r' t (dst w.graphOK e) := by
  apply w.moves_congr
  intro i hi f hf
  by_cases h : f = e ∧ i = t
  · exact h.1.symm ▸ h.2.symm ▸ hm
  apply w.packet_congr
  intro k hk
  rcases (hk.trans hi).eq_or_lt with h'|h'
  · subst k
    apply hr
    intro hh
    exact h ⟨he _ (Prod.ext (congrArg Fin.val hh) (congrArg Fin.val hf)),by omega⟩
  · rw [hp _ h']

theorem quota (hl : Legal p s) (he : Unique g e) {m : ℕ}
    (enc : Fin m → Letter K) (read : U → Fin m)
    (hd : ∀ r : Inputs g K, ∀ a, r t (src w.graphOK e) = enc a →
      read (w.moves s r t (dst w.graphOK e)) = a) :
    m ≤ s.clock (w.link.symm e) t := by
  let F (a : Fin m) : Inputs g K :=
    fun i v => if i = t ∧ v = src w.graphOK e then enc a else fun _ => false
  let sends (a : Fin m) : Fin (s.clock (w.link.symm e) t) :=
    ⟨w.packet s (F a) t e - 1,by have := w.packet_ok hl (F a) t e; omega⟩
  suffices Function.Injective sends by simpa using Fintype.card_le_of_injective sends this
  intro a b h
  have hx : w.packet s (F a) t e = w.packet s (F b) t e := by
    have hh := congrArg Fin.val h
    simp only [sends] at hh
    have := (w.packet_ok hl (F a) t e).1
    have := (w.packet_ok hl (F b) t e).1
    omega
  have hw := w.unique_input he (fun i hi => by simp [F,hi.ne])
    (fun v hv => by simp [F,hv]) hx
  exact (hd (F a) a (by simp [F])).symm.trans
    ((congrArg read hw).trans (hd (F b) b (by simp [F])))

theorem binary (hl : Legal p s) (he : Unique g e) (k : K) (read : U → Bool)
    (hd : ∀ r, read (w.moves s r t (dst w.graphOK e)) = r t (src w.graphOK e) k) :
    2 ≤ s.clock (w.link.symm e) t := by
  apply w.quota hl he (fun a _ => decide (a=1)) (fun u => if read u then 1 else 0)
  intro r a ha
  rw [hd,ha]
  fin_cases a <;> rfl

end Channel

end Wire

end Attainable
end
