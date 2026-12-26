module

public import RateReview.Proofs.Cross.Demand

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

variable {d h : ℕ} {u : ℕ → Bill}

variable [Nonempty U] {W : Channel g Bool U 2 p}
    {tag : U → Pulse} {read : U → Bool}

def Before (d : ℕ) (r : Inputs g Bool) := ∀ i < d, r i = blank g i

def Agree (F : Pair g) (b : Bool) (r r' : Inputs g Bool) (t : ℕ) :=
  ∀ i ≤ t, raw F r i b = raw F r' i b

def Private (F : Pair g) (W : Channel g Bool U 2 p) (s : Protocol p) (d t : ℕ) :=
  ∀ r r', Before d r → Before d r' → ∀ b, Agree F b r r' t →
    W.packet s r t (F.port b) = W.packet s r' t (F.port b)

def Quiet (F : Pair g) (W : Channel g Bool U 2 p) (s : Protocol p) (tag : U → Pulse)
    (d t : ℕ) := ∀ i, d ≤ i → i ≤ t → Cheap F W s (base F W s tag) i

omit [Nonempty U] in
theorem secondary (hl : Legal p s) (hc : Exact F W s t q)
    (he : dst F.hg e = F.head b) (hn : e ≠ F.port b) :
    W.packet s r t e = W.packet s r' t e := by
  have hx (a) : e ≠ F.port a := by
    rintro rfl
    exact hn (congrArg F.port (F.inject he))
  exact single hl (by rw [hc,size,Duo.ask,ite_eq_right (hx _),ite_eq_right (hx _)]) _ _

omit [Nonempty U] in
theorem before_packet (h : Before d r) (h' : Before d r') (hi : i < d) :
    W.packet s r i e = W.packet s r' i e :=
  W.packet_congr _ fun j hj => by rw [h j (hj.trans_lt hi),h' j (hj.trans_lt hi)]

theorem matching (hl : Legal p s) (hq : Quiet F W s tag d t)
    (hp : ∀ i < t, Private F W s d i)
    (h : Before d r) (h' : Before d r') (hh : ∀ i < t, raw F r i b = raw F r' i b)
    (he : W.packet s r t (F.port b) = W.packet s r' t (F.port b)) :
    act F W s r t b = act F W s r' t b := by
  apply W.moves_congr
  intro i hi e hd
  rcases lt_or_ge i d with hi'|hi'
  · exact before_packet h h' hi'
  by_cases hen : e = F.port b
  · subst e
    rcases hi.eq_or_lt with rfl|hi
    · exact he
    exact hp _ hi _ _ h h' b fun j hj => hh _ (hj.trans_lt hi)
  exact secondary hl (hq _ hi' hi).2 hd hen

theorem private_action (hl : Legal p s) (hq : Quiet F W s tag d t)
    (hp : ∀ i ≤ t, Private F W s d i) (h : Before d r) (h' : Before d r')
    (hh : Agree F b r r' t) : act F W s r t b = act F W s r' t b :=
  matching hl hq (fun i hi => hp i hi.le) h h' (fun i hi => hh i hi.le)
    (hp _ le_rfl _ _ h h' _ hh)

def Trial := Bool → Bits

def vary (d : ℕ) (x : Trial) (g : Net) : Inputs g Bool :=
  fun t _ b => if t < d then false else x b (t-d)

theorem varied (d x g) : Before d (vary d x g) :=
  fun _ hi => by funext; simp [vary,blank,hi]

def join (r r' : Inputs g Bool) : Inputs g Bool := fun t v b => if b then r' t v b else r t v b

theorem joined (h : Before d r) (h' : Before d r') : Before d (join r r') :=
  fun i hi => by funext; simp [join,h i hi,h' i hi,blank]

theorem mixed {V : Type} {f : Bool → Inputs g Bool → V}
    (hg : ∀ r, Before d r → f false r = f true r)
    (hp : ∀ b r r', Before d r → Before d r' → Agree F b r r' t → f b r = f b r')
    (h : Before d r) (h' : Before d r') :
    f false r = f false r' := by
  have hj := joined h h'
  exact (hp false r _ h hj (fun _ _ => rfl)).trans ((hg _ hj).trans
    ((hp true _ r' hj h' (fun _ _ => rfl)).trans (hg _ h').symm))

end Cross

end Attainable
end
