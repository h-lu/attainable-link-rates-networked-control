module

public import RateReview.Proofs.Cross.Replies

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

variable {d : ℕ} {u : ℕ → Bill}

variable [Nonempty U] {W : Channel g Bool U 2 p}
    {tag : U → Pulse} {read : U → Bool}

variable {V : Type}

variable [Fintype A] {L : MovesAt g E A}

variable {v : Token.Trace}

variable [Nonempty A] {ch : Channel g Bool (Label E A) 2 p}

variable {V₀ : ℕ → ℕ → A} {c : Bits}

theorem boot (F : Pair g) (v r) : status F (Frame.stream clk v) r clk.boot = none := by
  change status _ _ _ (63+1) = none
  rw [status,Frame.early v (by decide : 63 < clk.boot)]
  rfl

theorem point_of (ht : Frame.stream clk v t = .row 1 x y) :
    ∃ i, t = point clk.boot i ∧ x=v i := by
  unfold Frame.stream at ht
  split at ht
  · contradiction
  next h =>
    obtain ⟨hl,hx,_⟩ := Frame.Tick.row.inj ht
    refine ⟨Frame.rank clk t,?_,hx.symm⟩
    have he := Frame.split (not_lt.mp h)
    rw [hl] at he
    exact he

theorem sequence (v : Token.Trace) (N) : Sequence (Frame.stream clk v) clk.boot N v :=
  fun i _ => ⟨_,Frame.block clk v i⟩

theorem prior (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E) (V v)
    (ha : Active F r clk.boot k l) :
    (if decide (l=0) then none else
      past F (Frame.stream clk v) (execution F ch D V v r) (point clk.boot (k+l))) =
        old (V k) (Probe.answer D (V k) (query F r clk.boot k false)) l := by
  cases l with
  | zero => rfl
  | succ l =>
    rw [← Nat.add_assoc,(sequence v (k+l+2)).after_mark (by omega),old]
    exact congrArg some (reply ch D V v (ha.before false))

theorem trust (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (r)
    (hp : ∀ k, D.Plays (V₀ k)) (ho : ∀ k i, out (V₀ k i) = v (k+i)) :
    Tests F D out r (execution F ch D V₀ v r) (Frame.stream clk v) := by
  intro t x y ht fresh q hg
  obtain ⟨i,rfl,rfl⟩ := point_of ht
  have hs := sequence v (i+1)
  change afterStart F (Frame.stream clk v) r clk.boot i = _ at hg
  obtain ⟨k,l,rfl,ha⟩ := hs.chosen (boot F v r) (le_refl (i+1)) (by rw [hg]; simp)
  rw [hs.active (by omega) ha] at hg
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hg)
  obtain ⟨hl,hl'⟩ := Prod.mk.inj (reply ch D V₀ v (ha false))
  obtain ⟨hr,hr'⟩ := Prod.mk.inj (reply ch D V₀ v (ha true))
  refine ⟨hl.trans hr.symm,hl ▸ ?_,?_⟩
  · exact ho k l
  unfold report at hl hl' hr'
  rw [prior ch D V₀ v ha,hl,hl',hr']
  have hh := Probe.honest (hp k) l (query F r clk.boot k false) (query F r clk.boot k true)
  rw [compare_succ] at hh
  exact hh

end Cross

end Attainable
end
