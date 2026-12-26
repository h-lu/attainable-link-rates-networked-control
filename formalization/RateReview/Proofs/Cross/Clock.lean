module

public import RateReview.Proofs.Cross.Pair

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

def clk : Frame.Clock := ⟨2,2,64,by decide,by decide⟩
abbrev Pulse := Frame.Tick clk Token.Symbol
abbrev Time := ℕ → Pulse
abbrev Bill := Option Token.Symbol
abbrev Slot := Fin clk.span

def space : Frame.Space clk (3/4) where
  half := le_rfl
  k := 3
  small := by norm_num [tolerance]
  prepaid := by norm_num [Frame.Funded,Frame.paid,clk,Frame.Clock.span,tolerance]

def raw (F : Pair g) (r : Inputs g Bool) (t : ℕ) (b : Bool) := r t (F.tail b) b
def color (q : Pulse) := q.bill.bind Token.showAt
def due (q : Pulse) (b : Bool) := Realize.alphabet (Duo.ix b) (color q)
def size (F : Pair g) (q : Pulse) := Duo.ask F.port (color q)
def row : Pulse → Prop
  | .wait _ => False
  | .row .. => True

theorem price (F : Pair g) (q b) : size F q (F.port b) = due q b :=
  Duo.at_port F.diff _ _

theorem full {x : Token.Symbol} {y : Bill} {i : Slot} (h : i.val < 2) (b) :
    due (.row i x y) b = 2 := by
  simp only [due,color,Frame.Tick.bill,ite_eq_left (show i.val < clk.extra from h)]
  rfl

theorem debt (q q' q'' : Pulse) (hr : row q') (hf : Frame.Follows q q')
    (hg : Frame.Follows q q'') (b) (hd : due q' b = 2) : due q'' b = 2 := by
  cases q' with
  | wait => cases hr
  | row i x y =>
    cases q'' with
    | wait => rfl
    | row j u v =>
      cases q with
      | wait => exact full (by rw [show j.val = 0 from hg.2.1]; decide) _
      | row k w z =>
        simp only [Frame.Follows] at hf hg
        rcases hg with hg|⟨h₁,rfl,rfl⟩
        · exact full (by omega) _
        rcases hf with hf|⟨h₂,rfl,rfl⟩
        · have := j.isLt; omega
        rwa [show j=i from Fin.ext (by omega)]

theorem credit_sum (q : Pulse) :
    1 ≤ Rhythm.cost 0 (color q) + Rhythm.cost 1 (color q) := by
  unfold color
  rcases he : q.bill with _|(_|⟨(_|_),x⟩) <;>
    norm_num [Token.showAt,Rhythm.cost,Token.flag,Dial.bit]

end Cross

end Attainable
end
