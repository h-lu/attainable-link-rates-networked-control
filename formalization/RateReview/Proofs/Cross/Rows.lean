module

public import RateReview.Proofs.Cross.Cheap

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

scoped instance : NeZero clk.span := ⟨clk.pos.ne'⟩

theorem span : clk.span = 4 := rfl

def atRow (d i : ℕ) := d+i*4

theorem row_next (d i) : atRow d (i+1) = atRow d i+4 := by unfold atRow; omega

def now : Pulse → Token.Symbol
  | .wait _ => none
  | .row _ x _ => x

def word (z : Time) (d : ℕ) : Token.Trace := fun i => now (z (atRow d i))

def Rows (z : Time) (d N : ℕ) := ∀ i < N, ∃ y, Frame.Block z (atRow d i) (word z d i) y

theorem aligned (hv : Frame.Valid z) (hr : ∀ j < 4*N, row (z (d+j)))
    (hs : z d = .row 0 x y) : Rows z d N := by
  have first (i) (hi : i < N) (x y) (he : z (atRow d i) = .row 0 x y) :
      Frame.Block z (atRow d i) x y := by
    suffices hh : ∀ a : ℕ, ∀ ha : a < clk.span, z (atRow d i+a) = .row ⟨a,ha⟩ x y from
      fun l => hh l l.isLt
    intro a ha
    induction a with
    | zero =>
      rw [Nat.add_zero,he]; rfl
    | succ a ih =>
      have hf := hv.step (atRow d i+a)
      rw [ih (by omega)] at hf
      have hh : row (z (atRow d i+a+1)) := by
        rw [atRow,Nat.add_assoc,Nat.add_assoc]
        exact hr _ (by have := span; omega)
      cases ht : z (atRow d i+a+1) with
      | wait => rw [ht] at hh; cases hh
      | row l b v =>
        rw [ht,Frame.Follows] at hf
        obtain ⟨hl,rfl,rfl⟩ := hf.resolve_left (by simp [ha.ne])
        rw [show l = ⟨_,ha⟩ from Fin.ext hl]
  intro i hi
  induction i with
  | zero =>
    have hz : z (atRow d 0) = .row 0 x y := hs
    rw [word,hz,now]; exact ⟨y,first _ hi _ _ hz⟩
  | succ i ih =>
    obtain ⟨v,hv'⟩ := ih (by omega)
    have hf := hv.step (atRow d i+3)
    rw [show z (atRow d i+3) = .row 3 (word z d i) v from hv' 3,
      show atRow d i+3+1 = atRow d (i+1) from (row_next d i).symm] at hf
    have hh : row (z (atRow d (i+1))) := hr _ (by omega)
    cases ht : z (atRow d (i+1)) with
    | wait => rw [ht] at hh; cases hh
    | row l b w =>
      rw [ht,Frame.Follows] at hf
      have hl : l.val < 4 := l.isLt
      have hu : l = 0 := Fin.ext (by
        rcases hf with hf|hf
        · exact hf.2.1
        have hh : l.val = 4 := hf.1
        omega)
      subst l
      rw [word,ht,now]; exact ⟨_,first _ hi _ _ ht⟩

theorem stretch (hv : Frame.Valid z) (ha : Attains p .reserve X s (Duo.budget F.port p))
    (h : Covers F w s z) (N : ℕ) :
    ∃ d, Rows z d N ∧ ∀ t, d ≤ t → t < d+4*N → Cheap F w s z t := by
  obtain ⟨k,hk⟩ := interval hv ha h (4*N+5)
  have hr := (hk 4 (by omega)).1
  cases he : z (k+4) with
  | wait => rw [he] at hr; cases hr
  | row i x y =>
    obtain ⟨d,hd,hz⟩ := Frame.row_prefix hv he
    have hu : i.val < 4 := i.isLt
    have hh (t) (hl : d ≤ t) (ht : t < d+4*N) : Cheap F w s z t := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ t by omega)
      exact hk _ (by omega)
    exact ⟨d,aligned hv (fun j hj => (hh (d+j) (by omega) (by omega)).1)
      (x := x) (y := y) (hz 0 (Nat.zero_le _)),hh⟩
theorem Rows.logical (hr : Rows z d (N+1)) (hv : Frame.Valid z) (he : Frame.Emits z u) :
    ∀ i < N, Token.marks id u (Frame.count z d+1+i) = word z d i := by
  have hc (i) (hi : i ≤ N) : Frame.count z (atRow d i) = Frame.count z d+i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨v,hv'⟩ := hr i (by omega)
      rw [row_next,← span,hv'.next_count,ih (by omega),Nat.add_assoc]
  intro i hi
  obtain ⟨x,hx⟩ := hr i (by omega)
  obtain ⟨y,hy⟩ := hr (i+1) (by omega)
  have hf := hv.step (atRow d i+3)
  have hz : z (atRow d (i+1)) = .row 0 (word z d (i+1)) y := hy 0
  rw [show z (atRow d i+3) = .row 3 (word z d i) x from hx 3,
    show atRow d i+3+1 = atRow d (i+1) from (row_next d i).symm,hz,Frame.Follows] at hf
  have h' := he _ hy.close
  rw [hy.count_eq (Frame.last clk).isLt,hc _ hi,hy.final,Frame.Tick.prev,
    (hf.resolve_right (by rintro ⟨hh,_⟩; exact Nat.zero_ne_add_one _ hh)).2.2] at h'
  rw [Token.marks,show Frame.count z d+1+i = Frame.count z d+(i+1) by omega,h']
  rfl

theorem Rows.frame (hr : Rows z d N) (hi : i < N) (b : Slot) :
    ∃ y, z (atRow d i+b.val) = .row b (word z d i) y := by
  obtain ⟨y,hy⟩ := hr i hi
  exact ⟨y,hy b⟩

end Cross

end Attainable
end
