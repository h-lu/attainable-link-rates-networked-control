module

public import RateReview.Proofs.Merge.Pair

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g} {t k i j n m N : ℕ}
    {r r' : Inputs g (K g)}

variable {S A : Type} {E : Screen S} {D : Law S A E} {C : Clock}
    {F : Join g} {z : ℕ → Tick C A} {f : ℕ → A} {a : A} {x : Option A}
    {b : Bool} {l : Fin C.span}

variable {L : Load F C E A} {u : Moves g (Label g C A)}
  {y : Joint g (depth C) (Label g C A)} {q : Tick C A}


def Stop (C : Clock) (k i : ℕ) := k+i*C.span+(last C).val

def answers (F : Join g) (E : Screen S) (u : Moves g (Label g C A)) (k : ℕ)
    (b : Bool) (i : ℕ) :=
  unpack E fun j => received (F.port b) (u (k+i*C.span+(j.val+1)) F.sink)

def Covers (z : ℕ → Tick C A) (k t : ℕ) :=
  ∀ j, k ≤ j → j ≤ t → z j ≠ Tick.start

theorem across (hs : Series z k N f) (hi : i < N) : Covers z k (Stop C k i) := by
  intro t ht hu
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  have hn : n / C.span < N := by
    rw [Nat.div_lt_iff_lt_mul C.pos]
    have hh := Nat.mul_le_mul_right C.span hi
    rw [Nat.succ_mul] at hh
    unfold Stop at hu
    have := end_eq C
    omega
  have he := hs _ hn ⟨n%C.span,Nat.mod_lt _ C.pos⟩
  rw [Nat.mul_comm _ C.span,Nat.add_assoc] at he
  change z (k+(C.span*(n/C.span)+n%C.span)) = _ at he
  rw [Nat.div_add_mod] at he
  rw [he]; intro h; cases h

theorem offset_eq (L : Load F C E A) (h : i*C.span+m=n*C.span)
    (j : Index E) : k+i*C.span+(j.val+1)+offset C E m j = Stop C k n := by
  have hj := (L.phase j).isLt
  change j.val+1 < C.span at hj
  have := end_eq C
  unfold offset Stop
  omega

theorem offset_le (C : Clock) (j : Index E) (hm : m ≤ C.span) : offset C E m j ≤ depth C := by
  have := end_eq C
  unfold offset depth
  omega

variable [Fintype A]

theorem time (hs : Synced u z) (hh : Covers z k (Stop C k n))
    (h : i*C.span+m=n*C.span) (hm : m ≤ C.span) (j : Index E) (v) :
    saved (record L D r u (Stop C k n)) v (offset C E m j) =
      some (u (k+i*C.span+(j.val+1)) v,r (k+i*C.span+(j.val+1)) v none) := by
  have he := offset_eq (k := k) L h j
  rw [← he]
  apply saved_eq _ (fun _ => rfl) rfl (offset_le _ _ hm)
  intro t ht ht'
  exact decide_eq_false (show (u t v).z ≠ Tick.start by rw [hs]; exact hh _ (by omega) (by omega))

theorem view_at (hs : Synced u z) (hh : Covers z k (Stop C k n))
    (h : i*C.span+m=n*C.span) (hm : m ≤ C.span) (b) :
    cell F E (record L D r u (Stop C k n)) b m = answers F E u k b i := by
  unfold cell answers
  apply congrArg (unpack E)
  funext j
  rw [time hs hh h hm]
  rfl

theorem old_at (hs : Synced u z) (hh : Covers z k (Stop C k n)) (f : ℕ → A) :
    (Branch.launch f n).map (fun c => (c,cell F E (record L D r u (Stop C k n)) false C.span)) =
      old f (answers F E u k false) n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [view_at hs hh (Nat.succ_mul n C.span).symm le_rfl]
    rfl

theorem rule_iff (hv : Frame.Valid z) (he : Echo L r u z) (hp : Step F u z)
    (hh : Synced u z) (hs : Series z k N f) (hi : i < N)
    (hc : Clean (record L D r u (Stop C k i))) :
    Test F D (record L D r u (Stop C k i)) ↔
      Rule D (f i) (old f (answers F E u k false) i)
        (compareAt (queries F r C k false) (queries F r C k true) (i+1))
        (answers F E u k false i) (answers F E u k true i).here := by
  have ht : tag F (record L D r u (Stop C k i)) =
      .row (last C) (f i) (Branch.launch f i) := (hh _ _).trans (hs i hi).final
  have hq : ((record L D r u (Stop C k i)) F.sink).1.pair = _ :=
    compares hv he hp hs hi
  have ha := across hs hi
  rw [Test,ht,← old_at (r := r) (L := L) (D := D) hh ha f,← hq,
    ← view_at (L := L) (D := D) (r := r) hh ha (Nat.add_zero (i*C.span)) (Nat.zero_le _) false,
    ← view_at (L := L) (D := D) (r := r) hh ha (Nat.add_zero (i*C.span)) (Nat.zero_le _) true]
  refine ⟨fun h => h _ _ _ rfl (end_eq _) hc,?_⟩
  rintro h _ _ _ he' _ _
  cases he'
  exact h

end Merge

end Attainable
end
