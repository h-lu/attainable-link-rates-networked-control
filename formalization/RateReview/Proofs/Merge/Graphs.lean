module

public import RateReview.Proofs.Merge.Prices

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame

open Offer Offerings Ledger Rhythm

variable {d : ℕ} {h β : ℚ} {x : Vec d} {p : Plant} {j : Pricing d} {s : Protocol p}
    {i : Fin d} {k n a t : ℕ} {w : Bool} {D : RangeData d} {q : Request d}
    {τ : Attainable.Row} {X : Kind} {g : Net} {F : Join g} {C : Clock}
    {I J A B : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J B}
    {R : Menu d} {T : R.Solver} {u : ℕ → Option (Scroll.Plan.Cmd T)}


theorem source (hg : Bipartite g) (a : Link g) : Source g (src hg.1 a) := by
  obtain ⟨ho,_,s,hs⟩ := hg
  intro e he
  apply (hs _ (List.get_mem _ e)).2
  rw [he]
  exact (hs _ (List.get_mem _ a)).1

theorem fst_ne {a b : Link g} (hg : GraphOK g) (hn : g.links.Nodup)
    (h : a ≠ b) (hh : dst hg a = dst hg b) : src hg a ≠ src hg b :=
  fun he => h (hn.get_inj_iff.mp (Prod.ext (congrArg Fin.val he) (congrArg Fin.val hh)))

def joined {a b : Link g} (hg : GraphOK g) (hn : g.links.Nodup)
    (h : a ≠ b) (hh : dst hg a = dst hg b) (hs : Source g (src hg a)) : Join g where
  hg := hg
  unique _ _ he := hn.get_inj_iff.mp he
  port i := if i then b else a
  common := by rintro (_|_); rfl; exact hh.symm
  diff := fst_ne hg hn h hh
  priv := hs

theorem ends_get (a : Link g) : ends g a.val = g.links.get a := getD_fin ..

theorem of_receiver (hg : Bipartite g) {a b : ℕ} (hi : PairIn g a b)
    (hh : (ends g a).2 = (ends g b).2) :
    ∃ F : Join g, (F.port false).val=a ∧ (F.port true).val=b := by
  let x : Link g := ⟨a,hi.1⟩
  let y : Link g := ⟨b,hi.2.1⟩
  change (ends g x.val).2 = (ends g y.val).2 at hh
  rw [ends_get,ends_get] at hh
  have hn : x ≠ y := fun he => hi.2.2 (congrArg Fin.val he)
  exact ⟨joined hg.1 hg.2.1 hn (Fin.ext hh) (source hg x),rfl,rfl⟩

theorem split_graph (hg : Bipartite g) {a b : ℕ} (hi : Incident g a b) :
    (∃ F : Fan.Fork g, F.a.val=a ∧ F.b.val=b) ∨
      (∃ F : Join g, (F.port false).val=a ∧ (F.port true).val=b) := by
  by_cases hh : (ends g a).2 = (ends g b).2
  · exact .inr (of_receiver hg hi.1 hh)
  let x : Link g := ⟨a,hi.1.1⟩
  let y : Link g := ⟨b,hi.1.2.1⟩
  have hd : dst hg.1 y ≠ dst hg.1 x := by
    intro he
    apply hh
    change (ends g x.val).2 = (ends g y.val).2
    rw [ends_get,ends_get]
    exact congrArg Fin.val he.symm
  have hs : (ends g a).1 = (ends g b).1 := by
    have ha : (ends g b).2 ≠ (ends g a).1 := by
      change (ends g y.val).2 ≠ (ends g x.val).1
      rw [ends_get,ends_get]; exact source hg x y
    have hb : (ends g a).2 ≠ (ends g b).1 := by
      change (ends g x.val).2 ≠ (ends g y.val).1
      rw [ends_get,ends_get]; exact source hg y x
    exact hi.2.resolve_right (not_or.mpr ⟨ha.symm,not_or.mpr ⟨hb,hh⟩⟩)
  change (ends g x.val).1 = (ends g y.val).1 at hs
  rw [ends_get,ends_get] at hs
  exact .inl ⟨⟨hg.1,fun _ _ h => hg.2.1.get_inj_iff.mp h,x,y,Fin.ext hs.symm,
    hd,source hg x⟩,rfl,rfl⟩

end Merge

end Attainable
end
