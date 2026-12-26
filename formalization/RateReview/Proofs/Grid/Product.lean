module

public import RateReview.Proofs.Grid.Local

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Grid
open Effective Score


namespace Screen
variable {S T X Y A : Type} {E : Screen S} {D : Screen T} {P : S → Prop} {Q : T → Prop}

def prod (E : Screen S) (D : Screen T) : Screen (S × T) where
  X := E.X × D.X
  blank := (E.blank,D.blank)
  init := (E.init,D.init)
  render p i := (E.render p.1 i,D.render p.2 i)
  start i hi := Prod.ext (E.start i hi) (D.start i hi)

theorem view_fst (s : S × T) (i) :
    View.map Prod.fst ((E.prod D).view s i) = E.view s.1 i :=
  view_map Prod.fst (E.blank,D.blank) (fun i => (E.render s.1 i,D.render s.2 i)) i

theorem view_snd (s : S × T) (i) :
    View.map Prod.snd ((E.prod D).view s i) = D.view s.2 i :=
  view_map Prod.snd (E.blank,D.blank) (fun i => (E.render s.1 i,D.render s.2 i)) i

theorem Tests.fst (h : E.Tests P) (D : Screen T) :
    (E.prod D).Tests (fun s => P s.1) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨fun x => f (x.map Prod.fst),hf,fun s => by simp only [view_fst,he]⟩

theorem Tests.snd (h : D.Tests Q) (E : Screen S) :
    (E.prod D).Tests (fun s => Q s.2) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨fun x => f (x.map Prod.snd),hf,fun s => by simp only [view_snd,he]⟩

theorem Writes.prod {f : S → S} {g : T → T} (h : E.Writes P f) (h' : D.Writes Q g) :
    (E.prod D).Writes (fun s => P s.1 ∧ Q s.2) (fun s => (f s.1,g s.2)) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := h'
  refine ⟨fun x => (a (x.map Prod.fst),b (x.map Prod.snd)),Prod.ext ha hb,?_⟩
  intro s hs i
  simp only [view_fst,view_snd,he _ hs.1,hf _ hs.2]
  rfl

def control [Fintype S] (s : S) : Screen S where
  X := S
  blank := s
  init := s
  render v i := if i = 0 then v else s
  start := by simp

theorem control_test [Fintype S] (s : S) (P : S → Prop) : (control s).Tests P := by
  refine ⟨fun x => x.first = true → P x.here,by simp [solid],fun t => ?_⟩
  refine ⟨fun h i hi => ?_,fun h => h 0 rfl⟩
  cases i
  · exact h
  contradiction

theorem control_write [Fintype S] (s : S) (P : S → Prop) (f : S → S) :
    (control s).Writes P f := by
  refine ⟨fun x => if x.first then f x.here else s,rfl,fun t _ i => ?_⟩
  cases i <;> rfl

end Screen

end Grid

end Attainable
end
