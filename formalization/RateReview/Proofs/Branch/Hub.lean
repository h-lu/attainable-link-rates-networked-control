module

public import RateReview.Proofs.Branch.Compile

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Branch
open Effective Grid Wire Design Signal Storage Library Probe Guard

variable {g : Net} {S A : Type} {E : Screen S} {P n : ℕ} {p : Plant}

structure Hub (g : Net) where
  hg : GraphOK g
  simple : g.links.Nodup
  edge : ℕ × ℕ
  mem : edge ∈ g.links
  priv : ∀ e ∈ g.links, e.2 ≠ edge.1

theorem hub_exists (hg : Bipartite g) (hne : 0 < g.links.length) : Nonempty (Hub g) := by
  obtain ⟨ho,hs,I,hi⟩ := hg
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil g.links (List.length_pos_iff.mp hne)
  exact ⟨ho,hs,a,ha,fun e he h => (hi e he).2 (h.symm ▸ (hi a ha).1)⟩

namespace Hub
variable (B : Hub g)

abbrev v := B.edge.1
abbrev net := attach g B.v

theorem lt : B.v < g.count := (B.hg _ B.mem).1

theorem graph : GraphOK B.net := by
  intro e he
  have := B.lt
  simp only [net,attach,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with he|rfl|rfl|rfl|rfl
  · have := B.hg _ he
    change _ < g.count+4 ∧ _ < g.count+4
    omega
  all_goals simp only [net,attach]; omega

theorem nodup : B.net.links.Nodup := by
  have hv : B.v ≠ g.count := B.lt.ne
  apply List.nodup_append.mpr
  refine ⟨B.simple,?_,?_⟩
  · simp [hv]
  · intro a ha b hb he
    have := (B.hg _ ha).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst a
    rcases hb with rfl|rfl|rfl|rfl <;> simp at this

def port (i : Fin 4) : Link B.net :=
  ⟨g.links.length+i.val,by simp [net,attach]⟩

theorem wire (i : Fin 4) : B.net.links.get (B.port i) =
    [(B.v,g.count+1),(B.v,g.count+3),(g.count,g.count+2),(g.count,g.count+3)].get i := by
  simp only [net,attach,port,List.get_eq_getElem]
  rw [List.getElem_append_right (by omega)]
  simp

theorem data_or_port (e : Link B.net) :
    e.val < g.links.length ∨ ∃ i, e = B.port i := by
  have he : e.val < g.links.length+4 := by simpa [net,attach] using e.isLt
  by_cases h : e.val < g.links.length
  · exact .inl h
  exact .inr ⟨⟨e.val-g.links.length,by omega⟩,Fin.ext (by simp [port]; omega)⟩

theorem tree_facts (e : Link B.net) :
    (B.net.links.get e).2 ≠ B.v ∧
    ((B.net.links.get e).2 = g.count+1 → (B.net.links.get e).1 = B.v) ∧
    ((B.net.links.get e).2 = g.count+2 → (B.net.links.get e).1 = g.count) := by
  have h := List.get_mem B.net.links e
  generalize B.net.links.get e = a at *
  have := B.lt
  simp only [net,attach,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|rfl|rfl|rfl|rfl
  · have hv : a.2 ≠ B.v := B.priv a h
    have := (B.hg a h).2
    omega
  all_goals dsimp only; omega

def tree : Tree B.net where
  hg := B.graph
  a := B.port 0
  b := B.port 1
  c := B.port 2
  d := B.port 3
  distinct := by
    intro h
    have he := congrArg Fin.val h
    simp only [src,B.wire] at he
    exact B.lt.ne he
  ab := by apply Fin.ext; simp only [src,B.wire]; rfl
  cd := by apply Fin.ext; simp only [src,B.wire]; rfl
  join := by apply Fin.ext; simp only [dst,B.wire]; rfl
  priv := by
    intro e
    simp only [src,B.wire]
    exact (B.tree_facts e).1
  far := by
    intro e he hs
    have hd := congrArg Fin.val he
    have hh := congrArg Fin.val hs
    simp only [src,dst,B.wire] at hd hh
    exact B.lt.ne (((B.tree_facts e).2.1 hd).symm.trans hh)
  other := by
    intro e he hs
    have hd := congrArg Fin.val he
    have hh := congrArg Fin.val hs
    simp only [src,dst,B.wire] at hd hh
    exact B.lt.ne (hh.symm.trans ((B.tree_facts e).2.2 hd))
  unique := fun _ _ h => B.nodup.get_inj_iff.mp h

def lift (m : Link g → ℕ) (e : Link B.net) :=
  if h : e.val < g.links.length then m ⟨_,h⟩ else 2

def plan (m : Call A → Link g → ℕ) (hP : 2 ≤ P)
    (hm : ∀ z e, 1 ≤ m z e ∧ m z e ≤ P) : Plan B.tree A P where
  high := hP
  size z := B.lift (m z)
  bound := by
    intro z e
    unfold lift
    split
    · exact hm ..
    · exact ⟨by decide,hP⟩
  copy := by
    intro z e he
    rcases he with rfl|rfl|rfl|rfl <;>
      simp [tree,lift,port]

end Hub

end Branch

end Attainable
end
