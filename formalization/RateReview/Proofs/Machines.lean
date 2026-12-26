module

public import RateReview.Proofs.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite devices on normalized formal inputs and autonomous clocks, §2.2. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable


variable {p : Plant} {s : Protocol p}

/-- Number of possible readings at the tail of an edge. -/
def alphabet (p : Plant) (e : Edge p) : ℕ :=
  (p.nodes.getD (p.links.get e).1 ([], [], [])).2.2.length

theorem tail_lt (hp : Valid p) (e : Edge p) : (p.links.get e).1 < p.nodes.length :=
  (hp.1 _ (List.get_mem p.links e)).1

theorem alphabet_eq (hp : Valid p) (e : Edge p) :
    alphabet p e = (fibers p ⟨_,tail_lt hp e⟩).length := by
  unfold alphabet fibers
  rw [List.getD_eq_getElem _ _ (tail_lt hp e)]
  rfl

theorem alphabet_pos (hp : Valid p) (e : Edge p) : 0 < alphabet p e := by
  rw [alphabet_eq hp]
  exact List.length_pos_iff.mpr (hp.2.2.2.1 _).2.2.2.2.1

def cleanReading (p : Plant) (e : Edge p) (a : ℕ) := a % alphabet p e

def cleanMail (p : Plant) (m : Mail p) : Mail p := fun e => m e % (peak p e + 1)

theorem finite_cleanReading (hp : Valid p) (e : Edge p) :
    (range (cleanReading p e)).Finite := by
  apply (finite_Iio (alphabet p e)).subset
  rintro _ ⟨a,rfl⟩
  exact Nat.mod_lt a (alphabet_pos hp e)

theorem finite_cleanMail (p : Plant) : (range (cleanMail p)).Finite := by
  refine (Finite.pi' (fun e : Edge p => finite_Iio (peak p e + 1))).subset ?_
  rintro _ ⟨m,rfl⟩ e
  exact Nat.mod_lt _ (Nat.succ_pos _)

/-- A finite lookup table whose indices are given by a primitive recursive map. -/
theorem primrec_lookup {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → β} (hf : Primrec f) (hr : (range f).Finite) (g : β → γ) :
    Primrec (fun a => g (f a)) := by
  by_cases h : Nonempty α
  · obtain ⟨a₀⟩ := h
    suffices ht : ∀ S : Set β, S.Finite → ∃ u : α → γ, Primrec u ∧
        ∀ a, f a ∈ S → u a = g (f a) by
      obtain ⟨u,hu,he⟩ := ht _ hr
      exact hu.of_eq fun a => he a (mem_range_self _)
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨_, Primrec.const (g (f a₀)), by simp⟩
    | @insert b S _ _ ih =>
      obtain ⟨u,hu,he⟩ := ih
      refine ⟨_, Primrec.ite (Primrec.eq.comp hf (.const b)) (.const (g b)) hu, ?_⟩
      intro a ha
      split
      · next h => rw [h]
      · next h => exact he a ((mem_insert_iff.mp ha).resolve_left h)
  · have := not_nonempty_iff.mp h
    exact Primrec.dom_finite _

theorem Device.primrec {α : Type} [Primcodable α] {norm : α → α} {f : List α → ℕ}
    (hd : Device norm f) (h : Primrec norm) (hr : (range norm).Finite) : Primrec f := by
  obtain ⟨n,q,step,out,hd⟩ := hd
  let u : Fin n × α → Fin n × α := fun v => (v.1,norm v.2)
  have hu : Primrec u := Primrec.fst.pair (h.comp .snd)
  have hr' : (range u).Finite := by
    apply (finite_univ.prod hr).subset
    rintro _ ⟨v,rfl⟩
    exact ⟨mem_univ _, mem_range_self v.2⟩
  have hs : Primrec (fun v : Fin n × α => step v.1 (norm v.2)) :=
    primrec_lookup hu hr' (fun w => step w.1 w.2)
  have hfold : Primrec (fun l : List α => l.foldl (fun b a => step b (norm a)) q) :=
    Primrec.list_foldl (h := fun _ v => step v.1 (norm v.2)) .id (.const q) (hs.comp .snd)
  apply ((Primrec.dom_finite out).comp hfold).of_eq
  intro l
  rw [hd, List.foldl_map]

theorem ClockMachine.primrec {f : ℕ → ℕ} (hc : ClockMachine f) : Primrec f := by
  obtain ⟨n,q,step,out,h⟩ := hc
  have hr := Primrec.nat_rec₁ (f := fun _ st => step st) q ((Primrec.dom_finite step).comp .snd)
  exact ((Primrec.dom_finite out).comp hr).of_eq fun t => (h t).symm

theorem FiniteState.algorithmic (hs : FiniteState s) (hp : Valid p) : Algorithmic s := by
  refine ⟨fun e => (hs.1 e).primrec.to_comp, fun e => ?_, fun v => ?_⟩
  · exact ((hs.2.1 e).primrec (Primrec.nat_mod.comp .id (.const _))
      (finite_cleanReading hp e)).to_comp
  · have hc : Primrec (cleanMail p) := by
      apply Primrec.fin_curry.mpr
      have ha : Primrec (fun w : Mail p × Edge p => w.1 w.2) := Primrec.fin_app
      exact Primrec.nat_mod.comp ha ((Primrec.dom_finite fun e => peak p e + 1).comp .snd)
    exact ((hs.2.2 v).primrec hc (finite_cleanMail p)).to_comp

theorem ClockMachine.periodic {f : ℕ → ℕ} (hc : ClockMachine f) : PeriodicTail f := by
  obtain ⟨n,q,step,out,h⟩ := hc
  let v : ℕ → Fin n := fun t => Nat.rec q (fun _ state => step state) t
  obtain ⟨i,j,hne,hij⟩ := Finite.exists_ne_map_eq_of_infinite v
  have hex : ∃ a b, a < b ∧ v a = v b := by
    rcases hne.lt_or_gt with hlt | hlt
    · exact ⟨i,j,hlt,hij⟩
    · exact ⟨j,i,hlt,hij.symm⟩
  obtain ⟨a,b,hab,he⟩ := hex
  refine ⟨a,b-a,by omega,?_⟩
  intro t ht
  have hv : v (t + (b-a)) = v t := by
    induction t, ht using Nat.le_induction with
    | base => rw [show a + (b-a) = b by omega, he]
    | succ t _ ih =>
      rw [Nat.succ_add]
      exact congrArg step ih
  rw [h,h t]
  exact congrArg out hv

end Attainable
end
