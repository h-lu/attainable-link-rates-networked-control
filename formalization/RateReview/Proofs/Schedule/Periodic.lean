module

public import RateReview.Proofs.Schedule.Driver

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Schedule
open Effective Automata


theorem generator {α : Type} {P : ℕ → α} (hp : PeriodicTail P) :
    ∃ (m : ℕ) (q : Fin m) (δ : Fin m → Fin m) (o : Fin m → α),
      ∀ i, P i = o (δ^[i] q) := by
  obtain ⟨a,n,hn,h⟩ := hp
  let m := a+n
  let q : Fin m := ⟨0,by unfold m; omega⟩
  let δ (i : Fin m) : Fin m := if hi : i.val+1 < m then ⟨_,hi⟩ else ⟨a,by unfold m; omega⟩
  have hδ (j : Fin m) (k : ℕ) : P (j.val+1+k) = P ((δ j).val+k) := by
    unfold δ
    split
    · rfl
    · next hj =>
      have h' : j.val+1 = m := by omega
      rw [h',show m+k = a+k+n by unfold m; omega,h _ (by omega)]
  have he (i k : ℕ) : P (i+k) = P ((δ^[i] q).val + k) := by
    induction i generalizing k with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',← hδ,Nat.add_assoc,Nat.add_assoc]
      exact ih (1+k)
  exact ⟨m,q,δ,fun i => P i.val,fun i => he i 0⟩

theorem driven {d : ℕ} {P : Program} (hp : PeriodicTail P) {α : Type}
    (u : α → α) (enc : α → ℕ) (T : Card → Table) (cap : Card → ℕ → ℕ)
    (b : ℕ) (hb : ∀ c x, cap c x ≤ b)
    {f : List α → ℕ} (hf : ∀ l, f l = cap (P (l.length-1))
      (run d (fun t => T (P t)) ((l.map u).map enc)).2.2) : Device u f := by
  obtain ⟨m,q,δ,o,ho⟩ := generator hp
  let Q := Fin m × Fin (d+1) × Fin (b+1)
  let start : Q := (q,⟨0,Nat.succ_pos _⟩,⟨cap (P 0) 0,Nat.lt_succ_of_le (hb _ _)⟩)
  let next (s : Q) (a : α) : Q :=
    let v := fetch d (T (o s.1),s.2.1.val,enc a)
    (δ s.1,⟨v.1,Nat.lt_succ_of_le (min_le_left _ _)⟩,
      ⟨cap (o s.1) v.2,Nat.lt_succ_of_le (hb _ _)⟩)
  apply device_rep start next (fun s => s.2.2.val)
  intro l
  let V := fun t => T (P t)
  have he (w : List α) :
      let s := (w.map u).foldl next start
      s.1 = δ^[w.length] q ∧ s.2.1.val = (run d V ((w.map u).map enc)).2.1 ∧
      s.2.2.val = f w := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨rfl,rfl,(hf []).symm⟩
    | append_singleton l a ih =>
      dsimp only at ih ⊢
      rw [hf]
      simp only [List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,
        List.foldl_nil,next,ih.1,ih.2.1,List.length_append,List.length_singleton,
        Nat.add_sub_cancel,run_snoc,List.length_map,Function.iterate_succ_apply',← ho,V]
      exact ⟨trivial,trivial,trivial⟩
  exact (he l).2.2.symm

theorem play_finite {p : Plant} {d : ℕ} {P : Program} (hp : PeriodicTail P) :
    FiniteState (play p d P) := by
  refine ⟨fun e => ?_,fun e => ?_,fun v => ?_⟩
  · obtain ⟨m,q,δ,o,ho⟩ := generator hp
    apply clock_rep q δ (fun j => clip (peak p e) (size (o j) e.val))
    intro i
    rw [play_clock,ho]
  · refine driven (d := d) hp (cleanReading p e) id (fun c => tx c e.val)
      (fun c => clip (clip (peak p e) (size c e.val))) (peak p e)
      (fun _ _ => (min_le_left _ _).trans (min_le_left _ _)) ?_
    intro l
    rw [play_send,play_clock,List.map_id]
    rfl
  · refine driven (d := d) hp (cleanMail p) (encodeMail p) (fun c => rx c v.val)
      (fun _ => min ((actions p v).length-1)) _ (fun _ _ => min_le_left _ _) ?_
    exact play_act _ _ _ _

end Schedule

end Attainable
end
