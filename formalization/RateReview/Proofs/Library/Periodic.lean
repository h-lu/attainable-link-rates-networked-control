module

public import RateReview.Proofs.Library.Feed

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Library
open Effective Grid Wire Automata Design Signal


variable {X V T α β : Type} [Fintype T]

namespace Reader

variable (R : Reader X V T α) {F : Feed X V}

theorem device (h : F.Bounded) (u : β → β) (d : β → α) (out : T → ℕ)
    (hd : ∀ a, d (u a) = d a) : Device u (R.read F d out) := by
  obtain ⟨hp,m,hv⟩ := h
  let f (i) := (F.word i,F.view i)
  let : Finite (range (shift f)) := tails hp
  let cut (i) : Fin (m+1) := ⟨min i m, Nat.lt_succ_of_le (min_le_right ..)⟩
  let Q := range (shift f) × Fin (m+1) × Fin (m+1) × T
  let q (i : ℕ) (s : ℕ × T) : Q := (stamp f i,cut i,cut s.1,s.2)
  let δ (s : Q) (b : β) : Q :=
    let x := s.1.val 0
    let t := cut (s.2.1.val+1)
    let j := if R.mark x.1 s.2.2.2 (d b) then t else s.2.2.1
    (Wire.next s.1,t,j,R.change x.1 s.2.2.2 (d b) (x.2 j.val))
  have he (i s a) : δ (q i s) (u a) = q (i+1) (R.step F i s (d a)) := by
    have hc : cut ((cut i).val+1) = cut (i+1) := by
      apply Fin.ext
      simp only [cut]
      omega
    simp only [δ,q,next_stamp,hc,show (stamp f i).val 0 = (F.word i,F.view i) from rfl,
      hd,step,Probe.update]
    split <;> simp [cut,hv]
  let : Finite Q := by unfold Q; infer_instance
  apply device_rep (q 0 (0,R.init)) δ (fun s => out s.2.2.2)
  intro l
  have ha : (l.map u).foldl δ (q 0 (0,R.init)) = q l.length (R.run F (l.map d)) := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      simp only [List.map_append,List.map_singleton,List.foldl_append,ih,List.foldl_cons,
        List.foldl_nil,he,List.length_append,List.length_singleton,run_add,List.length_map]
  rw [ha]; rfl

end Reader

theorem bounded_of {S A : Type} {E : Screen S} {D : Law S A E} {u : ℕ → A}
    (h : D.Plays u) (hp : PeriodicTail (fun t => (u t,D.state u t))) :
    Feed.Bounded ⟨u,fun t => E.view (D.state u t)⟩ := by
  obtain ⟨k,m,hm,hp⟩ := hp
  have ht (t) : E.Fits (k+m) (D.state u t) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases le_or_gt t (k+m) with hle|hgt
      · exact fun i hi => (h.through t).fits i (hle.trans_lt hi)
      have he := congrArg Prod.snd (hp (t-m) (by omega))
      simp only [Nat.sub_add_cancel (by omega : m ≤ t)] at he
      rw [he]
      exact ih _ (by omega)
  refine ⟨⟨k,m,hm,fun t hi => ?_⟩,k+m+2,fun t i => ?_⟩
  · exact congrArg (fun z : A × S => (z.1,E.view z.2)) (hp t hi)
  · change E.view (D.state u t) _ = E.view _ _
    rcases le_or_gt i (k+m+2) with he|he
    · rw [min_eq_left he]
    rw [min_eq_right he.le,(ht t).tail (by omega),(ht t).tail (by omega)]

end Library

end Attainable
end
