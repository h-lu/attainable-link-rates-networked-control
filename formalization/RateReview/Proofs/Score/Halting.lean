module

public import RateReview.Proofs.Score.Recursion

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


open Nat.Partrec

def initialStore (i : ℕ) : Store := Function.update 0 0 i

def Accepts (C : Chart) (n : ℕ) := ∃ s, Run C (initialStore n) s

def inputSlot (i : Fin 2) := i.val

def guess := repeatable (put 1 (some 1) 1)

theorem guess_sound {s t : Store} (h : Run guess s t) : t 0 = s 0 := by
  apply run_invariant (fun t => t 0 = s 0) (run_repeatable.mp h) rfl
  intro u v h h'
  exact ((write_put ..).2 _ _ h).1 0 (by omega) |>.trans h'

theorem guess_witness (i n : ℕ) :
    ∃ t, Run guess (initialStore i) t ∧ t 1 = n := by
  obtain ⟨t,h,h'⟩ := run_n (k := 1) (total_put 1 (some 1) 1)
    (fun s t ht => ((write_put ..).2 _ _ ht).2) (initialStore i) n
  exact ⟨t,run_repeatable.mpr h,by simpa [initialStore] using h'⟩

theorem accepts_exists (f : ℕ → ℕ → ℕ) (hf : Primrec₂ f) :
    ∃ C : Chart, Nonempty C.A ∧ ∀ i, Accepts C i ↔ ∃ n, f i n = 0 := by
  have h := builds (Nat.Primrec'.prim_iff₂.mpr hf)
  obtain ⟨C,ht,hw⟩ := h 2 inputSlot (fun i => i.isLt)
  have hc (s t) (h : Run C s t) : t 2 = f (s 0) (s 1) := by
    simpa [read_tail,inputSlot] using (hw _ _ h).2
  let D := seq (put 3 none 0) (single (.test 2 3))
  have hd (s) : (∃ t, Run D s t) ↔ s 2 = 0 := by
    simp [D,run_seq,run_put,run_test,val]
  refine ⟨seq (seq guess C) D,⟨none⟩,fun i => ?_⟩
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨t,h,h'⟩ := run_seq.mp hs
    obtain ⟨u,hu,ht'⟩ := run_seq.mp h
    have he := (hd t).mp ⟨s,h'⟩
    rw [hc _ _ ht',guess_sound hu,initialStore,Function.update_self] at he
    exact ⟨_,he⟩
  · rintro ⟨n,hn⟩
    obtain ⟨u,hu,hu'⟩ := guess_witness i n
    obtain ⟨v,hv⟩ := ht u
    have he : v 2 = 0 := by
      rw [hc _ _ hv,hu',guess_sound hu,initialStore,Function.update_self,hn]
    obtain ⟨t,h'⟩ := (hd v).mpr he
    exact ⟨t,run_seq.mpr ⟨_,run_seq.mpr ⟨_,hu,hv⟩,h'⟩⟩

theorem halting_chart :
    ∃ C : Chart, Nonempty C.A ∧ ∀ i, Accepts C i ↔ ((Denumerable.ofNat Code i).eval 0).Dom := by
  let f (i n : ℕ) := if (Code.evaln n (Denumerable.ofNat Code i) 0).isSome then 0 else 1
  have he : Primrec (fun z : ℕ × ℕ => Code.evaln z.2 (Denumerable.ofNat Code z.1) 0) :=
    Code.primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat Code).comp .fst)).pair (.const 0))
  have hf : Primrec₂ f := Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp he) (.const true))
    (.const _) (.const _)
  obtain ⟨C,ha,hc⟩ := accepts_exists f hf
  exact ⟨C,ha,fun i => by simp [hc,f,Code.eval_eq_rfindOpt,Nat.rfindOpt_dom,Option.isSome_iff_exists]⟩

end Score

end Attainable
end
