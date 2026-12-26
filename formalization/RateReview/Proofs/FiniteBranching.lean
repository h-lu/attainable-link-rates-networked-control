module

public import RateReview.Proofs.ExactCosts

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


open scoped Topology

theorem cylinder_closed (n : ℕ) (P : List ℕ → Prop) :
    IsClosed {f : Stream | P (initial f n)} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro f hf
  have h : ∀ᶠ g : Stream in 𝓝 f, ∀ i ∈ Finset.range n, g i = f i := by
    apply (eventually_all_finset _).mpr
    intro i _
    have ht : Tendsto (fun g : Stream => g i) (𝓝 f) (𝓝 (f i)) :=
      (continuous_apply i).tendsto f
    rwa [show 𝓝 (f i) = pure (f i) from congrFun (nhds_discrete ℕ) _,tendsto_pure] at ht
  filter_upwards [h] with g hg
  change ¬P (initial g n)
  rwa [initial_congr (g := f) fun i hi => hg _ (Finset.mem_range.mpr hi)]

def budgeted (p : Plant) : Set Stream := {f | ∀ i, f i ∈ symbols p}

def horizon (p : Plant) (n : ℕ) := (initial (limit p) (n+1)).sum

def sectionOK (p : Plant) (T : ℕ → List ℕ → Prop) (n : ℕ) (f : Stream) :=
  ∀ m < n+1, T m (initial f (limit p m))

def level (p : Plant) (T : ℕ → List ℕ → Prop) (n : ℕ) : Prop :=
  ∃ l ∈ words (symbols p) (horizon p n), sectionOK p T n (table l)

@[fun_prop] theorem pr_horizon :
    Primrec (fun z : Plant × ℕ => horizon z.1 z.2) := by unfold horizon; fun_prop

theorem pr_level {α : Type} [Primcodable α] {p : α → Plant}
    {T : α → ℕ → List ℕ → Prop} (hp : Primrec p)
    (hT : PrimrecPred (fun z : α × ℕ × List ℕ => T z.1 z.2.1 z.2.2)) :
    PrimrecPred (fun z : α × ℕ => level (p z.1) (T z.1) z.2) := by
  unfold level sectionOK
  fun_prop

theorem budgeted_compact (p : Plant) : IsCompact (budgeted p) :=
  isCompact_pi_infinite (s := fun _ => {i | i ∈ symbols p}) fun _ => (symbols p).finite_toSet.isCompact

theorem level_iff (p : Plant) (T : ℕ → List ℕ → Prop) (n : ℕ) :
    level p T n ↔ (budgeted p ∩ {f | sectionOK p T n f}).Nonempty := by
  constructor
  · rintro ⟨l,hl,ht⟩
    refine ⟨_,?_,ht⟩
    intro i
    by_cases hi : i < l.length
    · rw [table,List.getD_eq_getElem _ _ hi]
      exact (mem_words.mp hl).2 _ (List.getElem_mem _)
    rw [table,List.getD_eq_default _ _ (not_lt.mp hi)]
    exact mem_symbols.mpr (Nat.zero_le _)
  · rintro ⟨f,hf,ht⟩
    refine ⟨_,mem_words_initial (n := horizon p n) (fun i _ => hf i),?_⟩
    intro m hm
    have he : limit p m ≤ horizon p n :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨m,List.mem_range.mpr hm,rfl⟩)
    rw [initial_congr (f := table (initial f (horizon p n))) (g := f) (fun i hi => getD_initial (hi.trans_le he) 0)]
    exact ht m hm

theorem levels_iff (p : Plant) (T : ℕ → List ℕ → Prop) :
    (∀ n, level p T n) ↔ ∃ f ∈ budgeted p, ∀ n, T n (initial f (limit p n)) := by
  let S := fun n => budgeted p ∩ {f | sectionOK p T n f}
  have hc : ∀ n, IsCompact (S n) := by
    intro n
    apply (budgeted_compact p).inter_right
    rw [show {f | sectionOK p T n f} = ⋂ m, ⋂ (_ : m < n+1),
        {f | T m (initial f (limit p m))} by ext; simp [sectionOK]]
    exact isClosed_iInter fun m => isClosed_iInter fun _ => cylinder_closed _ _
  constructor
  · intro h
    have hs : (⋂ n, S n).Nonempty := by
      apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
        _ (fun n => (level_iff _ _ _).mp (h n)) (hc 0) (fun i => (hc i).isClosed)
      exact fun _ _ hf => ⟨hf.1,fun m hm => hf.2 m (by omega)⟩
    obtain ⟨f,hf⟩ := hs
    rw [Set.mem_iInter] at hf
    exact ⟨f,(hf 0).1,fun n => (hf n).2 n (by omega)⟩
  · rintro ⟨f,hf,ht⟩ n
    exact (level_iff _ _ _).mpr ⟨f,hf,fun m _ => ht m⟩

end Effective

end Attainable
end
