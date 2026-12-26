module

public import RateReview.Proofs.ProtocolCode

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


def requests (p : Plant) (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun t =>
    ((List.range p.links.length).flatMap fun e =>
      timeKey e t :: (words (symbols p) (t+1)).map (sendKey e)) ++
    ((List.range p.nodes.length).flatMap fun v =>
      (words (mails p) (t+1)).map (actKey v))

def limit (p : Plant) (n : ℕ) := (requests p n).sum + 1
def tables (p : Plant) (n : ℕ) := words (symbols p) (limit p n)

@[fun_prop] theorem pr_requests : Primrec (fun t : Plant × ℕ => requests t.1 t.2) := by
  unfold requests
  fun_prop

@[fun_prop] theorem pr_limit : Primrec (fun t : Plant × ℕ => limit t.1 t.2) := by
  unfold limit
  fun_prop

@[fun_prop] theorem pr_tables : Primrec (fun t : Plant × ℕ => tables t.1 t.2) := by
  unfold tables
  fun_prop

variable {p : Plant} {f g : Stream} {n t : ℕ}

def Agree (p : Plant) (n : ℕ) (f g : Stream) := ∀ i < limit p n, f i = g i

theorem Agree.lookup (h : Agree p n f g) {i : ℕ} (hi : i ∈ requests p n) : f i = g i :=
  h i (Nat.lt_succ_of_le (List.le_sum_of_mem hi))

theorem Agree.symm (h : Agree p n f g) : Agree p n g f := fun i hi => (h i hi).symm

theorem agree_initial (p : Plant) (n : ℕ) (f : Stream) :
    Agree p n (table (initial f (limit p n))) f := fun _ hi => getD_initial hi 0

theorem Agree.clock (h : Agree p n f g) (ht : t < n) (e : Edge p) :
    (coded p f).clock e t = (coded p g).clock e t := by
  apply congrArg (clip _)
  exact h.lookup (List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,List.mem_append_left _
    (List.mem_flatMap.mpr ⟨e.val,List.mem_range.mpr e.isLt,List.mem_cons_self⟩)⟩)

theorem Agree.send (h : Agree p n f g) (ht : t < n) (e : Edge p) {l : List ℕ}
    (hl : l ∈ words (symbols p) (t+1)) :
    (coded p f).send e l = (coded p g).send e l := by
  change clip ((coded p f).clock e (l.length-1)) _ =
    clip ((coded p g).clock e (l.length-1)) _
  rw [(mem_words.mp hl).1,Nat.add_sub_cancel,h.clock ht]
  apply congrArg (clip _)
  exact h.lookup (List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,List.mem_append_left _
    (List.mem_flatMap.mpr ⟨e.val,List.mem_range.mpr e.isLt,List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨l,hl,rfl⟩)⟩)⟩)

theorem Agree.act (h : Agree p n f g) (ht : t < n) (v : Vertex p) {l : List (Mail p)}
    (hl : written l ∈ words (mails p) (t+1)) :
    (coded p f).act v l = (coded p g).act v l := by
  apply congrArg (min _)
  exact h.lookup (List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,List.mem_append_right _
    (List.mem_flatMap.mpr ⟨v.val,List.mem_range.mpr v.isLt,List.mem_map.mpr
      ⟨written l,hl,rfl⟩⟩)⟩)

theorem Agree.letters (h : Agree p n f g) (hp : Valid p) (ht : t < n)
    {x : ℕ → State p} {y : ℕ → Vertex p → ℕ} (hy : ∀ a < n, ∀ v, Reading p v (x a v) (y a v)) :
    Attainable.letters p (coded p f) y t = Attainable.letters p (coded p g) y t := by
  funext e
  apply h.send ht
  apply mem_words_initial
  intro i hi
  let v : Vertex p := ⟨_,tail_lt hp e⟩
  rw [show (p.links.get e).1 = v.val from rfl,getD_ofFn]
  exact mem_symbols.mpr (reading_le (hy i (by omega) v))

theorem Agree.commands (h : Agree p n f g) (hp : Valid p) (ht : t < n)
    {x : ℕ → State p} {y : ℕ → Vertex p → ℕ} (hy : ∀ a < n, ∀ v, Reading p v (x a v) (y a v)) :
    Attainable.commands p (coded p f) y t = Attainable.commands p (coded p g) y t := by
  funext v
  have he : initial (fun a e => if (p.links.get e).2 = v.val then
      Attainable.letters p (coded p f) y a e else 0) (t+1) =
      initial (fun a e => if (p.links.get e).2 = v.val then
      Attainable.letters p (coded p g) y a e else 0) (t+1) := by
    apply initial_congr
    intro i hi
    rw [h.letters hp (by omega : i < n) hy]
  unfold Attainable.commands
  rw [he]
  apply h.act ht
  rw [written,map_initial]
  apply mem_words_initial
  intro i _
  apply mem_words_ofFn
  intro e
  apply mem_symbols.mpr
  split
  · exact (letters_le (coded_legal hp g) y i e).trans (peak_le p e)
  · omega

theorem Agree.safe_imp (h : Agree p n f g) (hp : Valid p) {r : ℝ}
    (hf : SafeThrough p (coded p f) r n) : SafeThrough p (coded p g) r n := by
  intro x y hx hy
  apply hf x y hx
  intro t ht
  rw [h.commands hp ht (fun i hi => (hy i hi).1)]
  exact hy t ht

theorem Agree.safe (h : Agree p n f g) (hp : Valid p) (r : ℝ) :
    SafeThrough p (coded p f) r n ↔ SafeThrough p (coded p g) r n :=
  ⟨h.safe_imp hp,h.symm.safe_imp hp⟩

theorem serial_table (s : Protocol p) (n : ℕ) :
    initial (serial s) (limit p n) ∈ tables p n :=
  mem_words_initial fun _ _ => serial_mem _ _

end Effective

end Attainable
end
