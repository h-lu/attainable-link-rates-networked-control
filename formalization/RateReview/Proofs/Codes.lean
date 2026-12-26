module

public import RateReview.Proofs.QE.Atoms
public import RateReview.Proofs.Uniformity

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


def plantEquiv : Plant ≃ RawPlant :=
  ⟨fun p => (p.nodes,p.links,p.peaks,p.goal,p.depth),
   fun u => ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : Primcodable Plant := Primcodable.ofEquiv RawPlant plantEquiv

def raw (p : Plant) : RawPlant := plantEquiv p

def plant (a : RawPlant) : Plant := plantEquiv.symm a

@[fun_prop] theorem pr_raw : Primrec raw := Primrec.encode_iff.mp (Primrec.encode (α := Plant))
@[fun_prop] theorem pr_plant : Primrec plant := Primrec.encode_iff.mp (Primrec.encode (α := RawPlant))

open Primrec in
@[fun_prop] theorem pr_nodes : Primrec Plant.nodes := fst.comp pr_raw
open Primrec in
@[fun_prop] theorem pr_links : Primrec Plant.links := fst.comp (snd.comp pr_raw)
open Primrec in
@[fun_prop] theorem pr_peaks : Primrec Plant.peaks := fst.comp (snd.comp (snd.comp pr_raw))
open Primrec in
@[fun_prop] theorem pr_goal : Primrec Plant.goal := fst.comp (snd.comp (snd.comp (snd.comp pr_raw)))
open Primrec in
@[fun_prop] theorem pr_depth : Primrec Plant.depth := snd.comp (snd.comp (snd.comp (snd.comp pr_raw)))

@[fun_prop] theorem pr_readPlant : Primrec readPlant := pr_plant.comp (Primrec.ofNat _)
@[fun_prop] theorem pr_plantPart : Primrec plantPart := by unfold plantPart; fun_prop

attribute [fun_prop] pr_pricePart pr_nonneg

@[simp] theorem read_encode (p : Plant) : readPlant (Encodable.encode p) = p := by
  change plant (Denumerable.ofNat RawPlant (Encodable.encode (raw p))) = p
  rw [Denumerable.ofNat_encode]
  rfl

def dataAt (p : Plant) (i : ℕ) := p.nodes.getD i ([],[],[])
def dims (p : Plant) := p.nodes.map (fun d => d.2.1.length)
def width (p : Plant) := (dims p).sum
def offset (p : Plant) (i : ℕ) := ((dims p).take i).sum
def sizeAt (p : Plant) (i : ℕ) := (dataAt p i).2.1.length

@[fun_prop] theorem pr_sum : Primrec (fun l : List ℕ => l.sum) := Primrec.list_sum .id

@[fun_prop] theorem pr_dataAt : Primrec (fun t : Plant × ℕ => dataAt t.1 t.2) := by
  unfold dataAt
  fun_prop

@[fun_prop] theorem pr_dims : Primrec dims := by
  unfold dims
  fun_prop

@[fun_prop] theorem pr_width : Primrec width := by
  unfold width
  fun_prop

@[fun_prop] theorem pr_offset : Primrec (fun t : Plant × ℕ => offset t.1 t.2) := by
  unfold offset
  fun_prop

@[fun_prop] theorem pr_sizeAt : Primrec (fun t : Plant × ℕ => sizeAt t.1 t.2) := by
  unfold sizeAt
  fun_prop


variable {α : Type} {n : ℕ}

theorem getD_fin (l : List α) (d : α) (i : Fin l.length) : l.getD i.val d = l.get i :=
  List.getD_eq_getElem _ _ i.isLt

theorem getD_ofFn (f : Fin n → α) (d : α) (i : Fin n) : (List.ofFn f).getD i.val d = f i := by
  simp [List.getD,i.isLt]

theorem map_range_ofFn (f : ℕ → α) (g : Fin n → α) (h : ∀ i, f i.val = g i) :
    (List.range n).map f = List.ofFn g := by
  apply List.ext_getElem
  · simp
  intro i hi _
  simpa using h ⟨i,by simpa using hi⟩

theorem forall_range {P : ℕ → Prop} {Q : Fin n → Prop} (he : ∀ i, P i.val ↔ Q i) :
    (∀ i ∈ List.range n, P i) ↔ ∀ i, Q i :=
  ⟨fun h i => (he i).mp (h _ (List.mem_range.mpr i.isLt)),
   fun h i hi => (he ⟨i,List.mem_range.mp hi⟩).mpr (h _)⟩

theorem exists_range {P : ℕ → Prop} {Q : Fin n → Prop} (he : ∀ i, P i.val ↔ Q i) :
    (∃ i ∈ List.range n, P i) ↔ ∃ i, Q i := by
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,List.mem_range.mp hi⟩,(he _).mp h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,List.mem_range.mpr i.isLt,(he i).mpr h⟩

variable (p : Plant)

@[simp] theorem dataAt_fin (v : Vertex p) : dataAt p v.val = p.nodes.get v := getD_fin _ _ _
@[simp] theorem sizeAt_fin (v : Vertex p) : sizeAt p v.val = dim p v := by
  rw [sizeAt,dataAt_fin]; rfl

theorem dims_eq : dims p = List.ofFn (dim p) := by
  apply List.ext_getElem
  · simp [dims]
  intro i _ _
  simp only [dims,List.getElem_map,List.getElem_ofFn]
  rfl

theorem flatten_lengths (x : State p) :
    ((List.ofFn fun v => List.ofFn (x v)).map List.length) = dims p := by
  simp [dims_eq,List.map_ofFn,Function.comp_def]

@[simp] theorem width_flatten (x : State p) : (flatten p x).length = width p := by
  rw [flatten,List.length_flatten,flatten_lengths]; rfl

theorem getD_flatten_aux (l : List (List α)) (d : α) (i j : ℕ)
    (hi : i < l.length) (hj : j < l[i].length) :
    l.flatten.getD (((l.map List.length).take i).sum + j) d = l[i].getD j d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.map_cons,List.take_zero,List.sum_nil,zero_add,List.getElem_cons_zero,
        List.flatten_cons]
      simp only [List.getD,List.getElem?_append_left (show j < a.length from hj)]
    | succ i =>
      simp only [List.flatten_cons,List.map_cons,List.take_succ_cons,List.sum_cons,
        List.getElem_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_assoc,Nat.add_sub_cancel_left]
      exact ih i (Nat.lt_of_succ_lt_succ hi) hj

theorem getD_flatten (x : State p) (v : Vertex p) (j : Fin (dim p v)) :
    (flatten p x).getD (offset p v.val + j.val) 0 = x v j := by
  rw [flatten,offset,← flatten_lengths p x,getD_flatten_aux _ _ _ _ (by simp) (by simp)]
  rw [List.getElem_ofFn,getD_ofFn]

theorem ofFn_surj (l : List α) (hl : l.length = n) : ∃ f : Fin n → α, List.ofFn f = l := by
  subst n
  exact ⟨l.get,List.ofFn_get _⟩

theorem blocks_surj (d : Fin n → ℕ) (l : List ℝ) (hl : l.length = (List.ofFn d).sum) :
    ∃ x : (i : Fin n) → Vec (d i), (List.ofFn fun i => List.ofFn (x i)).flatten = l := by
  induction n generalizing l with
  | zero =>
    simp at hl
    exact ⟨0,by simp [hl]⟩
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons] at hl
    obtain ⟨a,ha⟩ := ofFn_surj (n := d 0) (l.take (d 0)) (by rw [List.length_take]; omega)
    obtain ⟨b,hb⟩ := ih (fun i => d i.succ) (l.drop (d 0)) (by rw [List.length_drop]; omega)
    refine ⟨Fin.cons a b,?_⟩
    rw [List.ofFn_succ,List.flatten_cons]
    simpa only [Fin.cons_zero,Fin.cons_succ,ha,hb] using List.take_append_drop (d 0) l

theorem flatten_surj (l : List ℝ) (hl : l.length = width p) :
    ∃ x : State p, flatten p x = l :=
  blocks_surj (dim p) l (by rw [← dims_eq]; exact hl)

end Effective

end Attainable
end
