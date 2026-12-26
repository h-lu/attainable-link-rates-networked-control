module

public import RateReview.Proofs.Wire.Channel

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Wire
open Design Effective Signal Storage

variable {g : Net} {K U : Type} [Fintype K] [Fintype U] [Nonempty U]
  {P : ℕ} {p : Plant}

def src (hg : GraphOK g) (e : Link g) : Site g := ⟨_,(hg _ (List.get_mem _ e)).1⟩
def dst (hg : GraphOK g) (e : Link g) : Site g := ⟨_,(hg _ (List.get_mem _ e)).2⟩

def Source (g : Net) (v : Site g) := ∀ e : Link g, (g.links.get e).2 ≠ v.val
def Unique (g : Net) (e : Link g) :=
  ∀ f : Link g, g.links.get f = g.links.get e → f = e

namespace Channel

variable (w : Channel g K U P p)

omit [Nonempty U] in
theorem ends (e : Link g) : p.links.get (w.link.symm e) = g.links.get e := by
  rw [w.edge,w.link.apply_symm_apply]

def packet (s : Protocol p) (r : Inputs g K) (t : ℕ) (e : Link g) : ℕ :=
  letters p s (w.packed r) t (w.link.symm e)

def received (s : Protocol p) (r : Inputs g K) (v : Site g) (t : ℕ) (e : Edge p) :=
  if (g.links.get (w.link e)).2 = v.val then w.packet s r t (w.link e) else 0

theorem moves_eq (s : Protocol p) (r : Inputs g K) (t v) :
    w.moves s r t v =
      action U (s.act (w.site.symm v) (initial (w.received s r v) (t+1))) := by
  unfold moves commands received packet
  have he : (w.site.symm v).val = v.val := rfl
  simp only [w.edge,he,Equiv.symm_apply_apply]

def fixed (s : Protocol p) (v : Site g) (t : ℕ) : U :=
  action U (s.act (w.site.symm v) (initial (fun _ => 0) (t+1)))

theorem fixed_eq {v : Site g} (hv : Source g v) (s : Protocol p) (r : Inputs g K) (t) :
    w.moves s r t v = w.fixed s v t := by
  rw [moves_eq,fixed]
  unfold received
  simp only [ite_eq_right (hv _)]
  rfl

omit [Nonempty U] in
theorem packet_eq (s : Protocol p) (r : Inputs g K) (t e) :
    w.packet s r t e = s.send (w.link.symm e)
      (initial (fun i => aCode (r i (src w.graphOK e))) (t+1)) := by
  unfold packet letters
  rw [w.ends]
  congr 1
  apply congrArg (fun f : ℕ → ℕ => initial f (t+1))
  funext i
  have he : (g.links.get e).1 = (w.site.symm (src w.graphOK e)).val := rfl
  rw [he,getD_ofFn _ _ (w.site.symm _),packed,Equiv.apply_symm_apply]

omit [Nonempty U] in
theorem packet_ok {s : Protocol p} (hl : Legal p s) (r : Inputs g K) (t e) :
    1 ≤ w.packet s r t e ∧ w.packet s r t e ≤ s.clock (w.link.symm e) t := by
  unfold packet letters
  generalize h : initial _ (t+1) = l
  have he : l.length = t+1 := by rw [← h,length_initial]
  simpa [he] using hl.2.1 (w.link.symm e) l (by simp [← List.length_pos_iff,he])

omit [Nonempty U] in
theorem packet_congr (s : Protocol p) {r r' : Inputs g K} {t e}
    (he : ∀ i ≤ t, r i (src w.graphOK e) = r' i (src w.graphOK e)) :
    w.packet s r t e = w.packet s r' t e := by
  rw [packet_eq,packet_eq]
  congr 1
  exact List.map_congr_left fun i hi => congrArg aCode (he i (Nat.le_of_lt_succ (List.mem_range.mp hi)))

theorem moves_congr (s : Protocol p) {r r' : Inputs g K} {t v}
    (h : ∀ i ≤ t, ∀ e, dst w.graphOK e = v → w.packet s r i e = w.packet s r' i e) :
    w.moves s r t v = w.moves s r' t v := by
  rw [moves_eq,moves_eq]
  congr 2
  apply List.map_congr_left
  intro i hi
  funext e
  unfold received
  split
  · next he => exact h i (Nat.le_of_lt_succ (List.mem_range.mp hi)) _ (Fin.ext he)
  · rfl

end Channel

end Wire

end Attainable
end
