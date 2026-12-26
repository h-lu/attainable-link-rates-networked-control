module

public import RateReview.Proofs.Enumeration

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


open Encodable Denumerable

abbrev Stream := ℕ → ℕ
abbrev ReadHistory := List (List ℕ)
abbrev Request := ℕ × ℕ × ℕ

def timeKey (e t : ℕ) := encode ((0,e,t) : Request)
def sendKey (e : ℕ) (h : List ℕ) := encode ((1,e,encode h) : Request)
def actKey (v : ℕ) (h : ReadHistory) := encode ((2,v,encode h) : Request)
def clip (b a : ℕ) := min b (max 1 a)

@[fun_prop] theorem pr_timeKey : Primrec (fun t : ℕ × ℕ => timeKey t.1 t.2) := by
  unfold timeKey
  fun_prop

@[fun_prop] theorem pr_sendKey : Primrec (fun t : ℕ × List ℕ => sendKey t.1 t.2) := by
  unfold sendKey
  fun_prop

@[fun_prop] theorem pr_actKey : Primrec (fun t : ℕ × ReadHistory => actKey t.1 t.2) := by
  unfold actKey
  fun_prop

@[fun_prop] theorem pr_clip : Primrec (fun t : ℕ × ℕ => clip t.1 t.2) := by
  unfold clip
  fun_prop


def asMail (p : Plant) (h : List ℕ) : Mail p := fun e => h.getD e.val 0
def written {p : Plant} (h : List (Mail p)) : ReadHistory := h.map List.ofFn

/-- The stream is queried by disjoint keys for the three kinds of local functions. -/
def coded (p : Plant) (f : Stream) : Protocol p where
  clock e t := clip (peak p e) (f (timeKey e.val t))
  send e h := clip (clip (peak p e) (f (timeKey e.val (h.length-1)))) (f (sendKey e.val h))
  act v h := min ((actions p v).length - 1) (f (actKey v.val (written h)))

def branch {p : Plant} (s : Protocol p) (u : Request) : ℕ :=
  if u.1 = 0 then
    if h : u.2.1 < p.links.length then s.clock ⟨u.2.1,h⟩ u.2.2 else 0
  else if u.1 = 1 then
    if h : u.2.1 < p.links.length then s.send ⟨u.2.1,h⟩ (ofNat (List ℕ) u.2.2) else 0
  else if h : u.2.1 < p.nodes.length then
    s.act ⟨u.2.1,h⟩ ((ofNat ReadHistory u.2.2).map (asMail p)) else 0

def serial {p : Plant} (s : Protocol p) : Stream :=
  fun i => min (mass p) (branch s (ofNat Request i))

def table (l : List ℕ) : Stream := fun i => l.getD i 0

@[fun_prop] theorem pr_table : Primrec (fun z : List ℕ × ℕ => table z.1 z.2) := by
  unfold table; fun_prop

variable {p : Plant} {s : Protocol p}

theorem clip_spec {b : ℕ} (hb : 1 ≤ b) (a : ℕ) : 1 ≤ clip b a ∧ clip b a ≤ b :=
  ⟨le_min hb (le_max_left _ _),min_le_left _ _⟩

theorem clip_eq {a b : ℕ} (h : 1 ≤ a ∧ a ≤ b) : clip b a = a :=
  by rw [clip,max_eq_right h.1,min_eq_right h.2]

theorem peak_pos (hp : Valid p) (e : Edge p) : 1 ≤ peak p e := by
  have h : e.val < p.peaks.length := hp.2.1.symm ▸ e.isLt
  unfold peak
  rw [List.getD_eq_getElem _ _ h]
  exact le_trans (by decide : 1 ≤ 2) (hp.2.2.1 _ (List.getElem_mem h))

theorem actions_pos (hp : Valid p) (v : Vertex p) : 0 < (actions p v).length :=
  List.length_pos_iff.mpr (hp.2.2.2.1 v).1

theorem coded_legal (hp : Valid p) (f : Stream) : Legal p (coded p f) := by
  refine ⟨fun e _ => clip_spec (peak_pos hp e) _,fun e h _ =>
    clip_spec (clip_spec (peak_pos hp e) _).1 _,fun v _ _ => ?_⟩
  exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (actions_pos hp v) (by decide))

theorem serial_mem (s : Protocol p) (i : ℕ) : serial s i ∈ symbols p :=
  mem_symbols.mpr (min_le_left _ _)

theorem serial_time (h : Legal p s) (e : Edge p) (t : ℕ) :
    (coded p (serial s)).clock e t = s.clock e t := by
  simp only [coded,serial,timeKey,ofNat_encode,branch,ite_true,e.isLt,dite_true]
  rw [min_eq_right ((h.1 e t).2.trans (peak_le _ _)),clip_eq (h.1 e t)]

theorem serial_send (h : Legal p s) (e : Edge p) (l : List ℕ) (hl : l ≠ []) :
    (coded p (serial s)).send e l = s.send e l := by
  change clip ((coded p (serial s)).clock e (l.length-1)) _ = _
  rw [serial_time h]
  simp only [serial,sendKey,ofNat_encode,branch,one_ne_zero,ite_false,ite_true,e.isLt,dite_true]
  have hs := h.2.1 e l hl
  rw [min_eq_right (hs.2.trans ((h.1 _ _).2.trans (peak_le _ _))),clip_eq hs]

theorem written_inverse (l : List (Mail p)) : (written l).map (asMail p) = l := by
  rw [written,List.map_map]
  have he : asMail p ∘ List.ofFn = (id : Mail p → Mail p) :=
    funext fun a => funext fun e => getD_ofFn _ _ e
  rw [he,List.map_id]

theorem serial_act (h : Legal p s) (v : Vertex p) (l : List (Mail p)) (hl : l ≠ []) :
    (coded p (serial s)).act v l = s.act v l := by
  simp only [coded,serial,actKey,ofNat_encode,branch,show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide,ite_false,v.isLt,dite_true,written_inverse]
  have hs := h.2.2 v l hl
  rw [min_eq_right (hs.le.trans (action_le _ _)),min_eq_right (by omega)]

theorem serial_letters (h : Legal p s) (y : ℕ → Vertex p → ℕ) (t : ℕ) :
    letters p (coded p (serial s)) y t = letters p s y t := by
  funext e
  exact serial_send h _ _ (by simp [← List.length_pos_iff])

theorem serial_commands (h : Legal p s) (y : ℕ → Vertex p → ℕ) (t : ℕ) :
    commands p (coded p (serial s)) y t = commands p s y t := by
  funext v
  simp only [commands,serial_letters h]
  exact serial_act h _ _ (by simp [← List.length_pos_iff])

theorem serial_safe (h : Legal p s) (r : ℝ) (n : ℕ) :
    SafeThrough p (coded p (serial s)) r n ↔ SafeThrough p s r n := by
  simp only [SafeThrough,serial_commands h]

end Effective

end Attainable
end
