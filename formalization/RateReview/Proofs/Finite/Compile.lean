module

public import RateReview.Proofs.Finite.Network

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Automata
open Effective


theorem tabulate {α : Type} [Finite α] {key : α → ℕ} (h : Function.Injective key)
    (f : α → ℕ) : ∃ l : List ℕ, ∀ a, l.getD (key a) 0 = f a := by
  obtain ⟨N,hN⟩ := (finite_range key).bddAbove
  refine ⟨initial (Function.extend key f (fun _ => 0)) (N+1),fun a => ?_⟩
  rw [getD_initial (Nat.lt_succ_of_le (hN (mem_range_self a))),h.extend_apply]

theorem compile {n d : ℕ} (hd : n ≤ d) (q : Fin n) {α : Type} [Finite α]
    {enc : α → ℕ} (he : Function.Injective enc)
    (δ : Fin n → α → Fin n) (out : Fin n → ℕ) :
    ∃ c : Machine, seed d c = q.val ∧
      (∀ i : Fin n, ∀ a : α, transition d (c,i.val,enc a) = (δ i a).val) ∧
      ∀ i : Fin n, readout c i.val = out i := by
  let key := fun z : Fin n × α => Nat.pair z.1.val (enc z.2)
  have hk : Function.Injective key := by
    intro u v h
    obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp h
    exact Prod.ext (Fin.ext h₁) (he h₂)
  obtain ⟨t,ht⟩ := tabulate hk fun z => (δ z.1 z.2).val
  obtain ⟨l,hl⟩ := tabulate Fin.val_injective out
  have hmin (i : Fin n) : min d i.val = i.val := min_eq_right (i.isLt.le.trans hd)
  refine ⟨(q.val,t,l),hmin _,fun i a => ?_,hl⟩
  exact (congrArg (min d) (ht (i,a))).trans (hmin _)

theorem compile_clock {f : ℕ → ℕ} (h : ClockMachine f) :
    ∀ᶠ d in atTop, ∃ c, ∀ t, emit d (c,t) = f t := by
  obtain ⟨n,q,δ,out,h⟩ := h
  filter_upwards [eventually_ge_atTop n] with d hd
  have hinj : Function.Injective (fun _ : Unit => (0 : ℕ)) := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨c,hq,hδ,hr⟩ := compile hd q hinj (fun i _ => δ i) out
  refine ⟨c,fun t => ?_⟩
  let a (t : ℕ) : Fin n := Nat.rec q (fun _ b => δ b) t
  have ht : tick d (c,t) = (a t).val := by
    induction t with
    | zero => exact hq
    | succ t ih => rw [tick_succ,ih]; exact hδ _ ()
  rw [emit,h,ht,hr]

theorem compile_device {α : Type} {u : α → α} {enc : α → ℕ} {f : List α → ℕ}
    (hu : (range u).Finite) (he : Function.Injective enc) (h : Device u f) :
    ∀ᶠ d in atTop, ∃ c, ∀ l, drive d (c,(l.map u).map enc) = f l := by
  obtain ⟨n,q,δ,out,h⟩ := h
  filter_upwards [eventually_ge_atTop n] with d hd
  let := hu.fintype
  have hinj : Function.Injective (fun a : range u => enc a.val) :=
    he.comp Subtype.val_injective
  obtain ⟨c,hq,hδ,hr⟩ := compile hd q hinj (fun i a => δ i a.val) out
  refine ⟨c,fun l => ?_⟩
  have ht : walk d (c,(l.map u).map enc) = ((l.map u).foldl δ q).val := by
    induction l using List.reverseRecOn with
    | nil => exact hq
    | append_singleton l a ih =>
      simp only [List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,
        List.foldl_nil,walk_snoc,ih]
      exact hδ _ ⟨u a,mem_range_self a⟩
  rw [drive,h,ht,hr]

variable {p : Plant} {s : Protocol p}

structure Simulates (D : Devices) (s : Protocol p) : Prop where
  time : ∀ e t, (protocol p D).clock e t = s.clock e t
  send : ∀ e l, l ≠ [] → (protocol p D).send e l = s.send e l
  act : ∀ v l, l ≠ [] → (protocol p D).act v l = s.act v l

theorem complete (hp : Valid p) (hs : FiniteState s) (hl : Legal p s) :
    ∃ D, Simulates D s := by
  have hc := eventually_all.mpr (fun e => compile_clock (hs.1 e))
  have hb := eventually_all.mpr (fun e =>
    compile_device (finite_cleanReading hp e) Function.injective_id (hs.2.1 e))
  have ha := eventually_all.mpr (fun v =>
    compile_device (finite_cleanMail p)
      (show Function.Injective (encodeMail p) from
        Encodable.encode_injective.comp List.ofFn_injective) (hs.2.2 v))
  obtain ⟨d,hc,hb,ha⟩ := (hc.and (hb.and ha)).exists
  choose c hc using hc
  choose b hb using hb
  choose a ha using ha
  let D : Devices := (d,List.ofFn c,List.ofFn b,List.ofFn a)
  have ht (e : Edge p) (t : ℕ) : (protocol p D).clock e t = s.clock e t := by
    rw [clock_eq,show clock D e.val = c e from getD_ofFn _ _ e,hc,clip_eq (hl.1 _ _)]
  refine ⟨D,ht,?_,?_⟩
  · intro e l hn
    have he := hb e l
    rw [List.map_id] at he
    rw [send_eq,ht,show sender D e.val = b e from getD_ofFn _ _ e,he,clip_eq (hl.2.1 _ _ hn)]
  · intro v l hn
    rw [act_eq,show control D v.val = a v from getD_ofFn _ _ v,ha]
    exact min_eq_right (Nat.le_sub_one_of_lt (hl.2.2 v l hn))

variable {D : Devices}

theorem Simulates.letters (h : Simulates D s) (y : ℕ → Vertex p → ℕ) (t : ℕ) :
    Attainable.letters p (protocol p D) y t = Attainable.letters p s y t :=
  funext fun _ => h.send _ _ (by simp [← List.length_pos_iff])

theorem Simulates.commands (h : Simulates D s) (y : ℕ → Vertex p → ℕ) (t : ℕ) :
    Attainable.commands p (protocol p D) y t = Attainable.commands p s y t := by
  funext v
  simp only [Attainable.commands,h.letters]
  exact h.act _ _ (by simp [← List.length_pos_iff])

theorem Simulates.safe (h : Simulates D s) (hp : Valid p) {r : ℝ} (hs : SafeAt p s r) :
    SafeAt p (protocol p D) r := by
  refine ⟨legal p D hp,?_⟩
  simpa only [SafeThrough,h.commands] using hs.2

theorem Simulates.cost (h : Simulates D s) (e : Edge p) :
    Attainable.cost (protocol p D) e = Attainable.cost s e := by
  funext t
  rw [Attainable.cost,Attainable.cost,h.time]

end Automata

end Attainable
end
