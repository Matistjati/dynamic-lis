import RangeLIS.Curve.ASee

/-!
# The invariant of the logs (`Inv`)

**Paper:** `lem:regions`, `def:group`.

`Live`: the points `Q s` of the group after `s` of its `N` events, and the events `v s` with their dates; no word about the file.  `LogOf`: one generation with its log; `Inv`: the state after `m` events.  A generation in use has the present points of its span and its count, a closed one has its index.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Piece (Turns)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.PaperText.Below (Ev)

/-- **A group alone**: `n` bounds the sides of its box and the number of its points. -/
structure Live (n N : ℕ) (fx : Fix) (Q : ℕ → List Point) (v : ℕ → ℕ × Ev) : Prop where
  slab : fx.I.a ≤ fx.I.b ∧ fx.I.b - fx.I.a ≤ n
  labels : (0 ≤ fx.I.d ∧ fx.I.d ≤ fx.I.e) ∧ fx.I.e - fx.I.d ≤ n ∧ fx.I.e < 2 ^ fx.b
  pts : ∀ s ≤ N, Pts (Q s) fx.I.a fx.I.b fx.I.d fx.I.e ∧ (Q s).length ≤ n
  turn : ∀ s < N, Turns (v s).2.ins (v s).2.c (Q s) (Q (s + 1)) ∧ (fx.I.a < (v s).2.c.1 ∧ (v s).2.c.1 ≤ fx.I.b) ∧ fx.I.d < (v s).2.c.2 ∧ (v s).2.c.2 ≤ fx.I.e

/-- The records after `s` events. -/
def recOf (Q : ℕ → List Point) (v : ℕ → ℕ × Ev) (s : ℕ) : Finset ℤ := ((Q 0).map Prod.snd).toFinset ∪ ((List.range s).map fun i => (v i).2.c.2).toFinset

/-- The heights of the events; the bottom label at `0`. -/
def yOf (d : ℤ) (v : ℕ → ℕ × Ev) (m : ℕ) : ℤ := if m = 0 then d else (v (m - 1)).2.c.2

/-- A history with these events and nothing else: only for `History.count`. -/
def bare (d : ℤ) (v : ℕ → ℕ × Ev) : History := ⟨d, d, yOf d v, fun _ => [], fun _ _ _ => 0⟩

def cnt (d : ℤ) (v : ℕ → ℕ × Ev) (b : Box) (u t : ℕ) : ℕ := (bare d v).count b u t

variable {n N : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev}

theorem yOf_succ (d : ℤ) (v : ℕ → ℕ × Ev) (m : ℕ) : yOf d v (m + 1) = (v m).2.c.2 := by simp [yOf]

theorem cnt_self (d : ℤ) (b : Box) (u : ℕ) : cnt d v b u u = 0 := History.count_self (bare d v) b u

theorem cnt_succ (d : ℤ) (b : Box) {u t : ℕ} (h : u ≤ t) : cnt d v b u (t + 1) = cnt d v b u t + if b.Sees (v t).2.c.2 then 1 else 0 := by
  have := History.count_succ (bare d v) b h
  unfold cnt; rw [this]; show _ + (if b.Sees (yOf d v (t + 1)) then 1 else 0) = _; rw [yOf_succ]

theorem cnt_mono (d : ℤ) (b : Box) {u s t : ℕ} (h : u ≤ s) (h' : s ≤ t) : cnt d v b u s ≤ cnt d v b u t := by
  induction t, h' using Nat.le_induction with
  | base => exact le_rfl
  | succ t h' ih => rw [cnt_succ d b (h.trans h')]; exact ih.trans (Nat.le_add_right _ _)

theorem rec_succ (s : ℕ) : recOf Q v (s + 1) = insert (v s).2.c.2 (recOf Q v s) := by
  unfold recOf
  rw [List.range_succ, List.map_append, List.toFinset_append]
  ext z; simp only [List.map_cons, List.map_nil, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_singleton]; tauto

theorem rec_mono {s t : ℕ} (h : s ≤ t) : recOf Q v s ⊆ recOf Q v t := by
  induction t, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ t h ih => rw [rec_succ]; exact ih.trans (Finset.subset_insert _ _)

theorem held_mono {R R' : Finset ℤ} (h : R ⊆ R') (b : Box) : held R b ≤ held R' b := Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- "At most one new record arises at an incident event." -/
theorem held_cnt (d : ℤ) (b : Box) {u t : ℕ} (h : u ≤ t) : held (recOf Q v t) b ≤ held (recOf Q v u) b + cnt d v b u t := by
  induction t, h using Nat.le_induction with
  | base => rw [cnt_self]; exact le_rfl
  | succ t h ih =>
    rw [cnt_succ d b h, rec_succ]
    have : held (insert (v t).2.c.2 (recOf Q v t)) b ≤ held (recOf Q v t) b + if b.Sees (v t).2.c.2 then 1 else 0 := by
      unfold held; rw [Finset.filter_insert]
      split_ifs
      · exact Finset.card_insert_le _ _
      · exact le_rfl
    omega

/-- "Current points are a subset of the records by height." -/
theorem Live.hold (L : Live n N fx Q v) : ∀ s ≤ N, ∀ z ∈ Q s, z.2 ∈ recOf Q v s
  | 0, _, z, hz => Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hz))
  | s + 1, h, z, hz => by
    rw [rec_succ]
    have t := (L.turn s h).1
    unfold Turns at t
    split_ifs at t with c
    · by_cases e : z = (v s).2.c
      · rw [e]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (L.hold s (by omega) z ?_)
        rw [t.2]; exact (List.mem_erase_of_ne e).2 hz
    · refine Finset.mem_insert_of_mem (L.hold s (by omega) z ?_)
      rw [t.2] at hz; exact List.mem_of_mem_erase hz

theorem Live.few (L : Live n N fx Q v) {s : ℕ} (h : s ≤ N) (b : Box) : (ptsOf b (Q s)).length ≤ held (recOf Q v s) b := by
  have nd : ((ptsOf b (Q s)).map Prod.snd).Nodup := (L.pts s h).1.keys.sublist (List.filter_sublist.map _)
  rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup nd]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
  obtain ⟨h1, h2⟩ := mem_ptsOf.1 hz
  exact Finset.mem_filter.2 ⟨L.hold s h z h1, h2⟩

theorem Live.span (L : Live n N fx Q v) {s : ℕ} (h : s ≤ N) (b : Box) : Pts (ptsOf b (Q s)) fx.I.a fx.I.b b.r₁ b.c₂ where
  sorted := ptsOf_sorted (L.pts s h).1.sorted
  keys := (L.pts s h).1.keys.sublist (List.filter_sublist.map _)
  inside c hc := ⟨((L.pts s h).1.inside c (mem_ptsOf.1 hc).1).1, (mem_ptsOf.1 hc).2⟩

/-! ### The state -/

/-- What does not change in the log of a generation. -/
structure LogOf (S Qs K : ℕ) (fx : Fix) (Q : ℕ → List Point) (v : ℕ → ℕ × Ev) (m i : ℕ) (r : GenLog) : Prop where
  name : r.g.name = i
  dom : r.g.dom.Proper ∧ r.g.dom.Within (tri fx.I.d fx.I.e)
  birth : r.g.birth ≤ m
  cut : r.g.Cut K
  quota : r.quota = if r.g.dom.Small then Qs else held (recOf Q v r.g.birth) r.g.dom / S
  size : if r.g.dom.Small then held (recOf Q v r.g.birth) r.g.dom ≤ S ^ 2 else S ^ 2 < held (recOf Q v r.g.birth) r.g.dom
  base : r.base = (triangleT (ptsOf r.g.dom (Q r.g.birth)) fx.I.b r.g.dom.r₁ r.g.dom.c₂).val.2
  tabs : r.terms = r.g.terms.toArray ∧ r.hits = (Stab.fillT fx.b hitsOf r.g.terms 0 .nil).val ∧ r.exits = (Stab.fillT fx.b exitsOf r.g.terms 0 .nil).val

/-- In use after `m` events: the count, and the points of the span. -/
structure Alive (n : ℕ) (fx : Fix) (Q : ℕ → List Point) (v : ℕ → ℕ × Ev) (m : ℕ) (r : GenLog) : Prop where
  stop : r.stop = none
  index : r.index = none
  seen : r.seen = cnt fx.I.d v r.g.dom r.g.birth m
  shelf : ∃ k ≤ held (recOf Q v r.g.birth) r.g.dom + r.seen, r.shelf.Is n fx.I.a fx.I.b (ptsOf r.g.dom (Q m)) k

/-- Closed at the event `w`. -/
structure Dead (fx : Fix) (Q : ℕ → List Point) (v : ℕ → ℕ × Ev) (m w : ℕ) (r : GenLog) : Prop where
  stop : r.stop = some w
  dates : r.g.birth < w ∧ w ≤ m
  sees : r.g.dom.Sees (yOf fx.I.d v w)
  before : cnt fx.I.d v r.g.dom r.g.birth (w - 1) < r.quota
  after : r.quota ≤ cnt fx.I.d v r.g.dom r.g.birth w
  index : r.index = some (changeT r.g.dom.r₁ r.g.dom.c₂ (triangleT (ptsOf r.g.dom (Q w)) fx.I.b r.g.dom.r₁ r.g.dom.c₂).val.2 r.base).val

def boxAt (st : LogSt) (i : ℕ) : Box := (genOf st.gens i).dom

/-- The generations in use after `s` events. -/
def LogSt.V (st : LogSt) (s : ℕ) : List Gen := (st.tree s).list.map (genOf st.gens)

/-- **The logs after `m` events.** -/
structure Inv (n S Qs K : ℕ) (fx : Fix) (Q : ℕ → List Point) (v : ℕ → ℕ × Ev) (m : ℕ) (st : LogSt) : Prop where
  fix : st.fx = fx ∧ st.Qs = Qs ∧ st.wait = []
  ys : st.ys = ((List.range (m + 1)).map (yOf fx.I.d v)).toArray
  dates : st.dates = ((List.range m).map fun i => ((v i).1 : ℤ)).toArray
  trees : st.trees.size = m + 1
  recs : st.recs.Ok fx.b 0 (recOf Q v m)
  logs : ∀ i r, st.gens[i]? = some r → LogOf S Qs K fx Q v m i r ∧ ((Alive n fx Q v m r ∧ r.seen < r.quota ∧ ∀ s ≤ m, i ∈ (st.tree s).list ↔ r.g.birth ≤ s) ∨
    ∃ w, Dead fx Q v m w r ∧ ∀ s ≤ m, i ∈ (st.tree s).list ↔ r.g.birth ≤ s ∧ s < w)
  fits : ∀ s ≤ m, (st.tree s).Fits (boxAt st) fx.I.d fx.I.e ∧ (st.tree s).list.Nodup ∧ ∀ i ∈ (st.tree s).list, i < st.gens.size
  turn : ∀ s < m, Event (yOf fx.I.d v (s + 1)) (s + 1) (st.V s) (st.V (s + 1))

end RangeLIS.Curve.Ind.Logs
