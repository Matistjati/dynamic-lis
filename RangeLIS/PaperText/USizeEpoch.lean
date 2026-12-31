import RangeLIS.PaperText.USizeSpec

/-!
# The sizes of the stored numbers in one epoch, from those of the three kinds of terms

As the library's `SizeEpoch.lean`; new is that the points of the grid are known (`Z`), and with them the present points of each term, since `TermSized` speaks of them.

* `Keeps`: the conditions `Tl`, `Tm`, `Th` of the three kinds, for given parameters.  `TermNow Z e k s`: the state `s` of the term `e` after at most `k` events in its span, where the points of the grid are now `Z`.
* `termNow_new`, `termNow_push`, `termNow_off`: a birth, an event in the span, and an event outside of it, which changes neither the state nor the points of the term.
* **`EpochAt`**: the partition and all terms.  **`epochAt_new`**, **`epochAt_push`**.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf WaveLIS
open RangeLIS.BelowHalf.Frame (Env TermOps OnGrid PartSize joinT epochOps editAll Tri part_new id_lt listS_spec)
open RangeLIS.BelowHalf.Piece (band_out band_off)

variable {leaf low high : TermOps} {env : Env}

/-- **The conditions of the three kinds**, for the parameters `env`. -/
structure Keeps (leaf low high : TermOps) (env : Env) (Tl : Entry → List Point → ℕ → leaf.State → Prop) (Tm : Entry → List Point → ℕ → low.State → Prop) (Th : Entry → List Point → ℕ → high.State → Prop) : Prop where
  leaf : SizeInv leaf env .leaf Tl
  low : SizeInv low env .low Tm
  high : SizeInv high env .high Th

variable {Tl : Entry → List Point → ℕ → leaf.State → Prop} {Tm : Entry → List Point → ℕ → low.State → Prop} {Th : Entry → List Point → ℕ → high.State → Prop}

variable (Tl Tm Th) in
/-- **A term now**: the grid has the points `Z`, and at most `k` events were in the span. -/
def TermNow (Z : List Point) (e : Entry) (k : ℕ) : (joinT leaf low high).State → Prop
  | .leaf x => e.term.kind = .leaf ∧ ∃ j ≤ k, Tl e (band Z e.term.l e.term.w) j x
  | .low x => e.term.kind = .low ∧ ∃ j ≤ k, Tm e (band Z e.term.l e.term.w) j x
  | .high x => e.term.kind = .high ∧ ∃ j ≤ k, Th e (band Z e.term.l e.term.w) j x

/-! ### Points -/

theorem Moves.sorted {up : Bool} {z : Point} {Z Z' : List Point} (h : Moves up z Z Z') : (up = true → Z = Z'.erase z) ∧ (up = false → Z' = Z.erase z) := by
  unfold Moves at h
  constructor <;> rintro rfl <;> simpa using h.2

/-- An event in the span is an event of the points of the span. -/
theorem Moves.band {up : Bool} {z : Point} {Z Z' : List Point} (h : Moves up z Z Z') (s : Sorted Z) (s' : Sorted Z') {l w : ℤ} (see : l < z.2 ∧ z.2 ≤ w) : Moves up z (band Z l w) (band Z' l w) := by
  unfold Moves at *
  cases up with
  | true =>
    simp only [if_true] at h ⊢
    exact ⟨mem_band.2 ⟨h.1, see⟩, by rw [h.2]; exact band_out s' z l w⟩
  | false =>
    simp only [Bool.false_eq_true, if_false] at h ⊢
    exact ⟨mem_band.2 ⟨h.1, see⟩, by rw [h.2]; exact band_out s z l w⟩

/-- An event outside of the span. -/
theorem Moves.off {up : Bool} {z : Point} {Z Z' : List Point} (h : Moves up z Z Z') (s : Sorted Z) (s' : Sorted Z') {l w : ℤ} (see : ¬ (l < z.2 ∧ z.2 ≤ w)) : BelowHalf.band Z' l w = BelowHalf.band Z l w := by
  unfold Moves at h
  cases up with
  | true => simp only [if_true] at h; rw [h.2]; exact (band_off s' see).symm
  | false => simp only [Bool.false_eq_true, if_false] at h; rw [h.2]; exact band_off s see

/-! ### Terms -/

theorem termNow_new (H : Keeps leaf low high env Tl Tm Th) {Z : List Point} {e : Entry} (he : Birth env e) (hp : e.pts = band Z e.term.l e.term.w) : TermNow Tl Tm Th Z e 0 ((joinT leaf low high).build env e).val := by
  cases k : e.term.kind with
  | leaf =>
    have q : ((joinT leaf low high).build env e).val = .leaf (leaf.build env e).val := by simp only [joinT, k]; rfl
    rw [q]; exact ⟨k, 0, le_rfl, hp ▸ H.leaf.new e he k⟩
  | low =>
    have q : ((joinT leaf low high).build env e).val = .low (low.build env e).val := by simp only [joinT, k]; rfl
    rw [q]; exact ⟨k, 0, le_rfl, hp ▸ H.low.new e he k⟩
  | high =>
    have q : ((joinT leaf low high).build env e).val = .high (high.build env e).val := by simp only [joinT, k]; rfl
    rw [q]; exact ⟨k, 0, le_rfl, hp ▸ H.high.new e he k⟩

/-- An event of the grid, with all that a term is told. -/
structure Event (env : Env) (Z Z' : List Point) (z : Point) (up : Bool) : Prop where
  before : Tidy env Z
  after : Tidy env Z'
  on : OnGrid env z
  even : 2 ∣ z.1 ∧ 2 ∣ z.2
  move : Moves up z Z Z'

theorem termNow_push (H : Keeps leaf low high env Tl Tm Th) {Z Z' : List Point} {z : Point} {up : Bool} (E : Event env Z Z' z up) {e : Entry} (he : Birth env e) {k : ℕ} (hk : k + 1 ≤ env.E) (see : e.term.Sees z.2) :
    ∀ {s : (joinT leaf low high).State}, TermNow Tl Tm Th Z e k s → TermNow Tl Tm Th Z' e (k + 1) ((joinT leaf low high).edit env s z up).val := by
  have b := E.before.band e.term.l e.term.w; have b' := E.after.band e.term.l e.term.w
  have m := E.move.band E.before.sorted E.after.sorted see
  have s1 : ∀ p ∈ band Z e.term.l e.term.w, e.term.Sees p.2 := fun p hp => (mem_band.1 hp).2
  have s2 : ∀ p ∈ band Z' e.term.l e.term.w, e.term.Sees p.2 := fun p hp => (mem_band.1 hp).2
  intro s h
  match s, h with
  | .leaf x, ⟨c, j, a, h⟩ => exact ⟨c, j + 1, by omega, H.leaf.push e _ _ j x z up he c (by omega) E.on E.even.1 E.even.2 see b b' s1 s2 m h⟩
  | .low x, ⟨c, j, a, h⟩ => exact ⟨c, j + 1, by omega, H.low.push e _ _ j x z up he c (by omega) E.on E.even.1 E.even.2 see b b' s1 s2 m h⟩
  | .high x, ⟨c, j, a, h⟩ => exact ⟨c, j + 1, by omega, H.high.push e _ _ j x z up he c (by omega) E.on E.even.1 E.even.2 see b b' s1 s2 m h⟩

theorem termNow_off {Z Z' : List Point} {z : Point} {up : Bool} (E : Event env Z Z' z up) {e : Entry} {k : ℕ} (see : ¬ e.term.Sees z.2) : ∀ {s : (joinT leaf low high).State}, TermNow Tl Tm Th Z e k s → TermNow Tl Tm Th Z' e (k + 1) s := by
  have m := E.move.off E.before.sorted E.after.sorted see
  intro s h
  match s, h with
  | .leaf x, ⟨c, j, a, h⟩ => exact ⟨c, j, by omega, m.symm ▸ h⟩
  | .low x, ⟨c, j, a, h⟩ => exact ⟨c, j, by omega, m.symm ▸ h⟩
  | .high x, ⟨c, j, a, h⟩ => exact ⟨c, j, by omega, m.symm ▸ h⟩

/-! ### The epoch -/

variable (env Tl Tm Th) in
/-- **An epoch after `k` events**, when the grid has the points `Z`. -/
structure EpochAt (Z : List Point) (k : ℕ) (G : (epochQ leaf low high).State) : Prop where
  part : PartSize env G.part
  born : ∀ e ∈ G.part.entries, Birth env e
  size : G.terms.size = G.part.entries.length
  terms : ∀ e ∈ G.part.entries, ∃ s, G.terms.getD e.id none = some s ∧ TermNow Tl Tm Th Z e k s

/-- The entry with the number `i`. -/
theorem nth_id {es : List Entry} (h : es.map Entry.id = List.range' 0 es.length) {i : ℕ} (hi : i < es.length) : es[i].id = i := by
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at this
  rw [List.getElem?_range' hi] at this
  simpa using this

/-- Every state in the array belongs to an entry. -/
theorem EpochAt.all {Z : List Point} {k : ℕ} {G : (epochQ leaf low high).State} (h : EpochAt env Tl Tm Th Z k G) {i : ℕ} {s : (joinT leaf low high).State} (hs : G.terms.getD i none = some s) : ∃ e ∈ G.part.entries, TermNow Tl Tm Th Z e k s := by
  have hi : i < G.part.entries.length := by
    rw [← h.size]; by_contra c
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hs
    simp at hs
  obtain ⟨s', a, b⟩ := h.terms _ (List.getElem_mem hi)
  rw [nth_id h.part.nums hi, hs] at a
  obtain rfl := Option.some.inj a
  exact ⟨_, List.getElem_mem hi, b⟩

theorem epochAt_new (H : Keeps leaf low high env Tl Tm Th) (hB : 2 ≤ env.B) (hS : 0 < env.S) {Z : List Point} (t : Tidy env Z) : EpochAt env Tl Tm Th Z 0 ((epochQ leaf low high).opn env Z).val := by
  have p := part_new hB hS t.sorted t.grid t.few
  have full : band Z 0 (2 * env.n) = Z := List.filter_eq_self.2 fun z hz => decide_eq_true (t.grid z hz).2
  have sp := partS_spec (B := env.B) (S := env.S) (P := env.P) hB hS t.sorted (x₀ := 0) (x₁ := env.X) (by positivity) (fun z hz => (t.grid z hz).1) t.few (2 * env.n + 1) 0 (2 * env.n) 0 (by positivity) (by omega)
  rw [full] at sp
  have l := (listS_spec (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1 []).1
  rw [List.append_nil] at l
  simp only [epochQ, epochOps, val_bind, val_pure, val_traverseL, val_toArrayL, l]
  generalize (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1 = q at p sp
  have ok := sp.entry
  have born : ∀ e ∈ q.entries, Birth env e := fun e he => ⟨Z, t, ok e he⟩
  refine ⟨p, born, by simp, fun e he => ⟨_, ?_, termNow_new H (born e he) (ok e he).pts⟩⟩
  obtain ⟨i, hi, e1⟩ := List.getElem_of_mem he
  have e2 : e.id = i := by rw [← e1]; exact nth_id p.nums hi
  rw [e2, Array.getD_eq_getD_getElem?]
  simp [hi, e1]

theorem editAllAt (H : Keeps leaf low high env Tl Tm Th) {Z Z' : List Point} {z : Point} {up : Bool} (E : Event env Z Z' z up) {k : ℕ} (hk : k + 1 ≤ env.E) : ∀ (es : List Entry) (A : Array (Option (joinT leaf low high).State)),
    (es.map Entry.id).Nodup → (∀ e ∈ es, e.id < A.size ∧ Birth env e ∧ e.term.Sees z.2 ∧ ∃ s, A.getD e.id none = some s ∧ TermNow Tl Tm Th Z e k s) →
      let r := (editAll (joinT leaf low high) env z up es A).val
      r.size = A.size ∧ (∀ e ∈ es, ∃ s, r.getD e.id none = some s ∧ TermNow Tl Tm Th Z' e (k + 1) s) ∧ ∀ i, i ∉ es.map Entry.id → r.getD i none = A.getD i none
  | [], A, _, _ => ⟨rfl, by simp, fun _ _ => rfl⟩
  | e :: es, A, nd, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    obtain ⟨i1, on, see, s, s1, s2⟩ := h e (by simp)
    have away : ∀ e' ∈ es, e'.id ≠ e.id := fun e' h h' => n1 (h' ▸ List.mem_map_of_mem h)
    set y := ((joinT leaf low high).edit env s z up).val with hy
    have other : ∀ i, i ≠ e.id → (A.setIfInBounds e.id (some y)).getD i none = A.getD i none := fun i hi => by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_neg (Ne.symm hi)]
    have same : (A.setIfInBounds e.id (some y)).getD e.id none = some y := by simp [Array.getD_eq_getD_getElem?, i1]
    obtain ⟨h1, h2, h3⟩ := editAllAt H E hk es (A.setIfInBounds e.id (some y)) n2 fun e' h' => by
      obtain ⟨j1, j2, j3, s', j4, j5⟩ := h e' (by simp [h'])
      exact ⟨by simpa using j1, j2, j3, s', by rw [other _ (away e' h')]; exact j4, j5⟩
    rw [editAll, s1]
    simp only [val_bind, val_writeA]
    refine ⟨h1.trans (by simp), fun e' h' => ?_, fun i hi => ?_⟩
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact ⟨y, (h3 _ n1).trans same, termNow_push H E on hk see s2⟩
      · exact h2 e' h'
    · simp only [List.map_cons, List.mem_cons, not_or] at hi
      exact (h3 i hi.2).trans (other i hi.1)

theorem epochAt_push (H : Keeps leaf low high env Tl Tm Th) {Z Z' : List Point} {z : Point} {up : Bool} (E : Event env Z Z' z up) {k : ℕ} (hk : k + 1 ≤ env.E) {G : (epochQ leaf low high).State} (h : EpochAt env Tl Tm Th Z k G) :
    EpochAt env Tl Tm Th Z' (k + 1) ((epochQ leaf low high).push env G z up).val := by
  obtain ⟨Z₀, Q, sp⟩ := h.part.shape
  have i := (incidentS_spec sp z.2 (Account.heights_lt env.n)).1
  obtain ⟨nd, lt⟩ := id_lt h.part.nums
  have sub : ∀ e, e ∈ (incidentS z.2 G.part).val ↔ e ∈ G.part.entries ∧ e.term.Sees z.2 := fun e => by rw [i, List.mem_filter, decide_eq_true_iff]
  obtain ⟨a, b, c⟩ := editAllAt H E hk (incidentS z.2 G.part).val G.terms (by rw [i]; exact nd.sublist (List.filter_sublist.map _)) fun e he =>
    ⟨by rw [h.size]; exact lt e ((sub e).1 he).1, h.born e ((sub e).1 he).1, ((sub e).1 he).2, h.terms e ((sub e).1 he).1⟩
  refine ⟨h.part, h.born, a.trans h.size, fun e he => ?_⟩
  by_cases m : e ∈ (incidentS z.2 G.part).val
  · exact b e m
  · obtain ⟨s, s1, s2⟩ := h.terms e he
    refine ⟨s, (c _ fun h' => ?_).trans s1, termNow_off E (fun see => m ((sub e).2 ⟨he, see⟩)) s2⟩
    obtain ⟨e', m', e1⟩ := List.mem_map.1 h'
    exact m (List.inj_on_of_nodup_map nd ((sub e').1 m').1 he e1 ▸ m')

end RangeLIS.PaperText.Below.Trade
