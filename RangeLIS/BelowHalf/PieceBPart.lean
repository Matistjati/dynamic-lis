module

public import RangeLIS.BelowHalf.PieceBWhole

/-!
# Part 7, the names: what the installation gives

`Scene`: the installation of a piece, and one of its names. From it:

* `Scene.lies`, `takes`: every term lies in the piece. `Scene.same`: entries with one number are the same.
* `Scene.near_sub`, **`Scene.near_has`**: on the path to the height `y` there are only terms of the partition, and all with `y` in their span. `near_few`, `near_cost`: they are
  few. `Scene.pair`: every pair has its one term.
* `tables_le`: the size of the table of a name is polynomial in `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

/-- An installation, and a name. -/
structure Scene (K : Inner σs σl) (A : Setup) (κ : ℕ) (s : Inst σs σl) (i : ℤ) : Prop where
  good : A.Good
  le : A.κ ≤ κ
  laid : Laidout K A κ s
  i0 : A.q.n0 ≤ i
  i1 : i ≤ A.q.n1

/-- How many terms are on one path. -/
def nearC (n : ℕ) : ℕ := (400 * (lg n + 1)) ^ 2 * lg n + lg n + 1

/-- The size of the tables. -/
def tabN (q : Spot) : ℕ := (perNode q.B q.n + 1) * (lg q.n * q.n) + 1

theorem lg_le (n : ℕ) : lg n ≤ n + 2 := K3.lg_le_of_lt (Nat.lt_two_pow_self)

theorem tables_le {q : Spot} (hB : q.B ≤ 400) : tabN q ≤ 7680006 * q.n ^ 4 + 1 := by
  unfold tabN perNode
  rcases Nat.eq_zero_or_pos q.n with h | h
  · simp [h]
  · have l := lg_le q.n
    have a : lg q.n + 1 ≤ 4 * q.n := by omega
    have b : lg q.n ≤ 3 * q.n := by omega
    have c : (q.B * (lg q.n + 1)) ^ 2 ≤ (400 * (4 * q.n)) ^ 2 := by gcongr
    have d : 1 ≤ q.n ^ 2 := Nat.one_le_pow _ _ h
    have e : (q.B * (lg q.n + 1)) ^ 2 + 1 + 1 ≤ 2560002 * q.n ^ 2 := by
      have : (400 * (4 * q.n)) ^ 2 = 2560000 * q.n ^ 2 := by ring
      omega
    calc _ ≤ 2560002 * q.n ^ 2 * (3 * q.n * q.n) + 1 := by gcongr
      _ = _ := by ring

theorem perNode_le {q : Spot} (hB : q.B ≤ 400) : perNode q.B q.n * lg q.n + 1 ≤ nearC q.n := by
  unfold perNode nearC
  have : (q.B * (lg q.n + 1)) ^ 2 * lg q.n ≤ (400 * (lg q.n + 1)) ^ 2 * lg q.n := by gcongr
  have e : ((q.B * (lg q.n + 1)) ^ 2 + 1) * lg q.n = (q.B * (lg q.n + 1)) ^ 2 * lg q.n + lg q.n := by ring
  omega

theorem near_sub (y : ℤ) : ∀ (p : Part), ∀ e ∈ (nearS y p).val, e ∈ p.entries
  | .leaf _, e, h => by simpa [nearS, Part.entries] using h
  | .node c es L R, e, h => by
    rw [(nearS_node ..).1, List.mem_append] at h
    simp only [Part.entries, List.mem_append]
    rcases h with h | h
    · exact Or.inl h
    · split_ifs at h
      · exact Or.inr (Or.inl (near_sub y L e h))
      · exact Or.inr (Or.inr (near_sub y R e h))

theorem band_self {q : Spot} {Z : List Point} (h : q.Holds Z) : band Z q.a q.b = Z :=
  List.filter_eq_self.2 fun z hz => decide_eq_true (h.inside z hz).2

namespace Scene

variable {K : Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} (H : Scene K A κ s i)
include H

theorem isPart : IsPart A.Z₀ A.q.x₀ A.q.x₁ A.q.B A.q.T A.q.T (perNode A.q.B A.q.n) A.q.a A.q.b s.p := by
  have g := H.good.spot
  have h := H.good.holds
  have := partS_spec (x₀ := A.q.x₀) (x₁ := A.q.x₁) (P := A.q.T) g.bins.1 g.scale.1 h.sorted g.cols.1 (fun z hz => (h.inside z hz).1) h.size ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0
    g.heights.2.1 (Nat.lt_succ_self _)
  rw [band_self h] at this
  rw [H.laid.part]
  exact this

theorem lies {e : Entry} (he : e ∈ s.p.entries) : Lies A.q e.term := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (H.isPart.entry e he).bounds
  exact ⟨h2, h5, h3, h6, h1, h4⟩

theorem takes {e : Entry} (he : e ∈ s.p.entries) : A.q.Takes e.term := by
  have h := H.lies he
  have g := H.good.spot.heights
  exact ⟨g.1.trans h.low, h.sites, h.start, h.ends, h.right, h.top.trans g.2.2⟩

theorem layers_length {e : Entry} (he : e ∈ s.p.entries) : (A.layers e).length = A.q.ws.length := by
  have : Sorted e.pts := by rw [(H.isPart.entry e he).pts]; exact sorted_band H.good.holds.sorted _ _
  have h := (layersS_spec (B := A.q.B) this A.q.ws).2
  rw [Setup.layers, h, List.length_map]

/-- The number names the entry. -/
theorem same {e e' : Entry} (he : e ∈ s.p.entries) (he' : e' ∈ s.p.entries) (h : e.id = e'.id) : e = e' := by
  have : (s.p.entries.map Entry.id).Nodup := by
    have h := (next_eq A.q.B A.q.T A.q.T ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0 A.Z₀).1
    rw [H.laid.part, Spot.part, h]; exact List.nodup_range'
  exact List.inj_on_of_nodup_map this he he' h

theorem sured {Z : List Point} (hc : Covered A.q A.Z₀ Z) {e : Entry} (he : e ∈ s.p.entries) : Sured A.q e.term Z (A.layers e) :=
  hc e (by rw [← H.laid.part]; exact he)

theorem fit : A.q.b - A.q.a < 2 ^ lg A.q.n := by
  have g := H.good.spot.heights
  have : ((A.q.n : ℤ)) < ((2 ^ lg A.q.n : ℕ) : ℤ) := by exact_mod_cast (Nat.le_add_right _ 2).trans_lt (K3.lt_two_pow_lg A.q.n)
  push_cast at this
  omega

theorem near_few (y : ℤ) : (nearS y s.p).val.length ≤ nearC A.q.n :=
  (H.isPart.near_cost y _ H.fit).1.trans (perNode_le H.good.spot.bins.2)

theorem near_cost (y : ℤ) : (nearS y s.p).cost ≤ 3 * nearC A.q.n := by
  have h := (H.isPart.near_cost y _ H.fit).2
  have h1 := perNode_le H.good.spot.bins.2
  have h2 : (perNode A.q.B A.q.n + 2) * lg A.q.n = perNode A.q.B A.q.n * lg A.q.n + 2 * lg A.q.n := by ring
  have h3 : lg A.q.n ≤ nearC A.q.n := by unfold nearC; omega
  omega

theorem near_has {y : ℤ} {e : Entry} (he : e ∈ s.p.entries) (h1 : e.term.l ≤ y) (h2 : y ≤ e.term.w) : e ∈ (nearS y s.p).val := by
  have h := H.isPart.near y (fun e => decide (e.term.l ≤ y ∧ y ≤ e.term.w)) fun e h => of_decide_eq_true h
  have : e ∈ s.p.entries.filter fun e => decide (e.term.l ≤ y ∧ y ≤ e.term.w) := List.mem_filter.2 ⟨he, decide_eq_true ⟨h1, h2⟩⟩
  rw [← h] at this
  exact List.mem_of_mem_filter this

theorem pair {z x : ℤ} (h1 : A.q.a ≤ z) (h2 : z ≤ x) (h3 : x ≤ A.q.b) : ∃ e ∈ s.p.entries, e.term.Has z x := by
  obtain ⟨e, he, h⟩ := H.isPart.locate z x h1 h2 h3
  have : e ∈ s.p.entries.filter fun e => decide (e.term.Has z x) := by rw [h]; exact List.mem_singleton_self _
  exact ⟨e, he, of_decide_eq_true (List.mem_filter.1 this).2⟩

theorem table : s.birth.lo ≤ s.birth.hi ∧ s.birth.hi - s.birth.lo ≤ tabN A.q := H.laid.size

theorem low : A.q.a ≤ A.W.lo i ∧ A.W.lo i ≤ A.q.b := H.good.inputs.range i H.i0 H.i1

end Scene

end RangeLIS.BelowHalf.Piece
