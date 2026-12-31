import RangeLIS.Curve.KPickEvent
import RangeLIS.Curve.PCellHitOk

/-!
# D4, a high cell at a date without an event of its span

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| "costs per real event": other dates cost nothing and change nothing | **`restOk : RestOk B`** |
| a group sees one date more | `Kid.Is.rest`: `Kid.Is.wait` |
| a flank, a layer, their bills | `Flank.Good.rest`, `Flank.Bill.rest`, `Layer.Good.rest`, `Layer.Bill.rest` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.PaperText.Below (bits evsAt Ev)
open RangeLIS.Curve.Net (Role)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan κ D : ℕ} {I : Place} {q : Plot} {F : Flank A} {L : Layer A} {T : ℕ → ℕ}

/-- The groups of a flank have no event either. -/
theorem Flank.own_none (F : Flank A) (hv : F.J.own W D (D + 1) = []) {r : Role} (h1 : F.J.a ≤ r.x) (h2 : r.y ≤ F.J.b) : (F.spot r).own W D (D + 1) = [] :=
  List.length_eq_zero_iff.1 (Nat.le_zero.1 ((Place.own_le (C := F.spot r) (I := F.J) ⟨rfl, ⟨h1, h2⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩).trans (by rw [hv]; exact le_rfl)))

section
variable (h1 : D + 1 ≤ W.es.length) (hv : F.J.own W D (D + 1) = [])
include h1 hv

/-- One group, one date later. -/
theorem Kid.Is.rest {r : Role} {K : Kid A} {s : Script A} (h : K.Is Z W p k κ₀ F T D r s) (a : F.J.a ≤ r.x) (b : r.y ≤ F.J.b) :
    K.Is Z W p k κ₀ F T (D + 1) r { s with now := D + 1 } ∧ ({ s with now := D + 1 } : Script A).spent W.seed = s.spent W.seed :=
  h.wait ⟨rfl, rfl⟩ rfl rfl h1 (F.own_none hv a b)

theorem Flank.Good.rest (h : F.Good Z W p k κ₀ B fan T D) (due : ∀ i, T i ≤ D + 1 ↔ i ≤ F.log.size) : F.Good Z W p k κ₀ B fan T (D + 1) := by
  obtain ⟨G, g1, g2, g3⟩ := h.kids
  have h0 := h.place.2.1
  refine { h with place := ⟨h.place.1, h0.trans (Nat.le_add_right D 1), h1⟩, dates := ⟨h.dates.1, due⟩, evs := ?_, kids := ⟨G, g1, g2, fun r hr => ⟨(g3 r hr).1, (g3 r hr).2.1, fun hq => ?_⟩⟩ }
  · rw [Place.dated_succ _ h0, hv, List.map_nil, List.append_nil]; exact h.evs
  · obtain ⟨K, s, a, b⟩ := (g3 r hr).2.2 hq
    have i := (Pass.Nest.Ok.role h.tree r hr).1
    exact ⟨K, _, a, (b.rest h1 hv i.1 i.2.2).1⟩

theorem Flank.Bill.rest {X : ℕ} (h : F.Bill Z W p k κ₀ T D X) (g : F.Good Z W p k κ₀ B fan T D) : F.Bill Z W p k κ₀ T (D + 1) X := by
  obtain ⟨s, ⟨G, g1, g2⟩, rfl⟩ := h
  refine ⟨fun r => { s r with now := D + 1 }, ⟨G, g1, fun r hr hq => ?_⟩, ?_⟩
  · obtain ⟨K, a, b⟩ := g2 r hr hq
    have i := (Pass.Nest.Ok.role g.tree r hr).1
    exact ⟨K, a, (b.rest h1 hv i.1 i.2.2).1⟩
  · exact congrArg List.sum (List.map_congr_left fun r _ => (Script.later_spent (r := s r) (D + 1)).symm)

end

/-- The flanks of a layer have the events of the span. -/
theorem Layer.Good.none_ {N : Num} {v : ℕ} (hs : Site W I N q v) (h : L.Good Z W p k κ₀ B κ I q T D) (hv : (home I q).own W D (D + 1) = []) (two : Bool) : (L.side two).J.own W D (D + 1) = [] := by
  cases two
  · have e : L.one.J = (home I q).turn W := by rw [h.linked.one.1, hs.fix]; rfl
    show L.one.J.own W D (D + 1) = []
    rw [e, own_turned, hv]; rfl
  · have e : L.two.J = home I q := by rw [h.linked.two.1, hs.fix]; rfl
    show L.two.J.own W D (D + 1) = []
    rw [e, hv]

section
variable {N : Num} {v : ℕ} (hs : Site W I N q v) (h1 : D + 1 ≤ W.es.length) (hv : (home I q).own W D (D + 1) = []) (h : L.Good Z W p k κ₀ B κ I q T D)
include hs h1 hv h

theorem Layer.Good.rest (due : Due T (D + 1) L.two.log.size) : L.Good Z W p k κ₀ B κ I q T (D + 1) := by
  have s : ∀ two, (L.side two).log.size = L.two.log.size := fun two => by cases two; exacts [h.size, rfl]
  exact { h with legs := fun two => ⟨(h.legs two).1.rest h1 (h.none_ hs hv two) (by rw [s]; exact due), (h.legs two).2⟩ }

theorem Layer.Bill.rest {X : ℕ} (b : L.Bill Z W p k κ₀ T D X) : L.Bill Z W p k κ₀ T (D + 1) X := by
  obtain ⟨x, y, a, c, e⟩ := b
  exact ⟨x, y, a.rest h1 (h.none_ hs hv false) (h.legs false).1, c.rest h1 (h.none_ hs hv true) (h.legs true).1, e⟩

end

/-- **`RestOk`.** -/
theorem restOk (B : ℕ) : RestOk B := by
  obtain ⟨e₀, f₀⟩ := list_mild
  refine ⟨e₀, fun x hx => ⟨7, fun p st k κ₀ K K₁ K' A Z W I q now E c D X hD hv he G hX => ?_⟩⟩
  have hW := E.truth.1
  have hs := E.site
  have hn := hv.trans hs.dates.2.2
  have hV := env_bins E le_rfl
  have pts : Little.Log.price₂.1.unit W.n 0 + 3 * (2 * DynLIS.CubeOuter.lg (12 * W.n) + 2) + 1 ≤ small W x := by
    have := f₀ W.n 1 le_rfl
    rw [Nat.one_pow, Nat.mul_one] at this
    exact this.trans (Nat.pow_le_pow_right (by have := Logs.seven_le_bits W.n; omega) hx)
  obtain ⟨u, rfl⟩ : ∃ u, D = u + 1 := ⟨D - 1, by omega⟩
  rw [Nat.add_sub_cancel] at he G hX
  have hu : q.D ≤ u := by omega
  have loc : (home I q).loc W (u + 1) = (home I q).loc W u := by rw [Place.loc_add (I := home I q) hu (Nat.le_add_right u 1), he]; rfl
  have shelf : Shelved W I q c.pts (u + 1) := by
    obtain ⟨day, ver, a, b, d⟩ := G.shelf
    exact ⟨day, ver, a, b.trans loc.symm, d⟩
  refine ⟨⟨G.same, fun L hL => by rw [loc]; exact G.clock L hL, G.lays, fun L hL => ?_, fun t h1 h2 => ?_, shelf, by rw [loc]; exact G.turned⟩, ?_⟩
  · have g := G.each L hL
    obtain ⟨m1, m2⟩ := layer_dates g
    obtain ⟨c1, c2⟩ := G.clock L hL
    exact g.rest hs hn he (due_not hD hn m1 m2 (by rw [loc, c1, Nat.add_mul, Nat.one_mul]; omega))
  · obtain ⟨a, b⟩ := Shelved.points hW hs hV hv shelf h1 h2
    exact ⟨a, b.trans (Nat.mul_le_mul_right _ pts)⟩
  · obtain ⟨y, y1, rfl⟩ := hX
    refine ⟨y, ?_, rfl⟩
    obtain ⟨l1, l2⟩ := List.forall₂_iff_get.1 y1
    exact List.forall₂_iff_get.2 ⟨l1, fun i i1 i2 => (l2 i i1 i2).rest hs hn he (G.each _ (List.get_mem _ _))⟩

end RangeLIS.Curve.Ind.Tall
