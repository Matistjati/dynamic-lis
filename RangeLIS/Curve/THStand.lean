import RangeLIS.Curve.THLay
import RangeLIS.Curve.TKitCell
import RangeLIS.Curve.BHighLeg

/-!
# One layer of a large high cell: what it offers to T2 and T3

**Paper:** `lem:adoptions`, `lem:edges`, `lem:endpoints`.  `closeT_good` belongs to `lem:renewal-cost`.

| field of the interface | here |
|---|---|
| `Standing.trees`: "at an adoption `v` store a tree" | `Layer.TreesGood.standing` |
| `Standing.first`, `Standing.bounds`: "Restrict to pivots below or at the terminal" | `LayGood.first`, `LayGood.bounds` (the form is the same) |
| `Standing.sizes` | `LayGood.sizes` |
| the price of the trees at a birth and at an adoption, `≲ 1 + r` | `trees_price` |
| `Frame.same` for the trees | `Layer.TreesGood.older` |
| the retirement: "T3 at retirement uses static scores with the old vertices", `≲ m + r` for each layer | `stays_good` |
| `HighTerm.stay` | `StayGood.offer` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point score)

open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Curve.Little (Log Lay)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {fx : Fix} {z : Box} {tms : ℕ → ℕ} {L : Layer A} {a b : ℤ} {n N : ℕ} {PF PE : Price}

/-! ### The trees -/

/-- **The stored trees are those of T2** at every adoption date until `now`. -/
theorem Layer.TreesGood.standing (h : L.TreesGood fx z tms) {now : ℕ} (hd : ∀ i, tms i ≤ now → i ≤ L.trees.size) (γ i : ℕ) (s : Bool) (hi : tms i ≤ now) (e : Edge)
    (he : e = (L.stand fx γ).fromStart z s ∨ e = (L.stand fx γ).fromEnd z s) : (e.tree (tms i)).val = (edgeTreeT e.r₀ e.r₁ e.c₀ e.c₁ (e.w (tms i)) (e.m (tms i))).val ∧ (e.tree (tms i)).cost ≤ 2 * Log.price.1.unit fx.sd.n 0 := by
  obtain ⟨ver, T, hT⟩ := h.trees
  have k := hd i hi
  obtain ⟨p, pc⟩ := T.at_date k
  rcases he with rfl | rfl
  · have := hT i k false s
    simp only [StandLayer.fromStart, Layer.stand, val_bind, val_pure, cost_bind, cost_pure, p]
    exact ⟨this, pc⟩
  · have := hT i k true s
    simp only [StandLayer.fromEnd, Layer.stand, val_bind, val_pure, cost_bind, cost_pure, p]
    exact ⟨this, pc⟩

/-- **Every version stays**: an older tree is read in the later state as in the older one. -/
theorem Layer.TreesGood.older {L' : Layer A} (h : L.TreesGood fx z tms) (h' : L'.TreesGood fx z tms) {i : ℕ} (hi : i ≤ L.trees.size) (hi' : i ≤ L'.trees.size) (hl : L'.Like L (tms i)) (γ : ℕ) (a s : Bool) :
    ((L'.stand fx γ).tree a s (tms i)).val = ((L.stand fx γ).tree a s (tms i)).val := by
  obtain ⟨v, T, hT⟩ := h.trees
  obtain ⟨v', T', hT'⟩ := h'.trees
  have p := (T.at_date hi).1
  have p' := (T'.at_date hi').1
  simp only [Layer.stand, val_bind, val_pure, p, p']
  rw [hT i hi, hT' i hi', hl.lay]
  exact edgeOf_same z L.lay (fun x p => (hl.reads fx x p).1) (fun p j => (hl.reads fx p j).2) a s

/-- Other dates that are the same until the last version. -/
theorem Layer.TreesGood.redate (h : L.TreesGood fx z tms) {tms' : ℕ → ℕ} (hm : StrictMono tms') (he : ∀ i ≤ L.trees.size, tms' i = tms i) : L.TreesGood fx z tms' := by
  have go : ∀ {α : Type} {l : Log α}, l.size = L.trees.size → ∀ {ver}, l.Is fx.sd.n tms ver → l.Is fx.sd.n tms' ver := fun hs _ hv => by
    obtain ⟨c1, c2, F, c3, c4⟩ := hv
    exact ⟨c1, hm, F, c3, fun i hi => by rw [he i (by omega)]; exact c4 i hi⟩
  obtain ⟨⟨s1, s2⟩, ⟨v₁, o⟩, ⟨v₂, t⟩, ver, T, hT⟩ := h
  exact ⟨⟨s1, s2⟩, ⟨v₁, go s1 o⟩, ⟨v₂, go s2 t⟩, ver, go rfl T, fun i hi a s => by rw [he i hi]; exact hT i hi a s⟩

/-! ### The pivots -/

theorem LayGood.marks {l : Lay} (h : LayGood l a b z n) : RangeLIS.BelowHalf.Sel.Marks a b 0 l.last l.pt := by
  have len : l.ps.toList.length = l.ps.size := Array.length_toList
  have at_ : ∀ p : ℤ, 0 ≤ p → p ≤ l.last → ∃ k : p.toNat < l.ps.toList.length, l.pt p = l.ps.toList[p.toNat] := fun p h1 h2 => by
    unfold Lay.last at h2
    have k : p.toNat < l.ps.toList.length := by omega
    exact ⟨k, by rw [Lay.pt_list, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k, Option.getD_some]⟩
  refine ⟨fun p h1 h2 => ?_, fun p q hp hq hpq => ?_⟩
  · obtain ⟨k, e⟩ := at_ p h1 h2
    rw [e]; exact (h.inside _ (List.getElem_mem k)).1
  · obtain ⟨k, e⟩ := at_ p hp.1 hp.2
    obtain ⟨k', e'⟩ := at_ q hq.1 hq.2
    rcases hpq.eq_or_lt with rfl | c
    · exact ⟨le_rfl, le_rfl⟩
    · have := List.pairwise_iff_getElem.1 h.strict p.toNat q.toNat k k' (by omega)
      rw [e, e']; exact ⟨this.1.le, this.2.le⟩

/-- `Standing.sizes` for one layer. -/
theorem LayGood.sizes {l : Lay} (h : LayGood l a b z n) : (0 ≤ l.last + 1 ∧ l.last - 0 ≤ n ∧ l.last - 0 < 2 ^ lg n) ∧ 0 ≤ l.last := by
  have h1 := h.some; have h2 := h.few
  have e : l.last = (l.ps.size : ℤ) - 1 := rfl
  have h3 : (n : ℤ) + 2 < 2 ^ lg n := by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) (n + 2) : n + 2 < 2 ^ lg n)
  exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩

/-- **The price of the four trees**, at the birth and at an adoption, from the profiles as they are read at this date. -/
theorem trees_price (hE : EdgeTreeGood PE) (hl : LayGood L.lay fx.I.a fx.I.b z fx.sd.n) (hs : Sized fx.I.a fx.I.b z fx.sd.n N) {Z : List Point} (hZ : Pts Z fx.I.a fx.I.b z.r₁ z.c₂) {s κ : ℕ} (hr : L.LegsRead fx z s Z κ) :
    (treesT z L.lay (L.readA fx s) (L.readC fx s)).cost ≤ 4 * ((PE.unit fx.sd.n κ + 9) * (L.lay.ps.size + 1)) := by
  obtain ⟨z1, z2, z3⟩ := hs.box
  have sp := hs.span
  have sl : 1 ≤ slope fx := by unfold slope; omega
  have ls := hl.sizes
  exact treesT_cost hE hr.first hr.last (first_rising hZ.sorted hZ.keys hl.marks sl _ _) (second_rising hZ.sorted hZ.keys hl.marks sl _ _) z1 ⟨by omega, by omega, by omega⟩ hl.bounds

/-! ### T3 at both ends of the life -/

/-- `HighTerm.stay` for one solver, for legs that are those through the points `Z`. -/
theorem StayGood.offer {F : Fixed} {l : Lay} {Λ : ℤ} {Z : List Point} {κ K : ℕ} (h : StayGood F l a b z Λ Z κ n) (hK : κ ≤ K) {ht : ℤ → ℤ} {MA MC : Mat} (e : ht = l.ht) (eA : MA = legA l Z a Λ) (eC : MC = legC l Z b Λ) :
    (F.p₀ = 0 ∧ F.p₁ = l.last) ∧ F.Good ht z.r₁ z.r₂ z.c₁ z.c₂ MA MC K n := by
  subst e eA eC
  exact ⟨h.1, h.2.wider hK le_rfl⟩

/-- **The retirement**: one solver for each layer, for the points `Z` at the closing date; the price of all. -/
theorem stays_good (hF : FixedGood PF) (hs : Sized a b z n N) {Z : List Point} (hZ : Pts Z a b z.r₁ z.c₂) (hm : Z.length ≤ N) (Λ : ℤ) : ∀ E : List (Layer A), (∀ l ∈ E, LayGood l.lay a b z n) →
    let F := traverseL (fun l : Layer A => do
      let P ← mapL id l.lay.ps.toList
      fixedT a b z.r₁ z.c₂ z.r₁ z.r₂ z.c₁ z.c₂ Z P) E
    List.Forall₂ (fun l F => StayGood F l.lay a b z Λ Z (PF.unit N 0) n) E F.val ∧ F.cost ≤ (PF.unit N 0 + 2) * (E.map fun l => Z.length + l.lay.ps.size + 1).sum + 1
  | [], _ => ⟨List.Forall₂.nil, by simp only [cost_traverseL]; simp⟩
  | l :: E, h => by
    obtain ⟨i1, i2⟩ := stays_good hF hs hZ hm Λ E fun l hl => h l (List.mem_cons_of_mem _ hl)
    have g := h l List.mem_cons_self
    have o := stay_good hF hs hZ hm (l := l.lay) ⟨by rw [Array.length_toList]; exact g.some, by rw [Array.length_toList]; exact g.few, g.strict, g.inside⟩ Λ
    dsimp only at i1 i2 o ⊢
    have len : l.lay.ps.toList.length = l.lay.ps.size := Array.length_toList
    constructor
    · simp only [val_traverseL, val_bind, val_mapL, List.map_id, List.map_cons] at i1 ⊢
      exact List.Forall₂.cons o.1 i1
    · rw [cost_traverseL] at i2 ⊢
      simp only [cost_bind, cost_mapL, val_mapL, List.map_id, List.map_cons, List.sum_cons, List.length_cons, len] at i2 ⊢
      have := o.2
      nlinarith [Nat.zero_le Z.length, Nat.zero_le l.lay.ps.size]

/-- **`closeT`**: the state changes only in the solvers, and these are those of T3 for the points of the closing date. -/
theorem closeT_good (hF : FixedGood PF) {c : Cell A} (hs : Sized c.fx.I.a c.fx.I.b c.dom n N) (D : ℕ) (hZ : Pts (ptsT c D).val c.fx.I.a c.fx.I.b c.dom.r₁ c.dom.c₂) (hm : (ptsT c D).val.length ≤ N) (Λ : ℤ) (h : ∀ l ∈ c.lays, LayGood l.lay c.fx.I.a c.fx.I.b c.dom n) :
    let r := closeT D c
    r.val = { c with fin := r.val.fin } ∧ List.Forall₂ (fun l F => StayGood F l.lay c.fx.I.a c.fx.I.b c.dom Λ (ptsT c D).val (PF.unit N 0) n) c.lays r.val.fin ∧
      r.cost ≤ (ptsT c D).cost + (PF.unit N 0 + 2) * (c.lays.map fun l => (ptsT c D).val.length + l.lay.ps.size + 1).sum + 1 := by
  obtain ⟨i1, i2⟩ := stays_good hF hs hZ hm Λ c.lays h
  refine ⟨rfl, i1, ?_⟩
  simp only [closeT, cost_bind, cost_pure]
  omega

/-- A solver in a list is as good as the solver; the walk to it is paid in each call. -/
theorem foundT_good {F : Fixed} {o : Steps (Option Fixed)} {w : ℕ} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {MA MC : Mat} {κ : ℕ} (ho : o.val.getD noFixed = F) (hw : o.cost ≤ w) (h : F.Good ht x₀ x₁ z₀ z₁ MA MC κ n) :
    (foundT F o).Good ht x₀ x₁ z₀ z₁ MA MC (w + κ) n := by
  have lo : ∀ x, ((foundT F o).lo x).val = (F.lo x).val ∧ ((foundT F o).lo x).cost ≤ w + (F.lo x).cost := fun x => by
    simp only [foundT, val_bind, cost_bind, ho]; exact ⟨trivial, Nat.add_le_add_right hw _⟩
  have hi : ∀ j, ((foundT F o).hi j).val = (F.hi j).val ∧ ((foundT F o).hi j).cost ≤ w + (F.hi j).cost := fun j => by
    simp only [foundT, val_bind, cost_bind, ho]; exact ⟨trivial, Nat.add_le_add_right hw _⟩
  have ask : ∀ x j l r, ((foundT F o).ask x j l r).val = (F.ask x j l r).val ∧ ((foundT F o).ask x j l r).cost ≤ w + (F.ask x j l r).cost := fun x j l r => by
    simp only [foundT, val_bind, cost_bind, ho]; exact ⟨trivial, Nat.add_le_add_right hw _⟩
  refine ⟨h.axis, h.depth, fun x a b => ?_, fun j a b => ?_, fun x j l r a b c d e f g => ?_⟩
  · rw [(lo x).1]
    obtain ⟨u, v, k⟩ := h.lo x a b
    exact ⟨u, v, (lo x).2.trans (Nat.add_le_add_left k _)⟩
  · rw [(hi j).1]
    obtain ⟨u, v, k⟩ := h.hi j a b
    exact ⟨u, v, (hi j).2.trans (Nat.add_le_add_left k _)⟩
  · rw [(lo x).1] at e
    rw [(hi j).1] at g
    rw [(ask x j l r).1]
    obtain ⟨u, k⟩ := h.ask x j l r a b c d e f g
    exact ⟨u, (ask x j l r).2.trans (Nat.add_le_add_left k _)⟩

/-- **`HighTerm.stay`** for the cell: `s = false`: the solver of the birth, `s = true`: that of the retirement. -/
theorem stay_offer {c : Cell A} {κ : ℕ} {Λ : ℤ} {Z₀ Z₁ : List Point} {a b : ℤ} (h0 : ∀ l ∈ c.lays, StayGood l.lay.fix l.lay a b c.dom Λ Z₀ κ n) {γ : ℕ} {L : Layer A} (hL : c.lays[γ]? = some L) (s : Bool)
    (h1 : s = true → List.Forall₂ (fun l F => StayGood F l.lay a b c.dom Λ Z₁ κ n) c.lays c.fin) (C : Term) : StayGood ((kit A).stay c γ s) L.lay a b c.dom Λ (if s then Z₁ else Z₀) (c.lays.length + 1 + κ) n := by
  cases s with
  | false =>
    have := h0 L (List.mem_of_getElem? hL)
    obtain ⟨w1, w2⟩ := Little.nth_spec c.lays γ
    have o1 : (c.fixT γ false).val.getD noFixed = L.lay.fix := by
      simp only [Cell.fixT, Bool.false_eq_true, if_false, val_bind, val_pure, w1, hL, Option.map_some, Option.getD_some]
    have o2 : (c.fixT γ false).cost ≤ c.lays.length + 1 := by
      simp only [Cell.fixT, Bool.false_eq_true, if_false, cost_bind, cost_pure]; omega
    simp only [kit, hL, Option.map_some, Option.getD_some, Bool.false_eq_true, if_false]
    exact ⟨this.1, foundT_good o1 o2 this.2⟩
  | true =>
    have f := h1 rfl
    obtain ⟨k, e⟩ := List.getElem?_eq_some_iff.1 hL
    have k' : γ < c.fin.length := f.length_eq ▸ k
    have g := (List.forall₂_iff_get.1 f).2 γ k k'
    have e2 : c.fin.getD γ noFixed = c.fin[γ] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k', Option.getD_some]
    have g' : StayGood c.fin[γ] L.lay a b c.dom Λ Z₁ κ n := by simpa [e] using g
    obtain ⟨w1, w2⟩ := Little.nth_spec c.fin γ
    have o1 : (c.fixT γ true).val.getD noFixed = c.fin[γ] := by
      simp only [Cell.fixT, if_true, w1, List.getElem?_eq_getElem k', Option.getD_some]
    have o2 : (c.fixT γ true).cost ≤ c.lays.length + 1 := by
      simp only [Cell.fixT, if_true]; rw [f.length_eq]; exact w2
    simp only [kit, if_true, e2]
    exact ⟨g'.1, foundT_good o1 o2 g'.2⟩

end RangeLIS.Curve.Ind.Tall
