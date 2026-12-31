module

public import RangeLIS.CubeBlock.SizeNums

/-!
# The numbers of a short or a leg index: larger bounds, and the stores

* `Nums.whole_mono`, `Nums.face_mono` and the same for all parts: the list of `SizeNums.lean` may be read with larger bounds.
* `Nums.empty_cells`, `Nums.add_cells`: a new store of weighted cells is empty, and one addition of `v` raises the bound for the sums by `|v|`, at any cell. `Nums.cells_of`: after `k` additions of 1 or -1 it is `k`.
* `Nums.const_map`, `Nums.set_map`: a function on intervals keeps only values that were given to it.
* `K3.first_near`, `K3.last_near`: where a binary search ends, for any test and also for an empty range.

`Wide B n`: the depth and the half width of a store for the coordinates `-n … n` are at most `B`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps

theorem K3.first_near (p : ℤ → Steps Bool) (lo hi : ℤ) : min lo (hi + 1) ≤ (K3.first lo hi p).val ∧ (K3.first lo hi p).val ≤ hi + 1 := by
  by_cases h : lo ≤ hi + 1
  · have := K3.first_range p h; omega
  · rw [K3.first_empty p (by omega)]; omega

theorem K3.last_near (p : ℤ → Steps Bool) (lo hi : ℤ) : min lo (hi + 1) - 1 ≤ (K3.last lo hi p).val ∧ (K3.last lo hi p).val ≤ hi := by
  have := K3.first_near (fun i => do let b ← p i; return !b) lo hi
  simp only [K3.last, val_bind, val_pure]; omega

namespace Nums

variable {A A' B B' : ℤ}

/-! ### Larger bounds -/

section mono

variable (hB : B ≤ B')
include hB

theorem pt_mono {p : Point} (h : pt B p) : pt B' p := ⟨h.1.trans hB, h.2.trans hB⟩

theorem seg_mono : ∀ {t : K3.Seg}, seg B t → seg B' t
  | .leaf _, h => h.trans hB
  | .node _ _, ⟨l, r⟩ => ⟨seg_mono l, seg_mono r⟩

theorem segMap_mono : ∀ {m : SegMap}, segMap B m → segMap B' m
  | ⟨_, _, _⟩, ⟨a, b, c⟩ => ⟨a.trans hB, b.trans hB, seg_mono hB c⟩

theorem ref_mono {r : K4.Ref} (h : ref B r) : ref B' r := ⟨fun t e => (h.1 t e).trans hB, h.2.trans hB⟩

theorem score_mono : ∀ {c : K4.Cell}, score B c → score B' c
  | ⟨_, _, _⟩, ⟨a, b, c⟩ => ⟨a.trans hB, ref_mono hB b, ref_mono hB c⟩

theorem halves_mono : ∀ {t : K4.Halves}, halves B t → halves B' t
  | .nil, _ => trivial
  | .node .., ⟨a, b, c, d⟩ => ⟨a.trans hB, fun x hx => score_mono hB (b x hx), halves_mono c, halves_mono d⟩

theorem vertex_mono : ∀ {s : K4.Spot}, vertex B s → vertex B' s
  | ⟨_, _, _, _⟩, ⟨a, b, c, d⟩ => ⟨a.trans hB, b.trans hB, c.trans hB, d.trans hB⟩

theorem snap_mono : ∀ {s : K4.Snap}, snap B s → snap B' s
  | ⟨_, _, _, _⟩, ⟨a, b, c, d, e, f⟩ => ⟨a.trans hB, fun p hp => pt_mono hB (b p hp), fun s hs => vertex_mono hB (c s hs), halves_mono hB d, e.trans hB, f.trans hB⟩

theorem cut_mono {a : Array Point} (h : cut B a) : cut B' a := ⟨h.1.trans hB, fun v hv => pt_mono hB (h.2 v hv)⟩

theorem node_mono : ∀ {t : K5.Node SegMap}, node B t → node B' t
  | .flat, _ => trivial
  | .fork .., ⟨a, b, c⟩ => ⟨segMap_mono hB a, node_mono b, node_mono c⟩

theorem sel_mono : ∀ {s : K5.Sel SegMap}, sel B s → sel B' s
  | ⟨⟨_, _, _, _⟩, _⟩, ⟨a, b, c, d, e⟩ => ⟨a.trans hB, b.trans hB, c.trans hB, cut_mono hB d, node_mono hB e⟩

theorem frame_mono : ∀ {F : K9.Frame}, frame B F → frame B' F
  | ⟨_, _, _⟩, ⟨a, b, c⟩ => ⟨a.trans hB, b.trans hB, c.trans hB⟩

theorem eye_mono {p : ℤ → Run ℤ} : eye B p → eye B' p
  | .inl h => .inl h
  | .inr (.inl ⟨F, a, b⟩) => .inr (.inl ⟨F, frame_mono hB a, b⟩)
  | .inr (.inr ⟨X, Y, a, x, y, v, e⟩) => .inr (.inr ⟨X, Y, a, x.trans hB, y.trans hB, cut_mono hB v, e⟩)

theorem env_mono : ∀ {e : K8.Env K4.Snap}, env B e → env B' e
  | ⟨_, _, _, _, _⟩, ⟨a, b, c, d, e⟩ => ⟨a.trans hB, b.trans hB, c.trans hB, fun p hp => pt_mono hB (d p hp), snap_mono hB e⟩

end mono

theorem tr_mono {α : Type} {f g : α → Prop} (h : ∀ x, f x → g x) : ∀ {t : K3.Tr α}, tr f t → tr g t
  | .nil, _ => trivial
  | .node .., ⟨a, b, c⟩ => ⟨h _ a, tr_mono h b, tr_mono h c⟩

section mono

variable (hB : B ≤ B') (hA : A ≤ A')
include hB hA

theorem cellSum_mono : ∀ {d : CellSum}, cellSum B A d → cellSum B' A' d
  | ⟨_, _, _⟩, ⟨a, b, c, d⟩ => ⟨a.trans hB, b.trans hB, tr_mono (fun _ hu => tr_mono (fun _ hx => hx.trans hA) hu) c, d⟩

theorem kers_mono : ∀ {k : K6.Kers CellSum}, kers B A k → kers B' A' k
  | ⟨_, _, _, _⟩, ⟨a, b, c, d⟩ => ⟨cellSum_mono hB hA a, cellSum_mono hB hA b, cellSum_mono hB hA c, cellSum_mono hB hA d⟩

theorem kerTree_mono : ∀ {t : K6.Tree CellSum}, kerTree B A t → kerTree B' A' t
  | .nil, _ => trivial
  | .node .., ⟨a, b, c⟩ => ⟨kers_mono hB hA a, kerTree_mono b, kerTree_mono c⟩

theorem strip_mono : ∀ {s : K6.Strip CellSum}, strip B A s → strip B' A' s
  | ⟨_, _, _, _, _, _⟩, ⟨a, b, c, d, e, f⟩ => ⟨a.trans hB, b.trans hB, c.trans hB, eye_mono hB d, eye_mono hB e, kerTree_mono hB hA f⟩

theorem stage_mono : ∀ {g : StageS}, stage B A g → stage B' A' g
  | ⟨_, _, _, _, _⟩, ⟨a, b, c, d, e⟩ => ⟨cut_mono hB a, cut_mono hB b, strip_mono hB hA c, sel_mono hB d, cellSum_mono hB hA e⟩

theorem leg_mono : ∀ {L : LegS}, leg B A L → leg B' A' L
  | ⟨_, _, _, _, _, _⟩, ⟨a, b, c, d, e, f⟩ =>
    ⟨env_mono hB a, cellSum_mono hB hA b, cut_mono hB c, strip_mono hB hA d, fun g hg => stage_mono hB hA (e g hg), cellSum_mono hB hA f⟩

theorem face_mono : ∀ {s : K9.Face LegS}, face B A s → face B' A' s
  | ⟨_, _, _⟩, ⟨a, b, c⟩ => ⟨cut_mono hB a, leg_mono hB hA b, leg_mono hB hA c⟩

theorem whole_mono : ∀ {s : K9.Whole (K6.Strip CellSum)}, whole B A s → whole B' A' s
  | ⟨_, _⟩, ⟨a, b⟩ => ⟨fun x e => (a x e).trans hB, strip_mono hB hA b⟩

end mono

/-! ### The stores -/

/-- Depth and half width of a store for the coordinates `-n … n`. -/
def Wide (B : ℤ) (n : ℕ) : Prop := ((K3.wide n).val.1 : ℤ) ≤ B ∧ |(K3.wide n).val.2| ≤ B

theorem Wide.mono (hB : B ≤ B') {n : ℕ} (h : Wide B n) : Wide B' n := ⟨h.1.trans hB, h.2.trans hB⟩

theorem wide_of {n : ℕ} (h : 2 * (n : ℤ) + 3 ≤ B) : Wide B n := by
  have a := K3.wide_spec n
  have b := (K3.wide_aux n).2.2.1
  have c : lg n ≤ n + 2 := by have := Nat.log_lt_self 2 (x := n + 2) (by omega); unfold lg; omega
  exact ⟨by omega, by rw [abs_of_nonneg (by omega)]; omega⟩

theorem tr_all {α : Type} {f : α → Prop} : ∀ {t : K3.Tr α}, tr f t ↔ t.All f
  | .nil => Iff.rfl
  | .node _ _ _ => and_congr Iff.rfl (and_congr tr_all tr_all)

theorem cells_iff {d : CellSum} : cellSum B A d ↔ (d.k : ℤ) ≤ B ∧ |d.w| ≤ B ∧ d.Fits A := by
  have e : ∀ {t : K3.Tr (K3.Tr ℤ)}, tr (tr fun x => |x| ≤ A) t ↔ t.All fun u => u.All fun x => |x| ≤ A := fun {t} =>
    ⟨fun h => tr_all.1 (tr_mono (fun _ hu => tr_all.1 hu) h), fun h => tr_mono (fun _ hu => tr_all.2 hu) (tr_all.2 h)⟩
  obtain ⟨k, w, t⟩ := d
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr e (and_congr tr_all Iff.rfl)))

theorem empty_cells {n : ℕ} (h : Wide B n) : cellSum B A (CellSum.empty n).val := ⟨h.1, h.2, trivial, trivial, Nat.zero_le _⟩

/-- **One addition**, at any cell. -/
theorem add_cells {d : CellSum} (hA : 0 ≤ A) (h : cellSum B A d) (e c v : ℤ) : cellSum B (A + |v|) (d.add e c v).val := by
  obtain ⟨h1, h2, h3⟩ := cells_iff.1 h
  exact cells_iff.2 ⟨h1, h2, CellSum.add_size hA h3 e c v⟩

theorem cells_of {n k : ℕ} {d : CellSum} (h : Wide B n) (a : CellSum.Adds n k d) : cellSum B k d := by
  induction a with
  | empty => exact empty_cells h
  | @add k d e c v hv _ ih => exact cellSum_mono le_rfl (by push_cast; omega) (add_cells (Nat.cast_nonneg k) ih e c v)

theorem const_map {n : ℕ} {v : ℤ} (h : Wide B n) (hv : |v| ≤ B) : segMap B (SegMap.const n v).val := ⟨h.1, h.2, hv⟩

/-- **A new value on an interval.** -/
theorem set_map {m : SegMap} (h : segMap B m) (lo hi : ℤ) {v : ℤ} (hv : |v| ≤ B) : segMap B (m.set lo hi v).val := by
  obtain ⟨k, w, t⟩ := m
  exact ⟨h.1, h.2.1, K3.paint_size lo hi v hv (seg B) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) _ _ _ _ h.2.2⟩

end Nums

end DynLIS.CubeBlock
