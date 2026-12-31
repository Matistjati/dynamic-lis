module

public import RangeLIS.BelowHalf.SizeHighTree
public import RangeLIS.BelowHalf.SizePlaced

/-!
# The size of the numbers that an installation stores

**`Near Y s`**: in the installation `s`, all coordinates of terms, dividers, points, marks and selectors are between `-Y - 2` and `Y + 2`, and the numbers of the terms are at most `6 Y ^ 3 + 1`.
**`build_near`**: `Piece.build` gives it with `Y = 2 H + 2`, at any spot with coordinates between `-H` and `H`, for any inner program, any points, inputs and words. The numbers inside the imported
indices are not in `Near`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (mid)

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {Y H : ℤ}

/-! ### Stores and tables -/

/-- The ends of a store are between `-H` and `H`; its depth is logarithmic. -/
def _root_.RangeLIS.BelowHalf.Store.Vec.In (H : ℤ) (v : Vec) : Prop := |v.lo| ≤ H ∧ |v.hi| ≤ H ∧ v.d ≤ lg (2 * H).toNat + 1

theorem vec_in {H lo hi : ℤ} (h1 : |lo| ≤ H) (h2 : |hi| ≤ H) : (Vec.start lo hi).val.In H := by
  refine ⟨h1, h2, ?_⟩
  have w := (DynLIS.CubeBlock.K3.wide_spec (hi - lo).toNat).2.2.1
  exact w.trans (Nat.add_le_add_right (DynLIS.CubeBlock.K3.lg_mono (by rw [abs_le] at *; omega)) 1)

/-- The entries of a tree. -/
def _root_.RangeLIS.BelowHalf.Store.Arr.leaves {α : Type} : Store.Arr α → List α
  | .nil => []
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves

/-- Every entry is on the way of an index with the property `p`. -/
def _root_.RangeLIS.BelowHalf.Store.Arr.Full {α : Type} : Store.Arr α → (ℤ → Prop) → ℤ → ℤ → Prop
  | .nil, _, _, _ => True
  | .leaf _, p, _, _ => ∃ i, p i
  | .node l r, p, a, b => l.Full (fun i => p i ∧ i < mid a b) a (mid a b) ∧ r.Full (fun i => p i ∧ ¬ i < mid a b) (mid a b) b

theorem _root_.RangeLIS.BelowHalf.Store.Arr.Full.look {α : Type} : ∀ {t : Store.Arr α} {p : ℤ → Prop} {a b : ℤ}, t.Full p a b → ∀ x ∈ t.leaves, ∃ i, p i ∧ (t.look i a b).val = some x
  | .nil, _, _, _, _, x, hx => absurd hx List.not_mem_nil
  | .leaf y, _, _, _, ⟨i, hi⟩, x, hx => by rw [List.mem_singleton.1 hx]; exact ⟨i, hi, rfl⟩
  | .node l r, p, a, b, h, x, hx => by
    simp only [Store.Arr.look, val_bind, val_ite]
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, ⟨h1, h2⟩, e⟩ := Store.Arr.Full.look h.1 x hx
      exact ⟨i, h1, by rw [ite_eq_left h2]; exact e⟩
    · obtain ⟨i, ⟨h1, h2⟩, e⟩ := Store.Arr.Full.look h.2 x hx
      exact ⟨i, h1, by rw [ite_eq_right h2]; exact e⟩

theorem _root_.RangeLIS.BelowHalf.Store.Arr.Full.put {α : Type} {i : ℤ} {x : α} : ∀ (d : ℕ) {t : Store.Arr α} {p : ℤ → Prop} {a b : ℤ}, t.Full p a b → p i → (Store.Arr.put i x d a b t).val.Full p a b
  | 0, _, _, _, _, _, hi => ⟨i, hi⟩
  | d + 1, t, p, a, b, h, hi => by
    have hl : t.left.Full (fun i => p i ∧ i < mid a b) a (mid a b) := by cases t <;> first | exact trivial | exact h.1
    have hr : t.right.Full (fun i => p i ∧ ¬ i < mid a b) (mid a b) b := by cases t <;> first | exact trivial | exact h.2
    simp only [Store.Arr.put, val_bind, val_ite]
    split_ifs with c
    · exact ⟨Store.Arr.Full.put d hl ⟨hi, c⟩, hr⟩
    · exact ⟨hl, Store.Arr.Full.put d hr ⟨hi, c⟩⟩

/-- The range and the depth of a table with one place for each term; and every entry can be found. -/
def _root_.RangeLIS.BelowHalf.Store.Table.Slim {α : Type} (Y : ℤ) (T : Table α) : Prop :=
  T.lo = 0 ∧ |T.hi| ≤ 6 * Y ^ 3 + 1 ∧ T.d ≤ lg (6 * Y ^ 3 + 1).toNat + 1 ∧ T.t.Full (fun _ => True) T.lo (T.hi + 1)

theorem _root_.RangeLIS.BelowHalf.Store.Table.Slim.put {α : Type} {T : Table α} (h : T.Slim Y) (i : ℤ) (x : α) : (T.put i x).val.Slim Y := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.put _ trivial⟩

theorem slim_start {α : Type} {hi : ℤ} (h : |hi| ≤ 6 * Y ^ 3 + 1) : (Table.start (α := α) 0 hi).val.Slim Y :=
  ⟨rfl, h, (DynLIS.CubeBlock.K3.wide_spec (hi - 0).toNat).2.2.1.trans (Nat.add_le_add_right (DynLIS.CubeBlock.K3.lg_mono (by have := le_abs_self hi; omega)) 1), trivial⟩

theorem fill_slim {α : Type} (f : Entry → Steps α) : ∀ (es : List Entry) (A : Table α), A.Slim Y → (fill f es A).val.Slim Y
  | [], _, h => h
  | e :: es, A, h => by simp only [fill, val_bind]; exact fill_slim f es _ (h.put _ _)

theorem fillAll_slim {α : Type} (f : Entry → Steps α) : ∀ (p : Part) (A : Table α), A.Slim Y → (fillAll f p A).val.Slim Y
  | .leaf e, A, h => by simp only [fillAll, val_bind]; exact fill_slim f [e] A h
  | .node c es L R, A, h => by simp only [fillAll, val_bind]; exact fillAll_slim f R _ (fillAll_slim f L _ (fill_slim f es A h))

/-! ### One term -/

/-- A layer: its marks and its selectors. -/
structure LayerSt.In (Y : ℤ) (L : LayerSt) : Prop where
  size : (L.ps.size : ℤ) ≤ Y
  marks : ∀ p ∈ L.ps, |p.1| ≤ Y ∧ |p.2| ≤ Y
  one : L.two.one.In (Y + 2)
  two : L.two.two.In (Y + 2)

/-- What an installation stores for one term, without the indices. -/
structure BirthNear (Y : ℤ) (B : Birth σs σl) : Prop where
  short : ∀ T, B.1 = .short T → T.In (Y + 2)
  high : ∀ Ls, B.1 = .high Ls → ∀ (k : ℕ) L, Ls.getD k none = some L → L.In Y

theorem ranks_mem : ∀ (Z : List Point) (t : Ordnode ℤ), ∀ x ∈ (DynLIS.CubeOuter.O2.ranks t Z).val, x.1 ∈ Z
  | [], _, x, h => by simp [DynLIS.CubeOuter.O2.ranks] at h
  | z :: Z, t, x, h => by
    simp only [DynLIS.CubeOuter.O2.ranks, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ranks_mem Z _ x h)

/-- The marks of a layer are points, also for points in a wrong order. -/
theorem layers_subset {B : ℕ} {ws : List ℕ} {Z : List Point} {ps : List Point} (h : ps ∈ (layersS B ws Z).val.2) : ∀ p ∈ ps, p ∈ Z := by
  simp only [layersS, val_bind, val_pure, val_lenL, val_ofPair, val_traverseL, List.mem_map] at h
  obtain ⟨w, -, rfl⟩ := h
  intro p hp
  unfold DynLIS.CubeOuter.O2.oneLayer at hp
  simp only [val_bind] at hp
  split at hp
  · rw [val_mapL, val_filterL, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact ranks_mem Z .nil x ((msort_perm _ _ _).mem_iff.1 (List.mem_of_mem_filter hx))
  · simp at hp

/-- **What is entered for one term.** -/
theorem make_near (I : Ink) (d : ℕ) {e : Entry} (hY : 1 ≤ Y) (hq : Placeable Y q e.term) (hl : (e.pts.length : ℤ) ≤ Y) (hy : ∀ p ∈ e.pts, |p.1| ≤ Y ∧ |p.2| ≤ Y) :
    BirthNear Y (make K q I d e).val := by
  simp only [make, val_bind, val_ite]
  split_ifs
  · simp only [val_bind, val_pure]
    refine ⟨fun T h => by simp at h, fun Ls hL k L h => ?_⟩
    obtain rfl : _ = Ls := by injection hL
    have h := each_some h
    simp only [buildSel] at h
    split at h
    · simp at h
    · rename_i p l hp
      simp only [val_bind, val_pure, val_toArrayL, Option.some.injEq] at h
      subst h
      have mem : p :: l ∈ (layersS q.B q.ws e.pts).val.2 := by
        rw [Array.getD_eq_getD_getElem?] at hp
        simp only [val_toArrayL, List.getElem?_toArray] at hp
        cases h' : (layersS q.B q.ws e.pts).val.2[k]? with
        | none => rw [h'] at hp; simp at hp
        | some ps => rw [h'] at hp; obtain rfl : ps = p :: l := hp; exact List.mem_of_getElem? h'
      have len := layer_length q.B q.ws e.pts _ mem
      have size : ((p :: l).toArray.size : ℤ) ≤ Y := by rw [List.size_toArray]; omega
      have marks : ∀ x ∈ (p :: l).toArray, |x.1| ≤ Y ∧ |x.2| ≤ Y := fun x hx => hy x (layers_subset mem x (by simpa using hx))
      obtain ⟨a, b⟩ := legs_in (K := K) (I := I) hq _ k (Z := e.pts) (fun z hz => (hy z hz).2) hY size fun x hx => (marks x hx).2
      exact ⟨size, marks, a, b⟩
  · simp only [val_bind, val_pure]
    refine ⟨fun T h => ?_, fun Ls h => by simp at h⟩
    obtain rfl : _ = T := by injection h
    exact short_in hq _ fun z hz => (hy z hz).2

/-! ### The installation -/

/-- **All numbers of an installation**, without the indices. -/
structure Near (Y : ℤ) (s : Inst σs σl) : Prop where
  pos : 1 ≤ Y
  tab : s.birth.Slim Y
  birth : ∀ (id : ℤ) B, (s.birth.get id).val = some B → BirthNear Y B
  term : ∀ e ∈ s.p.entries, e.term.In Y
  pts : ∀ e ∈ s.p.entries, ∀ p ∈ e.pts, |p.1| ≤ Y ∧ |p.2| ≤ Y
  num : ∀ e ∈ s.p.entries, (e.id : ℤ) ≤ 6 * Y ^ 3 + 1
  divs : ∀ c ∈ s.p.divs, |c| ≤ Y

/-- **`Near` at any spot** with coordinates between `-H` and `H`. -/
theorem build_near {H : ℕ} (K : Inner σs σl) (q : Spot) (I : Ink) {Z : List Point} (ha : |q.a| ≤ H) (hb : |q.b| ≤ H) (hz : ∀ z ∈ Z, |z.1| ≤ 2 * H + 2 ∧ |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1)
    (h0 : |q.n0| ≤ 2 * H + 2) (h1 : |q.n1| ≤ 2 * H + 2) : Near (2 * H + 2) (Piece.build K q I Z).val.1 := by
  have a := abs_le.1 ha; have b := abs_le.1 hb
  obtain ⟨-, num, p⟩ := part_size (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega) fun z h => (hz z h).2
  have dv := part_divs (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega)
  have cnt : (((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℕ) : ℤ) ≤ 6 * (2 * H + 2) ^ 3 + 1 := by
    generalize (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 = N at num
    have f : (q.b - q.a).toNat + 1 ≤ 2 * H + 2 := by omega
    have l : Z.length ≤ 2 * H + 2 := by omega
    have u : N ≤ 6 * (2 * H + 2) ^ 3 + 1 := by
      calc N ≤ 0 + 1 + 6 * ((q.b - q.a).toNat + 1) * Z.length ^ 2 := num
        _ ≤ 0 + 1 + 6 * (2 * H + 2) * (2 * H + 2) ^ 2 := by gcongr
        _ = _ := by ring
    exact_mod_cast u
  have t : ∀ e ∈ (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1.entries, e.term.In (2 * H + 2) := fun e he => by
    obtain ⟨a, b, c, d⟩ := (p e he).1
    exact ⟨a.trans (by omega), b.trans (by omega), c.trans (by omega), d.trans (by omega)⟩
  have pt : ∀ e ∈ (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1.entries, ∀ x ∈ e.pts, |x.1| ≤ 2 * (H : ℤ) + 2 ∧ |x.2| ≤ 2 * (H : ℤ) + 2 := fun e he x hx => by
    obtain ⟨a, b⟩ := hz x ((p e he).2.1.subset hx); exact ⟨a, b.trans (by omega)⟩
  refine ⟨by omega, ?_, fun id B hB => ?_, t, pt, fun e he => ?_, fun c hc => (dv c hc).trans (by omega)⟩
  · exact fillAll_slim (make K q I q.ws.length) (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1
      (Table.start 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val (slim_start (by rw [abs_of_nonneg (by positivity)]; exact cnt))
  · have hB : ((fillAll (make K q I q.ws.length) (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1
        (Table.start 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val).val.get id).val = some B := hB
    rcases fillAll_from _ _ _ _ _ hB with ⟨e, he, rfl⟩ | h
    · obtain ⟨a, b, c, d⟩ := t e he
      exact make_near I _ (by omega) ⟨h0, h1, a, b, c, d⟩ (by have := (p e he).2.1.length_le; omega) (pt e he)
    · simp [Table.start, Table.get, Arr.look] at h
  · have := (p e he).2.2.2; omega

end RangeLIS.BelowHalf.Piece
