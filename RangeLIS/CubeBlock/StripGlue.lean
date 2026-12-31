module

public import RangeLIS.CubeBlock.StripEdge

/-!
# Cells of one point, more labels, and the product of two kernels by `ant`

`HasCells L P Q Z cs`: `cs` is the kernel from `P` to `Q` on the rows with a label in `L`. For one point it is read off the entries
(`oneCells_spec`). Labels of points outside the two cuts are added by `ids` (`HasCells.more`). Then two kernels on the same labels are composed:
`glue` sorts them into the views of `ant`, and `K1.ant_view` says what comes out (`glue_spec`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS

variable {X Y : ℤ} {P C Q : ℤ → ℤ} {κ n : ℕ} {z : Point} {p q : Eye} {Z U V : Grid} {L : Finset (Bool × ℤ)} {x y : Cells}

def HasCells (X Y : ℤ) (L : Finset (Bool × ℤ)) (P Q : ℤ → ℤ) (Z : Grid) (cs : Cells) : Prop :=
  cs.Nodup ∧ ∀ e c, (e, c) ∈ cs ↔ K1.Cell X Y L P Q Z e c

/-! ### One point -/

theorem score_one (z u v : Point) : score [z] u v = if u.1 < z.1 ∧ u.2 < z.2 ∧ z.1 ≤ v.1 ∧ z.2 ≤ v.2 then 1 else 0 := by
  unfold score
  split_ifs with h
  · rw [List.filter_cons_of_pos (by unfold WaveLIS.interior; exact decide_eq_true h)]
    exact congrArg Nat.cast (le_antisymm (DynLIS.lis_le_length _) (DynLIS.le_lis (List.Sublist.refl _) (List.pairwise_singleton _ z.2)))
  · rw [List.filter_cons_of_neg (by unfold WaveLIS.interior; rw [decide_eq_true_eq]; exact h)]
    rfl

theorem between_self (h : ∀ w ∈ Z, Past P w ∧ ¬ Past Q w) : between P Q Z = Z := by
  unfold between
  exact List.filter_eq_self.2 fun w hw => decide_eq_true (h w hw)

theorem oneE_spec (hp : Reads P p κ) (hq : Reads Q q κ) (hz : Past P z ∧ ¬ Past Q z) (s t : ℤ) : Sees (oneE p q z) (mat P Q [z]) (2 * κ) s t := by
  have a := hp s; have b := hq t
  refine ⟨?_, by simp only [oneE, cost_bind, cost_pure]; have := a.2; have := b.2; omega⟩
  have e : between P Q [z] = [z] := between_self fun w hw => by rw [List.mem_singleton.1 hw]; exact hz
  simp only [oneE, val_bind, val_pure, a.1, b.1]
  rw [mat, e, ext, score_one]
  simp only [vertex, Prod.le_def]
  split_ifs <;> first | rfl | omega

theorem oneCells_spec (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PQ : Under X Y P Q) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hp : Reads P p κ)
    (hq : Reads Q q κ) (hZ : InGrid X Y [z]) (hz : Past P z ∧ ¬ Past Q z) : HasCells X Y (labels [z]) P Q [z] (oneCells X Y p q z).val ∧
      (oneCells X Y p q z).val.length = 2 ∧ (oneCells X Y p q z).cost ≤ 2 * (cEdge n κ + (lg n + 1) * (2 * (2 * κ) + 1)) := by
  have bz := hZ.box z (by simp)
  obtain ⟨a1, a2, a3⟩ := edgeX_spec hP hX hY hn hp bz.1 bz.2.1
  obtain ⟨c1, c2, c3⟩ := edgeY_spec hP hX hY hn hp bz.2.2.1 bz.2.2.2
  have u := unitStmt X Y P Q [z] hZ hP hQ PQ
  obtain ⟨σ, hσ⟩ := exists_col u.1 u.2.1
  have see := oneE_spec (z := z) hp hq hz
  have v : ∀ e, IsE X Y e → (strand (oneE p q z) (-X) Y e).val = σ e ∧ (strand (oneE p q z) (-X) Y e).cost ≤ (lg n + 1) * (2 * (2 * κ) + 1) :=
    fun e he => ⟨strand_val hσ le_rfl le_rfl he (hσ.inE e he).1 (hσ.inE e he).2 fun t _ _ => ⟨see _ _, see _ _⟩,
      strand_cost (by omega) (by omega) fun t _ _ => ⟨see _ _, see _ _⟩⟩
  simp only [oneCells, val_bind, val_pure, cost_bind, cost_pure]
  generalize (edgeX X Y p z.1).val = e at *
  generalize (edgeY X Y p z.2).val = e' at *
  have v1 := v e a1; have v2 := v e' c1
  rw [v1.1, v2.1]
  refine ⟨⟨?_, fun i j => ?_⟩, rfl, by omega⟩
  · refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
    rw [List.mem_singleton, Prod.mk.injEq]
    rintro ⟨g, -⟩
    rw [g, c2] at a2; simp at a2
  · unfold K1.Cell
    rw [List.mem_cons, List.mem_singleton, mem_labels_cons]
    simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨a1, hσ.inE _ a1, Or.inl (Or.inl a2), (hσ.raw_iff a1 (hσ.inE _ a1)).2 rfl⟩
      · exact ⟨c1, hσ.inE _ c1, Or.inl (Or.inr c2), (hσ.raw_iff c1 (hσ.inE _ c1)).2 rfl⟩
    · rintro ⟨g1, g2, (g3 | g3) | g3, g4⟩
      · have := label_inj hP g1 a1 (g3.trans a2.symm); subst this
        exact Or.inl ⟨rfl, hσ.eq_of_raw g1 g2 g4⟩
      · have := label_inj hP g1 c1 (g3.trans c2.symm); subst this
        exact Or.inr ⟨rfl, hσ.eq_of_raw g1 g2 g4⟩
      · simp [labels] at g3

/-! ### More labels -/

/-- Points `V` outside the two cuts add the pairs of edges with their labels. -/
theorem HasCells.more (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PQ : Under X Y P Q) (hU : between P Q Z = U)
    (hL : ∀ l, l ∈ labels Z ↔ l ∈ labels U ∨ l ∈ labels V) (dis : ∀ l ∈ labels V, l ∉ labels U) (hx : HasCells X Y (labels U) P Q U x)
    (hy : y.Nodup ∧ ∀ e c, (e, c) ∈ y ↔ IsE X Y e ∧ IsE X Y c ∧ label P e ∈ labels V ∧ label P e = label Q c) :
    HasCells X Y (labels Z) P Q Z (x ++ y) := by
  have m : mat P Q U = mat P Q Z := by
    funext s t
    unfold mat
    rw [hU]
    conv_lhs => rw [← hU]
    rw [between, between, List.filter_filter]
    simp only [Bool.and_self]
    rw [← hU, between]
  have lab : ∀ e c, IsE X Y e → IsE X Y c → label P e ∈ labels V → (raw (mat P Q Z) e c = 1 ↔ label P e = label Q c) := fun e c he hc h => by
    rw [labelStmt X Y P Q Z e c hZ hP hQ PQ he hc (Or.inl (by rw [hU]; exact dis _ h))]
    split_ifs with g <;> simp [g]
  refine ⟨List.nodup_append.2 ⟨hx.1, hy.1, ?_⟩, fun e c => ?_⟩
  · rintro ⟨e, c⟩ h1 ⟨e', c'⟩ h2 g
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj g
    exact dis _ ((hy.2 e c).1 h2).2.2.1 ((hx.2 e c).1 h1).2.2.1
  · rw [List.mem_append, hx.2, hy.2]
    unfold K1.Cell
    rw [m, hL]
    constructor
    · rintro (⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩)
      · exact ⟨a1, a2, Or.inl a3, a4⟩
      · exact ⟨a1, a2, Or.inr a3, (lab e c a1 a2 a3).2 a4⟩
    · rintro ⟨a1, a2, a3 | a3, a4⟩
      · exact Or.inl ⟨a1, a2, a3, a4⟩
      · exact Or.inr ⟨a1, a2, a3, (lab e c a1 a2 a3).1 a4⟩

/-! ### The product -/

theorem sorted_view {l : List (ℕ × Option ℕ)} (nd : (l.map Prod.fst).Nodup) : ((msort KP.fstLe l.length l).1.map Prod.fst).Pairwise (· < ·) := by
  have h := KP.msort_pairwise KP.fstLe (fun a b c h1 h2 => by simp only [KP.fstLe, decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [KP.fstLe, Bool.or_eq_true, decide_eq_true_eq]; omega) l.length l le_rfl
  have p := (msort_perm KP.fstLe l.length l).map Prod.fst
  have nd' : ((msort KP.fstLe l.length l).1.map Prod.fst).Nodup := p.nodup_iff.2 nd
  have le : ((msort KP.fstLe l.length l).1.map Prod.fst).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (h.imp fun g => by simpa [KP.fstLe] using g)
  exact (le.and nd').imp fun g => lt_of_le_of_ne g.1 g.2

theorem row_view (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PQ : Under X Y P Q) (hx : HasCells X Y L P Q Z x) :
    let l := x.map fun c => ((c.1 + X).toNat, some (c.2 + X).toNat)
    K1.RowView X Y L P Q Z (msort KP.fstLe l.length l).1 := by
  intro l
  refine ⟨sorted_view ?_, fun i o => ?_⟩
  · rw [List.map_map]
    refine List.Nodup.map_on ?_ hx.1
    rintro ⟨e, c⟩ h1 ⟨e', c'⟩ h2 g
    have a := (hx.2 e c).1 h1; have b := (hx.2 e' c').1 h2
    have := K1.shift_inj a.1.1 b.1.1 g; subst this
    rw [((unitStmt X Y P Q Z hZ hP hQ PQ).2.1 e a.1).unique ⟨a.2.1, a.2.2.2⟩ ⟨b.2.1, b.2.2.2⟩]
  · rw [(msort_perm KP.fstLe l.length l).mem_iff, List.mem_map]
    constructor
    · rintro ⟨⟨e, c⟩, h, g⟩
      obtain ⟨g1, g2⟩ := Prod.mk.inj g
      exact ⟨e, c, (hx.2 e c).1 h, g1.symm, g2.symm⟩
    · rintro ⟨e, c, h, rfl, rfl⟩
      exact ⟨(e, c), (hx.2 e c).2 h, rfl⟩

theorem col_view (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PQ : Under X Y P Q) (hx : HasCells X Y L P Q Z x) :
    let l := x.map fun c => ((c.2 + X).toNat, some (c.1 + X).toNat)
    K1.ColView X Y L P Q Z (msort KP.fstLe l.length l).1 := by
  intro l
  refine ⟨sorted_view ?_, fun i o => ?_⟩
  · rw [List.map_map]
    refine List.Nodup.map_on ?_ hx.1
    rintro ⟨e, c⟩ h1 ⟨e', c'⟩ h2 g
    have a := (hx.2 e c).1 h1; have b := (hx.2 e' c').1 h2
    have := K1.shift_inj a.2.1.1 b.2.1.1 g; subst this
    rw [((unitStmt X Y P Q Z hZ hP hQ PQ).2.2 c a.2.1).unique ⟨a.1, a.2.2.2⟩ ⟨b.1, b.2.2.2⟩]
  · rw [(msort_perm KP.fstLe l.length l).mem_iff, List.mem_map]
    constructor
    · rintro ⟨⟨e, c⟩, h, g⟩
      obtain ⟨g1, g2⟩ := Prod.mk.inj g
      exact ⟨e, c, (hx.2 e c).1 h, g1.symm, g2.symm⟩
    · rintro ⟨e, c, h, rfl, rfl⟩
      exact ⟨(e, c), (hx.2 e c).2 h, rfl⟩

/-- **The product of two kernels.** -/
theorem glue_spec (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hC : IsCut X Y C) (hQ : IsCut X Y Q) (PC : Under X Y P C) (CQ : Under X Y C Q)
    (hL : labels (between P Q Z) ⊆ L) {B k : ℕ} (hB : X + Y ≤ 2 ^ B) (hx : HasCells X Y L P C Z x) (hy : HasCells X Y L C Q Z y)
    (lx : x.length ≤ 2 ^ k) (ly : y.length ≤ 2 ^ k) : HasCells X Y L P Q Z (glue B X x y).val ∧ (glue B X x y).val.length = x.length ∧
      (glue B X x y).cost ≤ (x.length + y.length + 1) * (4 * k + 12 * (B + 1) + 10) := by
  have vA := row_view hZ hP hC PC hx
  have vB := col_view hZ hC hQ CQ hy
  have hA := K1.antHyp_views hZ hP hC hQ PC CQ vA vB hB
  have out := (K1.ant_view hZ hP hC hQ PC CQ hL vA vB hB).1
  have len := congrArg List.length (ant_correct hA).1
  have ca := msort_cost KP.fstLe (x.map fun c => ((c.1 + X).toNat, some (c.2 + X).toNat)).length k _
    (by rw [List.length_map]; exact lx : (x.map fun c => ((c.1 + X).toNat, some (c.2 + X).toNat)).length ≤ 2 ^ k)
  have cb := msort_cost KP.fstLe (y.map fun c => ((c.2 + X).toNat, some (c.1 + X).toNat)).length k _
    (by rw [List.length_map]; exact ly : (y.map fun c => ((c.2 + X).toNat, some (c.1 + X).toNat)).length ≤ 2 ^ k)
  have la := (msort_perm KP.fstLe (x.map fun c => ((c.1 + X).toNat, some (c.2 + X).toNat)).length
    (x.map fun c => ((c.1 + X).toNat, some (c.2 + X).toNat))).length_eq
  have lb := (msort_perm KP.fstLe (y.map fun c => ((c.2 + X).toNat, some (c.1 + X).toNat)).length
    (y.map fun c => ((c.2 + X).toNat, some (c.1 + X).toNat))).length_eq
  simp only [glue, val_bind, cost_bind, val_lenL, cost_lenL, val_mapL, cost_mapL, val_ofPair, cost_ofPair]
  generalize (msort KP.fstLe (x.map fun c => ((c.1 + X).toNat, some (c.2 + X).toNat)).length
    (x.map fun c => ((c.1 + X).toNat, some (c.2 + X).toNat))) = a at *
  generalize (msort KP.fstLe (y.map fun c => ((c.2 + X).toNat, some (c.1 + X).toNat)).length
    (y.map fun c => ((c.2 + X).toNat, some (c.1 + X).toNat))) = b at *
  have cc := ant_cost B 0 a.1 b.1
  rw [List.length_map] at la lb ca cb
  rw [List.length_map, List.length_map, la] at len
  rw [la, lb] at cc
  generalize ant B 0 a.1 b.1 = r at *
  refine ⟨⟨?_, fun e c => ?_⟩, by rw [List.length_map, len], ?_⟩
  · refine List.Nodup.map_on ?_ (K1.nodup_of_fst out.sorted)
    rintro ⟨i, o⟩ h1 ⟨i', o'⟩ h2 g
    obtain ⟨e, c, k1, rfl, rfl⟩ := (out.mem _ _).1 h1
    obtain ⟨e', c', k2, rfl, rfl⟩ := (out.mem _ _).1 h2
    simp only [Option.getD_some, Prod.mk.injEq] at g
    rw [show K1.shift X e = K1.shift X e' by omega, show K1.shift X c = K1.shift X c' by omega]
  · have back : ∀ e, IsE X Y e → ((K1.shift X e : ℕ) : ℤ) - X = e := fun e he => by have := he.1; unfold K1.shift; omega
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨i, o⟩, h, g⟩
      obtain ⟨e', c', k1, rfl, rfl⟩ := (out.mem _ _).1 h
      simp only [Option.getD_some, Prod.mk.injEq, back e' k1.1, back c' k1.2.1] at g
      rw [← g.1, ← g.2]; exact k1
    · intro h
      exact ⟨_, (out.mem _ _).2 ⟨e, c, h, rfl, rfl⟩, by simp only [Option.getD_some, back e h.1, back c h.2.1]⟩
  · simp only [List.length_map, len]
    generalize x.length = u at *
    generalize y.length = v at *
    have : (u + v + 1) * (4 * k + 12 * (B + 1) + 10) = 4 * u * k + 4 * v * k + 4 * k + 12 * (u + v) * (B + 1) + 12 * (B + 1) + 10 * (u + v + 1) := by
      ring
    rw [this]; omega

end DynLIS.CubeBlock.K6
