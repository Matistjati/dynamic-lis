import RangeLIS.BelowHalf.SizeBirth
import RangeLIS.Machine.BlocksSafeK6e

/-!
# The numbers of an operation fit: the kernels of a strip, the cells of a static kernel

`Edges σ B E X Y`: the grid is at most `B`, a cut `p` returns at most `|s| + E` (`Cut σ E p P`). `In B cs`: all rows and columns of the cells `cs` are at most `B + 1`; every program here gives such cells, for any
points. The only condition on the depth `b` of a product is that `2 ^ b` fits.

* `stat_safe`, `stat_in`: the cells of a kernel. The points are arbitrary: they are only compared.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps Hand
open C.DynLIS.CubeBlock

variable {σ : Setting} {B E X Y : ℤ} {p q : ℤ → Run ℤ} {P Q P' Q' : ℤ → Prop}

structure Edges (σ : Setting) (B E X Y : ℤ) : Prop where
  pos : 0 ≤ B
  ex : 0 ≤ E
  hX : |X| ≤ B
  hY : |Y| ≤ B
  far : 2 ^ 6 * (B + E + 5) ≤ Far σ

theorem Cut.dom (h : Cut σ E p P) (hD : ∀ s, P s → P' s) : Cut σ E p P' := ⟨h.near, fun s hs => hD s (h.ok s hs)⟩

theorem Cut.mono {E' : ℤ} (h : Cut σ E p P) (hE : E ≤ E') : Cut σ E' p P := ⟨fun s => (h.near s).trans (by omega), h.ok⟩

/-- A clamped cut. -/
theorem Cut.clamp (hp : Cut σ E p P) (hq : Cut σ E q Q) {v : ℤ} (hv : |v| ≤ B) (b0 : 0 ≤ B) : Cut σ (B + E) (DynLIS.CubeBlock.K6.clampE p q v) fun s => K6.clampE.Safe σ p q v s P Q :=
  ⟨fun s => by
    have a := abs_le.1 (hp.near s); have b := abs_le.1 (hq.near s); have c := abs_le.1 hv; have d := abs_nonneg s
    simp only [DynLIS.CubeBlock.K6.clampE, val_bind, val_pure]
    rw [abs_le]; omega, fun s hs => ⟨hp.ok s hs, hq.ok s hs⟩⟩

def In (B : ℤ) (cs : Cells) : Prop := ∀ c ∈ cs, |c.1| ≤ B + 1 ∧ |c.2| ≤ B + 1

theorem In.append {x y : Cells} (hx : In B x) (hy : In B y) : In B (x ++ y) := fun c hc => (List.mem_append.1 hc).elim (hx c) (hy c)

/-! ### Edges -/

theorem first_edge (G : Edges σ B E X Y) (t : ℤ → Run Bool) : |(DynLIS.CubeBlock.K3.first (-X) (Y - 1) t).val| ≤ B + 1 := by
  have := DynLIS.CubeBlock.K3.first_near t (-X) (Y - 1)
  have := G.pos; have x := abs_le.1 G.hX; have y := abs_le.1 G.hY
  rw [abs_le]; omega

theorem edgeX_safe (G : Edges σ B E X Y) (hp : Cut σ E p P) (x : ℤ) : K6.edgeX.Safe σ X Y p x P := by
  have := G.pos; have := G.ex; have := G.far; have l := far_top σ; have x' := abs_le.1 G.hX; have y := abs_le.1 G.hY
  refine ⟨by fits, first_safe (σ := σ) (B := B + 1) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) fun s h1 h2 => ⟨by fits, hp.ok _ (abs_le.2 (by omega))⟩⟩

theorem edgeY_safe (G : Edges σ B E X Y) (hp : Cut σ E p P) (y : ℤ) : K6.edgeY.Safe σ X Y p y P := by
  have := G.pos; have := G.ex; have := G.far; have l := far_top σ; have x' := abs_le.1 G.hX; have y := abs_le.1 G.hY
  refine ⟨by fits, first_safe (σ := σ) (B := B + 1) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) fun s h1 h2 => ?_⟩
  have s1 : |s + 1| ≤ B + 1 := abs_le.2 (by omega)
  have := abs_le.1 (hp.near (s + 1))
  refine ⟨by fits, hp.ok _ (by omega), ?_, ?_⟩ <;> · rintro _ rfl; fits

/-! ### One point -/

theorem oneE_reads (G : Edges σ B E X Y) (hp : Cut σ E p P) (hq : Cut σ E q Q) (z : WaveLIS.Point) : Reads (B + 5) (6 * (B + 5) + 4 * E + 1) (DynLIS.CubeBlock.K6.oneE p q z) fun s t => True → K6.oneE.Safe σ p q z s t P Q := by
  have := G.pos; have := G.ex; have := G.far; have l := far_top σ
  refine ⟨fun s t hs ht _ => ?_, fun s t hs ht => ?_⟩
  all_goals
    have a := abs_le.1 (hp.near s); have b := abs_le.1 (hq.near t); have s' := abs_le.1 hs; have t' := abs_le.1 ht
  · repeat' apply And.intro
    all_goals intros
    all_goals subst_vars
    all_goals first
      | fits
      | exact hp.ok _ (by omega)
      | exact hq.ok _ (by omega)
  · simp only [DynLIS.CubeBlock.K6.oneE, val_bind, val_pure]
    split_ifs
    · rw [abs_one]; omega
    · rw [abs_le]; omega

theorem one_safe (G : Edges σ B E X Y) (hp : Cut σ E p P) (hq : Cut σ E q Q) (z : WaveLIS.Point) : K6.oneCells.Safe σ X Y p q z P Q := by
  have := G.pos; have := G.ex; have := G.far; have l := far_top σ; have x := abs_le.1 G.hX; have y := abs_le.1 G.hY
  have h := fun e (he : |e| ≤ B + 1) => strand_safe (σ := σ) (oneE_reads G hp hq z) (by omega) (by omega) (c := -X) (d := Y) (e := e) (by have := G.hX; rw [abs_neg]; omega) (by have := G.hY; omega) (by omega)
  refine ⟨edgeX_safe G hp _, edgeY_safe G hp _, ?_, ?_⟩
  · rintro _ rfl; exact h _ (first_edge G _)
  · rintro _ rfl; exact h _ (first_edge G _)

theorem one_in (G : Edges σ B E X Y) (z : WaveLIS.Point) : In B (DynLIS.CubeBlock.K6.oneCells X Y p q z).val := by
  intro c hc
  simp only [DynLIS.CubeBlock.K6.oneCells, val_bind, val_pure, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨first_edge G _, first_edge G _⟩

theorem ids_safe (G : Edges σ B E X Y) (hp : Cut σ E p P) (hq : Cut σ E q Q) (Z : List WaveLIS.Point) : K6.ids.Safe σ X Y p q Z P Q := by
  refine ⟨fun X' Y' _ => X' = X ∧ Y' = Y, ⟨rfl, rfl⟩, ?_⟩
  rintro X Y Z ⟨rfl, rfl⟩
  repeat' apply And.intro
  all_goals intros
  all_goals first
    | exact edgeX_safe G hp _
    | exact edgeX_safe G hq _
    | exact edgeY_safe G hp _
    | exact edgeY_safe G hq _
    | exact ⟨rfl, rfl⟩

theorem ids_in (G : Edges σ B E X Y) : ∀ Z : List WaveLIS.Point, In B (DynLIS.CubeBlock.K6.ids X Y p q Z).val
  | [] => fun c hc => by simp [DynLIS.CubeBlock.K6.ids] at hc
  | z :: Z => fun c hc => by
    simp only [DynLIS.CubeBlock.K6.ids, val_bind, val_pure, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact ⟨first_edge G _, first_edge G _⟩
    · exact ⟨first_edge G _, first_edge G _⟩
    · exact ids_in G Z c hc

/-! ### A product -/

/-- A label of an edge, and back. -/
def Lab (B X : ℤ) (n : ℕ) : Prop := |(n : ℤ) - X| ≤ B + 1

theorem lab_of (G : Edges σ B E X Y) {c : ℤ} (hc : |c| ≤ B + 1) : Lab B X (c + X).toNat := by
  have := G.pos; have x := abs_le.1 G.hX; have := abs_le.1 hc
  unfold Lab; rw [abs_le]; omega

theorem lab_zero (G : Edges σ B E X Y) : Lab B X 0 := by have := G.hX; unfold Lab; push_cast; rw [zero_sub, abs_neg]; omega

variable {x y : Cells} {b : ℕ}

theorem labs_left (G : Edges σ B E X Y) (hx : In B x) (k : ℕ) : ∀ e ∈ (_root_.RangeLIS.msort _root_.RangeLIS.KP.fstLe k (x.map fun c => ((c.1 + X).toNat, some (c.2 + X).toNat))).1, Lab B X e.1 := by
  intro e he
  rw [(_root_.RangeLIS.msort_perm _ _ _).mem_iff] at he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  exact lab_of G (hx c hc).1

theorem labs_right (G : Edges σ B E X Y) (hy : In B y) (k : ℕ) : ∀ e ∈ (_root_.RangeLIS.msort _root_.RangeLIS.KP.fstLe k (y.map fun c => ((c.2 + X).toNat, some (c.1 + X).toNat))).1, Lab B X e.1 := by
  intro e he
  rw [(_root_.RangeLIS.msort_perm _ _ _).mem_iff] at he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  exact lab_of G (hy c hc).2

theorem glue_labs (G : Edges σ B E X Y) (hx : In B x) (hy : In B y) (k k' : ℕ) : ∀ e ∈ (_root_.RangeLIS.ant b 0 (_root_.RangeLIS.msort _root_.RangeLIS.KP.fstLe k (x.map fun c => ((c.1 + X).toNat, some (c.2 + X).toNat))).1
    (_root_.RangeLIS.msort _root_.RangeLIS.KP.fstLe k' (y.map fun c => ((c.2 + X).toNat, some (c.1 + X).toNat))).1).1.1, |(e.1 : ℤ) - X| ≤ B + 1 ∧ |((e.2.getD 0 : ℕ) : ℤ) - X| ≤ B + 1 := by
  intro e he
  refine ⟨(ant_all (p := Lab B X) b 0 _ _).1 (labs_left G hx k) e he, ?_⟩
  have h := ant_partner (p := Lab B X) b 0 _ _ (labs_right G hy k') e he
  rcases hc : e.2 with _ | c
  · exact lab_zero G
  · exact h c (by rw [hc]; rfl)

theorem glue_in (G : Edges σ B E X Y) (hx : In B x) (hy : In B y) : In B (DynLIS.CubeBlock.K6.glue b X x y).val := by
  intro c hc
  simp only [DynLIS.CubeBlock.K6.glue, val_bind, val_mapL, val_ofPair, List.mem_map] at hc
  obtain ⟨e, he, rfl⟩ := hc
  exact glue_labs G hx hy _ _ e he

theorem glue_safe (G : Edges σ B E X Y) (hb : Tiny σ (2 ^ b)) (hx : In B x) (hy : In B y) (lx : x.length ≤ 2 ^ (σ.L - 1)) (ly : y.length ≤ 2 ^ (σ.L - 1)) : K6.glue.Safe σ b X x y := by
  have := G.pos; have := G.ex; have := G.far; have l := far_top σ; have x' := abs_le.1 G.hX
  have small : ∀ n : ℕ, Lab B X n → Small σ (n + 1) := fun n h => Tiny.small (by
    have h := abs_le.1 h
    have : ((n + 1 : ℕ) : ℤ) ≤ Top σ := by push_cast; omega
    unfold Top at this
    show _ ≤ 2 ^ (σ.L - 1)
    exact_mod_cast this)
  refine ⟨mapL_safe σ fun c hc => ?_, mapL_safe σ fun c hc => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := abs_le.1 (hx c hc).1; have h2 := abs_le.1 (hx c hc).2; exact ⟨by fits, by fits⟩
  · have h1 := abs_le.1 (hy c hc).1; have h2 := abs_le.1 (hy c hc).2; exact ⟨by fits, by fits⟩
  · rintro _ rfl; exact lenL_safe σ (by rw [val_mapL, List.length_map]; exact lx)
  · rintro _ rfl; exact lenL_safe σ (by rw [val_mapL, List.length_map]; exact ly)
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    simp only [val_mapL, val_ofPair]
    exact ⟨by rw [zero_add]; exact hb, fun e he => small _ (labs_left G hx _ e he), fun e he => small _ (labs_right G hy _ e he)⟩
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    simp only [val_mapL, val_ofPair]
    refine mapL_safe σ fun e he => ?_
    obtain ⟨h1, h2⟩ := glue_labs G hx hy _ _ e he
    exact ⟨fit_abs (by omega), fit_abs (by omega)⟩

/-! ### The cells of a kernel -/

theorem Edges.wider (G : Edges σ B E X Y) (h : 2 ^ 6 * (B + (B + E) + 5) ≤ Far σ) : Edges σ B (B + E) X Y := ⟨G.pos, by have := G.pos; have := G.ex; omega, G.hX, G.hY, h⟩

theorem stat_in (G : Edges σ B E X Y) : ∀ (k : ℕ) (l r : ℤ) (Z : List WaveLIS.Point), (r - l).toNat ≤ k → In B (DynLIS.CubeBlock.K6.stat b X Y p q l r Z).val := by
  have nil : In B [] := fun c hc => by simp at hc
  intro k
  induction k with
  | zero =>
    rintro l r (_ | ⟨z, _ | ⟨z', Z⟩⟩) h <;> rw [DynLIS.CubeBlock.K6.stat]
    · simpa using nil
    · simpa using one_in G z
    · simpa [show ¬ l + 1 < r by omega] using nil
    · simp
    · simp
  | succ k ih =>
    rintro l r (_ | ⟨z, _ | ⟨z', Z⟩⟩) h <;> rw [DynLIS.CubeBlock.K6.stat]
    · simpa using nil
    · simpa using one_in G z
    · simp only [val_bind]
      split_ifs
      · simp only [val_bind, val_appendL]
        exact glue_in G ((ih _ _ _ (by omega)).append (ids_in G _)) ((ih _ _ _ (by omega)).append (ids_in G _))
      · exact nil
    · simp
    · simp

theorem stat_safe (G : Edges σ B E X Y) (wide : 2 ^ 6 * (B + (B + E) + 5) ≤ Far σ) (hb : Tiny σ (2 ^ b)) (hp : Cut σ E p P) (hq : Cut σ E q Q) {l r : ℤ} (hl : |l| ≤ B) (hr : |r| ≤ B) {Z : List WaveLIS.Point}
    (hZ : (Z.length : ℤ) ≤ B) : K6.stat.Safe σ b X Y p q l r Z P Q := by
  refine ⟨fun b' X' Y' l r Z => b' = b ∧ X' = X ∧ Y' = Y ∧ (|l| ≤ B ∧ |r| ≤ B) ∧ (Z.length : ℤ) ≤ B, ⟨rfl, rfl, rfl, ⟨hl, hr⟩, hZ⟩, ?_⟩
  rintro b X Y l r Z ⟨rfl, rfl, rfl, ⟨hl, hr⟩, hZ⟩
  have b0 := G.pos; have e0 := G.ex; have := G.far; have t := far_top σ
  have l' := abs_le.1 hl
  have r' := abs_le.1 hr
  have hm : |(l + r) / 2| ≤ B := abs_le.2 (by omega)
  have G' := G.wider wide
  have mid := (hp.clamp hq hm b0).dom (P' := fun s => σ.fits (l + r) = true ∧ K6.clampE.Safe σ p q ((l + r) / 2) s P Q) fun s h => ⟨by fits, h⟩
  have cl := hp.clamp hq hl b0
  have cr := hp.clamp hq hr b0
  have few : ∀ (f : WaveLIS.Point → Bool), ((Z.filter f).length : ℤ) ≤ B := fun f => (Nat.cast_le.2 (List.length_filter_le _ _)).trans hZ
  repeat' apply And.intro
  all_goals intros
  all_goals subst_vars
  all_goals first
    | fits
    | exact one_safe G' cl cr _
    | exact filterL_safe σ fun _ _ => by fits
    | exact ⟨rfl, rfl, rfl, ⟨hl, hm⟩, by rw [val_filterL]; exact few _⟩
    | exact ⟨rfl, rfl, rfl, ⟨hm, hr⟩, by rw [val_filterL]; exact few _⟩
    | exact ids_safe G' cl mid _
    | exact ids_safe G' mid cr _
    | skip
  have small : ∀ n : ℕ, (n : ℤ) ≤ 4 * B → n ≤ 2 ^ (σ.L - 1) := fun n h => by
    have : (n : ℤ) ≤ Top σ := by omega
    unfold Top at this; exact_mod_cast this
  refine glue_safe G hb ?_ ?_ (small _ ?_) (small _ ?_) <;> simp only [val_appendL, val_filterL]
  · exact (stat_in G _ _ _ _ le_rfl).append (ids_in G _)
  · exact (stat_in G _ _ _ _ le_rfl).append (ids_in G _)
  all_goals
    rename_i z z' Z _
    rw [List.length_append, DynLIS.CubeBlock.K6.ids_length]
    have a := few fun z => decide (z.1 ≤ (l + r) / 2)
    have c := few fun z => decide ((l + r) / 2 < z.1)
  · have := DynLIS.CubeBlock.K6.stat_length b X Y p q _ l ((l + r) / 2) (List.filter (fun z => decide (z.1 ≤ (l + r) / 2)) (z :: z' :: Z)) le_rfl
    push_cast; omega
  · have := DynLIS.CubeBlock.K6.stat_length b X Y p q _ ((l + r) / 2) r (List.filter (fun z => decide ((l + r) / 2 < z.1)) (z :: z' :: Z)) le_rfl
    push_cast; omega

end RangeLIS.Machine.BlocksSafe
