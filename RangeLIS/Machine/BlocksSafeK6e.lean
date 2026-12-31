import RangeLIS.Machine.BlocksSafeK6d

/-!
# The numbers of an operation fit: the kernels of a strip, one point comes or goes

`strip_toggle`: the condition of the change. The strip has numbers up to `B` and sums up to `A` (`K6.Held`). The point is arbitrary, only its key is at most `B`. What the strip is afterwards: `K6.toggle_held`.
There is no hypothesis about the number of steps.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B E : ℤ} {n : ℕ} {X Y : ℤ} {p q : ℤ → Run ℤ} {P Q : ℤ → Prop}

/-! ### The tables of a node -/

/-- A bound for the entries that are read. -/
def Val (B A E : ℤ) : ℤ := 3 * (3 * B + 10) + 4 * E + (B + 1) ^ 2 * A

theorem Scale.side (S : Scale σ B A E) (hn : (n : ℤ) ≤ B) (hw : Nums.Wide B n) : Side σ B (B + 5) (Val B A E) n := by
  have := S.one; have := S.far1; have := S.far2; have := S.far3; have := S.lin; have := far_big σ
  have big : (2 : ℤ) ^ 20 ≤ 2 ^ 500 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact ⟨S.one, hn, hw, by omega, S.far1, by omega, by unfold Val; omega⟩

theorem kread_reads (S : Scale σ B A E) (hp : Cut σ E p P) (hq : Cut σ E q Q) {w : Option CellSum} (hw : ∀ x, w = some x → Nums.cellSum B A x) :
    Reads (B + 5) (Val B A E) (DynLIS.CubeBlock.K6.kread domOps p q w) fun s t => Own.K6.kread σ p q w s t P Q := by
  have := S.one; have := S.lin
  refine ⟨fun s t hs ht => kread_safe S hp hq hw (by omega) (by omega), fun s t hs ht => (kread_near S.sums hp.near hq.near hw s t).trans (by unfold Val; omega)⟩

theorem leftE_reads (S : Scale σ B A E) (hX : |X| ≤ B) (hY : |Y| ≤ B) (hp : Cut σ E p P) {w : Option CellSum} (hw : ∀ x, w = some x → Nums.cellSum B A x) :
    Reads (B + 5) (Val B A E) (DynLIS.CubeBlock.K6.leftE domOps X Y p w) fun s k => Own.K6.leftE σ X Y p w s k P := by
  have := S.one; have := S.lin
  have x := abs_le.1 hX
  have far : ∀ k, |k| ≤ B + 5 → |k - X| ≤ 2 * B + 5 := fun k hk => by rw [abs_le] at *; omega
  refine ⟨fun s k hs hk => ?_, fun s k hs hk => (kread_near S.sums hp.near (S.top hX hY).near hw s (k - X)).trans (by have := far k hk; unfold Val; omega)⟩
  have := far k hk
  have k' := abs_le.1 hk
  exact ⟨by fits, kread_safe S hp (S.top hX hY) hw (by omega) (by omega)⟩

theorem rightE_reads (S : Scale σ B A E) (hq : Cut σ E q Q) {w : Option CellSum} (hw : ∀ x, w = some x → Nums.cellSum B A x) :
    Reads (B + 5) (Val B A E) (DynLIS.CubeBlock.K6.rightE domOps q w) fun k t => Own.K6.rightE σ q w k t Q := kread_reads S S.bot hq hw

/-! ### One kernel -/

theorem newKer_safe (S : Scale σ B A E) (hn : (n : ℤ) ≤ B) (hW : Nums.Wide B n) (hX : |X| ≤ B) (hY : |Y| ≤ B) {z : WaveLIS.Point} (hz : |z.2| ≤ B) (leaf : Bool) (d : ℤ) (hp : Cut σ E p P) (hq : Cut σ E q Q) {w : CellSum}
    (hw : Nums.cellSum B A w) {L R LT RB : Option CellSum} (h1 : ∀ x, L = some x → Nums.cellSum B A x) (h2 : ∀ x, R = some x → Nums.cellSum B A x) (h3 : ∀ x, LT = some x → Nums.cellSum B A x)
    (h4 : ∀ x, RB = some x → Nums.cellSum B A x) : Own.K6.newKer σ n X Y z leaf d p q w L R LT RB P Q := by
  have hB := S.one; have l := S.lin; have e := S.far2; have f4 := S.far4; have A0 := S.sums
  have x := abs_le.1 hX
  have y := abs_le.1 hY
  have z' := abs_le.1 hz
  have side := S.side hn hW
  have v3 := side.far3
  have old := kread_reads S hp hq (w := some w) (by rintro _ ⟨⟩; exact hw)
  have V0 : 0 ≤ Val B A E := (abs_nonneg _).trans (old.near 0 0 (by simp; omega) (by simp; omega))
  have ftr : ∀ s, |s| ≤ B + 5 → P s ∧ σ.fits ((p s).val + s) = true := fun s hs => ⟨hp.ok s (by omega), fit_abs ((abs_add_le _ _).trans (by have := hp.near s; omega))⟩
  have ftr' : ∀ s, |s| ≤ B + 5 → Q s ∧ σ.fits ((q s).val + s) = true := fun s hs => ⟨hq.ok s (by omega), fit_abs ((abs_add_le _ _).trans (by have := hq.near s; omega))⟩
  have at_ : ∀ s, -X ≤ s → s ≤ Y → |s| ≤ B + 5 := fun s a b => abs_le.2 (by omega)
  have X' : |-X| ≤ B + 5 := abs_le.2 (by omega)
  have Y' : |Y| ≤ B + 5 := by omega
  have near : ∀ t : ℤ → Run Bool, |(DynLIS.CubeBlock.K3.first (-X) Y t).val| ≤ B + 1 := fun t => by have := DynLIS.CubeBlock.K3.first_near t (-X) Y; rw [abs_le]; omega
  have sN : 2 * (B + 5) + 1 ≤ Top σ := by omega
  refine ⟨first_safe sN X' Y' fun s a b => (ftr s (at_ s a b)).1, first_safe sN X' Y' fun s a b => ⟨(ftr s (at_ s a b)).1, by rintro _ rfl; exact (ftr s (at_ s a b)).2⟩,
    first_safe sN X' Y' fun s a b => ⟨(ftr' s (at_ s a b)).1, by rintro _ rfl; exact (ftr' s (at_ s a b)).2⟩, first_safe sN X' Y' fun s a b => (ftr' s (at_ s a b)).1, ?_⟩
  have r0 := near fun s => do let x ← p s; pure (decide (x < z.1))
  have r1 := near fun s => do let x ← p s; pure (decide (z.2 ≤ x + s))
  have s0 := near fun s => do let x ← q s; pure (decide (z.2 ≤ x + s))
  have s1 := near fun s => do let x ← q s; pure (decide (x < z.1))
  generalize (DynLIS.CubeBlock.K3.first (-X) Y fun s => do let x ← p s; pure (decide (x < z.1))).val = r₀ at *
  generalize (DynLIS.CubeBlock.K3.first (-X) Y fun s => do let x ← p s; pure (decide (z.2 ≤ x + s))).val = r₁ at *
  generalize (DynLIS.CubeBlock.K3.first (-X) Y fun s => do let x ← q s; pure (decide (z.2 ≤ x + s))).val = s₀ at *
  generalize (DynLIS.CubeBlock.K3.first (-X) Y fun s => do let x ← q s; pure (decide (x < z.1))).val = s₁ at *
  have r0' := abs_le.1 r0; have r1' := abs_le.1 r1; have s0' := abs_le.1 s0; have s1' := abs_le.1 s1
  have r2 : |r₁ - 1| ≤ B + 2 := abs_le.2 (by omega)
  have s2 : |s₁ - 1| ≤ B + 2 := abs_le.2 (by omega)
  have mid : ∀ {u v : ℤ} (t : ℤ → Run Bool), |u| ≤ B + 1 → |v| ≤ B + 1 → |(DynLIS.CubeBlock.K3.first u (v - 1) t).val| ≤ B + 1 := fun {u v} t a b => by
    have := DynLIS.CubeBlock.K3.first_near t u (v - 1); rw [abs_le] at *; omega
  have left := leftE_reads S hX hY hp h3
  have right := rightE_reads S hq h4
  have far : ∀ {new : ℤ → ℤ → Run ℤ} {D : ℤ → ℤ → Prop}, Reads (B + 5) (Far σ) new D → Own.K6.patch σ (DynLIS.CubeBlock.K6.kread domOps p q (some w)) new r₀ (r₁ - 1) s₀ (s₁ - 1) w (fun s t => True → Own.K6.kread σ p q (some w) s t P Q) D :=
    fun h => patch6_safe (V := Far σ) ⟨fun s t a b _ => old.ok s t a b, fun s t a b => (old.near s t a b).trans (by omega)⟩ h (by omega) sN (by omega) A0 (by omega) (by omega) (by omega) (by omega) (by omega) hw
  have sub1 : ∀ {m : ℤ}, |m| ≤ B + 1 → |m - 1| + 1 ≤ B + 5 := fun {m} h => by have := abs_le.1 h; have : |m - 1| ≤ B + 2 := abs_le.2 (by omega); omega
  have fit1 : ∀ {m : ℤ}, |m| ≤ B + 1 → σ.fits (m - 1) = true := fun {m} h => fit_abs (by have := sub1 h; omega)
  have neg1 : ∀ {m : ℤ}, |m| ≤ B + 1 → |-(m - 1)| ≤ B + 5 := fun {m} h => by rw [abs_neg]; have := sub1 h; omega
  have neg0 : ∀ {m : ℤ}, |m| ≤ B + 1 → |-m| + 1 ≤ B + 5 := fun {m} h => by rw [abs_neg]; omega
  have key : |z.2 - 1| + 2 ≤ B + 5 := by have : |z.2 - 1| ≤ B + 1 := abs_le.2 (by omega); omega
  have left' := left.dom (D' := fun s k => True → Own.K6.leftE σ X Y p LT s k P) fun _ _ h _ => h
  have right' := right.dom (D' := fun k t => True → Own.K6.rightE σ q RB k t Q) fun _ _ h _ => h
  repeat' apply And.intro
  all_goals intros
  all_goals subst_vars
  all_goals first
    | fits
    | exact fit1 (mid _ s0 s1)
    | exact first_safe sN (by omega) (by omega) fun s a b => (ftr s (abs_le.2 (by omega))).1
    | exact first_safe sN (by omega) (by omega) fun s a b => (ftr' s (abs_le.2 (by omega))).1
    | exact sideB_safe side left' right' (fun k t _ ht => ⟨fun _ => (ftr' t ht).1, fun _ => by rintro _ rfl; exact (ftr' t ht).2⟩) key (by omega) ((mid _ r0 r1).trans (by omega)) (sub1 r1) (by omega) (sub1 (mid _ s0 s1))
    | exact sideB_safe side right.flip left.flip
        (fun k t _ ht => ⟨fun _ => (ftr (-t) (by rwa [abs_neg])).1, fun _ => by rintro _ rfl; rw [sub_eq_add_neg]; exact (ftr (-t) (by rwa [abs_neg])).2⟩)
        (by rw [abs_neg]; exact key) (by rw [abs_zero]; omega) (neg1 (mid _ s0 s1)) (neg0 s0) (neg1 r1) (neg0 (mid _ r0 r1))
    | skip
  · refine far ⟨fun s t hs ht => ⟨fun _ => old.ok s t hs ht, fun _ => ?_⟩, fun s t hs ht => ?_⟩
    · rintro _ rfl
      have := abs_le.1 (old.near s t hs ht); fits
    · have := abs_le.1 (old.near s t hs ht)
      simp only [val_bind, val_pure]
      rw [abs_le]; omega
  · refine far ((nodeE_reads side (kread_reads S hp hq h1) (kread_reads S hp hq h2) left' right' (K := z.2 - 1) (by omega) _ _ (sideB_idx side left' key (by omega) (by omega)) ?_).dom fun s t h => ⟨fun _ => by fits, fun _ => h⟩)
    exact sideB_idx side right.flip (by rw [abs_neg]; exact key) (by rw [abs_zero]; omega) (by have := neg0 s0; omega)

/-! ### All kernels of a node -/

theorem newKers_safe (S : Scale σ B A E) (hn : (n : ℤ) ≤ B) (hW : Nums.Wide B n) (hX : |X| ≤ B) (hY : |Y| ≤ B) {z : WaveLIS.Point} (hz : |z.2| ≤ B) (leaf : Bool) (d : ℤ) (hp : Cut σ E p P) (hq : Cut σ E q Q)
    {k : DynLIS.CubeBlock.K6.Kers CellSum} (hk : Nums.kers B A k) {a b : DynLIS.CubeBlock.K6.Tree CellSum} (ha : Nums.kerTree B A a) (hb : Nums.kerTree B A b) : Own.K6.newKers σ n X Y p q z leaf d k a b P Q := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  obtain ⟨h1, h2, h3, h4⟩ := hk
  obtain ⟨a1, a2, a3, a4⟩ := tree_pq ha
  obtain ⟨b1, b2, b3, b4⟩ := tree_pq hb
  have top := S.top hX hY
  exact ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, newKer_safe S hn hW hX hY hz leaf d hp hq h1 a1 b1 a2 b3,
    fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, newKer_safe S hn hW hX hY hz leaf d hp top h2 a2 b2 a2 b4,
    fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, newKer_safe S hn hW hX hY hz leaf d S.bot hq h3 a3 b3 a4 b3,
    fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, newKer_safe S hn hW hX hY hz leaf d S.bot top h4 a4 b4 a4 b4⟩

/-! ### The tree -/

theorem togT_safe (R : Room σ B A) (hn : (n : ℤ) ≤ B) (hW : Nums.Wide B n) (hX : |X| ≤ B) (hY : |Y| ≤ B) {z : WaveLIS.Point} (hz : |z.2| ≤ B) (hp : Cut σ (8 * (B + 1) ^ 2) p P) (hq : Cut σ (8 * (B + 1) ^ 2) q Q)
    {T : DynLIS.CubeBlock.K6.Tree CellSum} (hT : Nums.kerTree B A T) {l r : ℤ} (hl : |l| ≤ B) (hr : |r| ≤ B) : Own.K6.togT σ n X Y p q z l r T P Q := by
  have S := R.scale
  have hB := R.one; have hA := R.sums; have k := S.lin
  have up : ∀ {t : DynLIS.CubeBlock.K6.Tree CellSum}, Nums.kerTree B A t → Nums.kerTree B (A + (4 * B + 4)) t := fun h => Nums.kerTree_mono le_rfl (by omega) h
  have up' : ∀ {t : DynLIS.CubeBlock.K6.Kers CellSum}, Nums.kers B A t → Nums.kers B (A + (4 * B + 4)) t := fun h => Nums.kers_mono le_rfl (by omega) h
  refine ⟨fun n' X' Y' z' l r T => n' = n ∧ X' = X ∧ Y' = Y ∧ z' = z ∧ (|l| ≤ B ∧ |r| ≤ B) ∧ Nums.kerTree B A T, ⟨rfl, rfl, rfl, rfl, ⟨hl, hr⟩, hT⟩, ?_⟩
  rintro n X Y z l r T ⟨rfl, rfl, rfl, rfl, ⟨hl, hr⟩, hT⟩
  obtain ⟨o1, o2, o3⟩ := DynLIS.CubeBlock.K6.open_nums hW hT
  have l' := abs_le.1 hl
  have r' := abs_le.1 hr
  have hm : |(l + r) / 2| ≤ B := abs_le.2 (by omega)
  have t1 := DynLIS.CubeBlock.K6.togT_nums hW hX hY p q z hA _ l ((l + r) / 2) _ le_rfl o2
  have t2 := DynLIS.CubeBlock.K6.togT_nums hW hX hY p q z hA _ ((l + r) / 2) r _ le_rfl o3
  repeat' apply And.intro
  all_goals intros
  all_goals subst_vars
  all_goals first
    | fits
    | exact empty_safe (by omega)
    | exact fun _ => empty_safe (by omega)
    | exact ⟨rfl, rfl, rfl, rfl, ⟨hl, hm⟩, o2⟩
    | exact ⟨rfl, rfl, rfl, rfl, ⟨hm, hr⟩, o3⟩
    | exact newKers_safe S hn hW hX hY hz _ _ hp hq (up' o1) t1 (up o3)
    | exact newKers_safe S hn hW hX hY hz _ _ hp hq (up' o1) (up o2) t2
    | exact newKers_safe S hn hW hX hY hz _ _ hp hq (up' o1) (by trivial) (by trivial)

theorem strip_toggle (R : Room σ B A) {S : DynLIS.CubeBlock.K6.Strip CellSum} (h : DynLIS.CubeBlock.K6.Held B A S) (z : WaveLIS.Point) (hz : |z.2| ≤ B) : Own.stripToggle σ S z := by
  obtain ⟨n, X, Y, p, q, T⟩ := S
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hW⟩ := h
  exact fun _ => togT_safe R h1 hW h2 h3 hz (Scale.half R h4) (Scale.half R h5) h6 (by rw [abs_zero]; have := R.one; omega) h2

end RangeLIS.Machine.BlocksSafe
