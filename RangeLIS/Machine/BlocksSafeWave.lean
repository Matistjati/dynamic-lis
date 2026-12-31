import RangeLIS.Machine.BlocksRoom
import RangeLIS.CubeBlock.WaveCost

/-!
# The numbers of an operation fit (4): waves

K7 stores nothing. `wave_pass`, `wave_edit`: both programs are safe if the numbers of the frame, of the changed rows and of the moved cells are at most `U`, with `2 U + 4 ≤ Far σ`, for **any** probe `pr`, right or not, and for any
cut `q` whose values at such places are at most `2 ^ 50 Far σ`. The probe and the cut are asked only at numbers of at most `U + 1`.
`pass_near`, `edit_near`: the ends of the spans that they return.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS
open C.DynLIS.CubeBlock

variable {σ : Setting} {U X Y : ℤ}

/-! ### Searches over natural numbers -/

theorem search_safe {P : ℕ → Steps Bool} {lo hi : ℕ} {D : ℕ → Prop} (h : 2 * (hi : ℤ) ≤ Top σ) (hD : ∀ m, lo ≤ m → m < hi → D m) : C.RangeLIS.TreeAlg.searchS.Safe σ P lo hi D := by
  refine ⟨fun l h' => lo ≤ l ∧ h' ≤ hi, ⟨le_rfl, le_rfl⟩, fun l h' ⟨h1, h2⟩ => ?_⟩
  refine ⟨fun _ => fit_nat (by omega), fun _ => hD _ (by omega) (by omega), fun _ => ⟨h1, by omega⟩, fun _ => fit_nat (by omega),
    fun _ _ _ _ => ⟨by omega, h2⟩, fun _ _ _ _ => fit_nat (by omega), fun _ _ _ _ => fit_nat (by omega)⟩

theorem search_le (P : ℕ → Steps Bool) (n : ℕ) : (TreeAlg.searchS P 0 n).val ≤ n := by
  rw [DynLIS.CubeBlock.K7.search_val]; exact _root_.RangeLIS.KP.bsearch_le_hi _ _ _ (Nat.zero_le n)

theorem firstS_near (test : ℤ → Steps Bool) (lo : ℤ) (len : ℕ) : lo ≤ (DynLIS.CubeBlock.K7.firstS test lo len).val ∧ (DynLIS.CubeBlock.K7.firstS test lo len).val ≤ lo + len := by
  have := search_le (fun k => test (lo + k)) len
  simp only [DynLIS.CubeBlock.K7.firstS, val_bind, val_pure]
  omega

/-! ### One source -/

variable {pr : ℤ → ℤ → ℤ → Steps (Option ℤ)} {p : Point} {q : ℤ → Steps ℤ} {look : ℤ → Steps DynLIS.CubeBlock.K7.Guide}

/-- What the look-up answers at `t`: numbers of at most `U`, or that there is no column any more. -/
def Leads (U Y : ℤ) (g : DynLIS.CubeBlock.K7.Guide) : Prop := |g.1| ≤ U + 1 ∧ (¬ Y < g.1 → |g.2.1| ≤ U ∧ |g.2.2| ≤ U)

/-- What the cut answers. -/
def Calm (σ : Setting) (U : ℤ) (q : ℤ → Steps ℤ) : Prop := ∀ s, |s| ≤ U → |(q s).val| ≤ 2 ^ 50 * Far σ

theorem test_safe (hX : |X| ≤ U) (hY : |Y| ≤ U) (hC : 2 * U + 4 ≤ Far σ) (hq : Calm σ (U + 1) q) {t : ℤ} (hl : Leads U Y (look t).val) (side : Bool)
    {D : ℤ → ℤ → ℤ → Prop} (hD : ∀ a b c, |a| ≤ Far σ → |b| ≤ Far σ → |c| ≤ Far σ → D a b c) {L : ℤ → Prop} (ht : L t) : K7.testS.Safe σ X Y pr p q look side t D (fun a => σ.Half a) L := by
  obtain ⟨g1, g2⟩ := hl
  have t0 := far_top σ
  have f0 := far_pos (σ := σ)
  rw [abs_le] at hX hY
  have g1' := abs_le.1 g1
  have q1 := abs_le.1 (hq _ g1)
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl _; exact half_in (by omega)
  · rintro _ rfl _ _ rfl _; far
  · rintro _ rfl _ _ rfl _ _; exact hD _ _ _ (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  · rintro _ rfl h _ rfl _ _ _; have := abs_le.1 (g2 h).1; far
  · rintro _ rfl h _ rfl _ _ _; have := abs_le.1 (g2 h).1; exact hD _ _ _ (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  · rintro _ rfl h _ rfl _ _ _; have := abs_le.1 (g2 h).2; far
  · rintro _ rfl h _ rfl _ _ _; have := abs_le.1 (g2 h).2; exact hD _ _ _ (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega))

theorem firstS_safe {test : ℤ → Steps Bool} {lo : ℤ} {len : ℕ} {D : ℤ → Prop} (h1 : |lo| ≤ U) (h2 : (len : ℤ) ≤ 2 * U + 1) (hC : 2 * U + 4 ≤ Far σ) (hD : ∀ t, lo ≤ t → t < lo + len → D t) :
    K7.firstS.Safe σ test lo len D := by
  have t0 := far_top σ
  have f0 := far_pos (σ := σ)
  rw [abs_le] at h1
  refine ⟨search_safe (σ := σ) (hi := len) (by omega) fun m _ hm => ⟨by far, hD _ (by omega) (by omega)⟩, ?_⟩
  rintro _ rfl
  have := search_le (fun k => test (lo + k)) len
  far

theorem locate7_safe (hX : |X| ≤ U) (hY : |Y| ≤ U) (hC : 2 * U + 4 ≤ Far σ) (hq : Calm σ (U + 1) q) (hl : ∀ t, -X ≤ t → t ≤ Y → Leads U Y (look t).val)
    {D : ℤ → ℤ → ℤ → Prop} (hD : ∀ a b c, |a| ≤ Far σ → |b| ≤ Far σ → |c| ≤ Far σ → D a b c) {L : ℤ → Prop} (hL : ∀ t, -X ≤ t → t ≤ Y → L t) :
    K7.locateS.Safe σ X Y pr p q look D (fun a => σ.Half a) L := by
  have t0 := far_top σ
  have f0 := far_pos (σ := σ)
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  have go : ∀ side, K7.firstS.Safe σ (DynLIS.CubeBlock.K7.testS X Y pr p q look side) (-X) (X + Y + 1).toNat fun x => K7.testS.Safe σ X Y pr p q look side x D (fun a => σ.Half a) L := fun side =>
    firstS_safe (U := U) (by rwa [abs_neg]) (by omega) hC fun t h1 h2 => test_safe hX hY hC hq (hl t h1 (by omega)) side hD (hL t h1 (by omega))
  refine ⟨by far, by far, go true, by far, by far, go false, ?_, ?_⟩
  · rintro _ rfl _ rfl h
    have := firstS_near (DynLIS.CubeBlock.K7.testS X Y pr p q look true) (-X) (X + Y + 1).toNat
    have := firstS_near (DynLIS.CubeBlock.K7.testS X Y pr p q look false) (-X) (X + Y + 1).toNat
    exact hL _ (by omega) (by omega)
  · rintro _ rfl _ rfl _
    have := firstS_near (DynLIS.CubeBlock.K7.testS X Y pr p q look false) (-X) (X + Y + 1).toNat
    far

/-- The ends of a span are at most `U`. -/
def Span.In (U : ℤ) (o : Span) : Prop := ∀ I, o = some I → |I.1| ≤ U ∧ |I.2| ≤ U

theorem locate7_near (hX : |X| ≤ U) (hY : |Y| ≤ U) (hl : ∀ t, -X ≤ t → t ≤ Y → Leads U Y (look t).val) : Span.In (U + 1) (DynLIS.CubeBlock.K7.locateS X Y pr p q look).val := by
  intro I e
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  have h1 := firstS_near (DynLIS.CubeBlock.K7.testS X Y pr p q look true) (-X) (X + Y + 1).toNat
  have h2 := firstS_near (DynLIS.CubeBlock.K7.testS X Y pr p q look false) (-X) (X + Y + 1).toNat
  simp only [DynLIS.CubeBlock.K7.locateS, val_bind, val_ite, val_pure] at e
  split_ifs at e with h
  obtain rfl := Option.some.inj e
  exact ⟨(hl _ (by omega) (by omega)).1, abs_le.2 ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

/-- **One wave.** -/
theorem wave_pass {a b : ℤ} (n : ℕ) (hX : |X| ≤ U) (hY : |Y| ≤ U) (ha : |a| ≤ U) (hb : |b| ≤ U) (hC : 2 * U + 4 ≤ Far σ) (hq : Calm σ (U + 1) q) : Own.wavePass σ n X Y pr p q a b := fun _ _ _ _ _ _ _ => by
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  exact locate7_safe hX hY hC hq (fun t h1 h2 => ⟨by simp only [val_bind, val_pure]; exact abs_le.2 (by omega), fun _ => ⟨ha, hb⟩⟩) (fun a b c h1 h2 h3 => ⟨half_in h1, half_in h2, half_in h3⟩) fun _ _ _ => trivial

theorem pass_near {a b : ℤ} (n : ℕ) (hX : |X| ≤ U) (hY : |Y| ≤ U) (ha : |a| ≤ U) (hb : |b| ≤ U) : Span.In (U + 1) (DynLIS.CubeBlock.K7.passS n X Y pr p q a b).val := by
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  exact locate7_near hX hY fun t h1 h2 => ⟨by simp only [val_bind, val_pure]; exact abs_le.2 (by omega), fun _ => ⟨ha, hb⟩⟩

/-! ### All sources, after cells have moved -/

/-- A cell that moves, or an interval of columns with a row: three numbers. -/
def Three (U : ℤ) (m : ℤ × ℤ × ℤ) : Prop := |m.1| ≤ U ∧ |m.2.1| ≤ U ∧ |m.2.2| ≤ U

theorem runs_mem {l : List (ℤ × ℤ × ℤ)} (h : ∀ m ∈ l, Three U m) : ∀ m ∈ (DynLIS.CubeBlock.K7.runsS l).val, Three U m := fun m hm => by
  simp only [DynLIS.CubeBlock.K7.runsS, val_bind, val_toArrayL, val_ofPair, List.mem_toArray] at hm
  exact h m ((msort_perm _ _ _).subset hm)

theorem both_mem {mv : List (ℤ × ℤ × ℤ)} (h : ∀ m ∈ mv, Three U m) : (∀ m ∈ (DynLIS.CubeBlock.K7.bothS mv).val.1, Three U m) ∧ ∀ m ∈ (DynLIS.CubeBlock.K7.bothS mv).val.2, Three U m := by
  simp only [DynLIS.CubeBlock.K7.bothS, val_bind, val_pure, val_mapL, val_filterL]
  constructor <;> refine runs_mem fun m hm => ?_ <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm <;> have t := h x (List.mem_filter.1 hx).1
  · exact ⟨t.2.1, t.2.2, t.1⟩
  · exact ⟨t.2.2, t.2.1, t.1⟩

theorem three_at (hC : 0 ≤ U) {a : DynLIS.CubeBlock.K7.Runs} (h : ∀ m ∈ a, Three U m) (i : ℕ) : Three U (a.getD i (0, 0, 0)) := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < a.size
  · rw [Array.getElem?_eq_getElem hi]; exact h _ (Array.getElem_mem hi)
  · rw [Array.getElem?_eq_none (not_lt.1 hi)]; exact ⟨by simpa using hC, by simpa using hC, by simpa using hC⟩

theorem lead_near (hY : |Y| ≤ U) {a b : DynLIS.CubeBlock.K7.Runs} (ha : ∀ m ∈ a, Three (U - 1) m) (hb : ∀ m ∈ b, Three (U - 1) m) (h0 : 1 ≤ U) {t : ℤ} (ht : |t| ≤ U) :
    Leads U Y (DynLIS.CubeBlock.K7.lookS Y a b t).val := by
  rw [abs_le] at hY ht
  have e : (DynLIS.CubeBlock.K7.lookS Y a b t).val = if (DynLIS.CubeBlock.K7.seekS a t).val < a.size then
      (max t ((a.getD (DynLIS.CubeBlock.K7.seekS a t).val (0, 0, 0)).2.1 + 1), (a.getD (DynLIS.CubeBlock.K7.seekS a t).val (0, 0, 0)).2.2 + 1,
        (b.getD (DynLIS.CubeBlock.K7.seekS b (max t ((a.getD (DynLIS.CubeBlock.K7.seekS a t).val (0, 0, 0)).2.1 + 1))).val (0, 0, 0)).2.2) else (Y + 1, 0, 0) := by
    unfold DynLIS.CubeBlock.K7.lookS
    rw [val_bind, val_bind, val_ite]
    rfl
  rw [e]
  have u := three_at (by omega) ha (DynLIS.CubeBlock.K7.seekS a t).val
  generalize a.getD (DynLIS.CubeBlock.K7.seekS a t).val (0, 0, 0) = x at u ⊢
  have v := three_at (by omega) hb (DynLIS.CubeBlock.K7.seekS b (max t (x.2.1 + 1))).val
  generalize b.getD (DynLIS.CubeBlock.K7.seekS b (max t (x.2.1 + 1))).val (0, 0, 0) = y at v ⊢
  have := abs_le.1 u.2.1; have := abs_le.1 u.2.2; have := abs_le.1 v.2.2
  by_cases h : (DynLIS.CubeBlock.K7.seekS a t).val < a.size
  · rw [ite_eq_left h]; exact ⟨abs_le.2 (by dsimp only; omega), fun _ => ⟨abs_le.2 (by dsimp only; omega), abs_le.2 (by dsimp only; omega)⟩⟩
  · rw [ite_eq_right h]; exact ⟨abs_le.2 (by dsimp only; omega), fun c => absurd (by dsimp only; omega) c⟩

theorem look7_safe (hY : |Y| ≤ U) {a b : DynLIS.CubeBlock.K7.Runs} (ha : ∀ m ∈ a, Three U m) (h1 : (a.size : ℤ) ≤ U) (h2 : (b.size : ℤ) ≤ U) (hC : 2 * U + 4 ≤ Far σ) (t : ℤ) : K7.lookS.Safe σ Y a b t := by
  have t0 := far_top σ
  have f0 := far_pos (σ := σ)
  rw [abs_le] at hY
  have u := three_at (by omega) ha (DynLIS.CubeBlock.K7.seekS a t).val
  have u1 := abs_le.1 u.2.1; have u2 := abs_le.1 u.2.2
  refine ⟨search_safe (σ := σ) (hi := a.size) (by omega) fun _ _ _ => trivial, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl _; far
  · rintro _ rfl _ _ rfl; exact search_safe (σ := σ) (hi := b.size) (by omega) fun _ _ _ => trivial
  · rintro _ rfl _; far
  · rintro _ rfl _; far

/-- **All sources**: `mv` are the moved cells. -/
theorem wave_edit {pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)} {src : List Point} {mv : List (ℤ × ℤ × ℤ)} (n : ℕ) (hX : |X| ≤ U) (hY : |Y| ≤ U) (h0 : 1 ≤ U) (hs : (src.length : ℤ) ≤ U) (hm : (mv.length : ℤ) ≤ U)
    (hv : ∀ m ∈ mv, Three (U - 1) m) (hC : 2 * U + 4 ≤ Far σ) (hq : Calm σ (U + 1) q) : Own.waveEdit σ n X Y pr src q mv := fun _ _ _ _ _ _ => by
  have t0 := far_top σ
  have f0 := far_pos (σ := σ)
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  have len : ∀ {f : ℤ × ℤ × ℤ → Bool} {g : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ}, ((mv.filter f).map g).length ≤ 2 ^ (σ.L - 1) := fun {f g} => by
    rw [List.length_map]
    have h1 : ((mv.filter f).length : ℤ) ≤ mv.length := by exact_mod_cast List.length_filter_le f mv
    have h2 : ((mv.filter f).length : ℤ) ≤ Top σ := by omega
    unfold Top at h2; exact_mod_cast h2
  refine ⟨⟨filterL_safe σ fun _ _ => trivial, ?_, ?_, filterL_safe σ fun _ _ => trivial, ?_, ?_⟩, ?_⟩
  · rintro _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl; rw [val_filterL, val_mapL]; exact lenL_safe σ len
  · rintro _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl; rw [val_filterL, val_mapL]; exact lenL_safe σ len
  · rintro _ rfl
    obtain ⟨m1, m2⟩ := both_mem hv
    obtain ⟨s1, s2⟩ := DynLIS.CubeBlock.K7.bothS_size mv
    have m1' : ∀ m ∈ (DynLIS.CubeBlock.K7.bothS mv).val.1, Three U m := fun m hm => ⟨(m1 m hm).1.trans (by omega), (m1 m hm).2.1.trans (by omega), (m1 m hm).2.2.trans (by omega)⟩
    refine ⟨fun X' Y' i l => X' = X ∧ Y' = Y ∧ (i : ℤ) + l.length ≤ U, ⟨rfl, rfl, by push_cast; omega⟩, ?_⟩
    rintro X' Y' i l ⟨rfl, rfl, h⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x xs rfl
      rw [List.length_cons] at h; push_cast at h
      exact locate7_safe hX hY hC hq (fun t h1 h2 => lead_near hY m1 m2 h0 (abs_le.2 (by omega))) (fun a b c h1 h2 h3 => ⟨half_in (abs_le.2 (by omega)), half_in h1, half_in h2, half_in h3⟩)
        fun t _ _ => look7_safe hY m1' (by omega) (by omega) hC t
    · rintro x xs rfl; rw [List.length_cons] at h; push_cast at h ⊢; exact ⟨rfl, rfl, by omega⟩
    · rintro x xs rfl; rw [List.length_cons] at h; push_cast at h; exact fit_nat (by push_cast; omega)

theorem each_near {pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)} (hX : |X| ≤ U) (hY : |Y| ≤ U) (hl : ∀ t, -X ≤ t → t ≤ Y → Leads U Y (look t).val) :
    ∀ (src : List Point) (i : ℕ), ∀ o ∈ (DynLIS.CubeBlock.K7.eachS X Y pr q look i src).val, Span.In (U + 1) o
  | [], i, o, h => by simp [DynLIS.CubeBlock.K7.eachS] at h
  | p :: ps, i, o, h => by
    simp only [DynLIS.CubeBlock.K7.eachS, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · exact locate7_near hX hY hl
    · exact each_near hX hY hl ps (i + 1) o h

theorem edit_near {pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)} {src : List Point} {mv : List (ℤ × ℤ × ℤ)} (n : ℕ) (hX : |X| ≤ U) (hY : |Y| ≤ U) (h0 : 1 ≤ U) (hv : ∀ m ∈ mv, Three (U - 1) m) :
    ∀ o ∈ (DynLIS.CubeBlock.K7.editS n X Y pr src q mv).val, Span.In (U + 1) o := by
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  obtain ⟨m1, m2⟩ := both_mem hv
  simp only [DynLIS.CubeBlock.K7.editS, val_bind]
  exact each_near hX hY (fun t h1 h2 => lead_near hY m1 m2 h0 (abs_le.2 (by omega))) src 0

end RangeLIS.Machine.BlocksSafe
