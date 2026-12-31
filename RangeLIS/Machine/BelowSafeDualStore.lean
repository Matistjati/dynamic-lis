import RangeLIS.Machine.BelowAskSpace
import RangeLIS.Machine.BelowStartStores

/-!
# One maximum fits into words (1): searches, and the store with lazy tags (`Vec`)

The numbers of a store are bounded as in `SizeVec.lean`: the readers of the initial function return at most `C₀`, the sums of tags on every path are at most `O`, the values at most `V` (`Fits O V`, `C₀ + O ≤ V`), and the ends
of the axis are at most `H` (`Within`). The setting has `4 (H + V) + 20 ≤ Far σ`.

* `both_safe`, `around_safe` and `both_near`, `around_near`: the searches of `StoreFindDefs.lean`, and where their results lie.
* `get_safe`, `start_safe`: from `BelowStartStores.lean`. `least_safe`, `firstLe_safe`, `lastLe_safe`, `add_safe` (of 1 or -1), `set_safe`.
* A place that is asked may be anywhere: it is only compared. The **last place of an interval** is not free: `least`, `add` and `set` compute the number after it. So its bound is a hypothesis.
* The least value on a part of the interval (domain `D1`) is asked only for ends up to `H + 2`. `BelowStart.vec_add` asks it for all ends; the gaps of a maximum do not have that, so `add` is proved here again, together with `set`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask.Max

open RangeLIS RangeLIS.BelowHalf Steps
open BlocksSafe (Far Top far_top far_pos fit fit_abs first_safe last_safe wide_safe mid_safe mid_near)
open BelowStart (Wd Wd.of)
open C.RangeLIS.BelowHalf C.DynLIS.CubeBlock
open RangeLIS.BelowHalf.Store (Cold Node Vec)

variable {σ : Setting} {H V O C₀ : ℤ} {C : Cold} {D0 : ℤ → Prop} {D1 : ℤ → ℤ → Prop}

/-! ### Searches, also in an empty interval that begins far away -/

/-- Only the last place has to be small, if the interval is empty. -/
theorem first_safe' {lo hi : ℤ} {p : ℤ → Steps Bool} {D : ℤ → Prop} (hB : 2 * H + 1 ≤ Top σ) (h1 : -H ≤ lo) (h2 : |hi| ≤ H) (hD : ∀ i, lo ≤ i → i ≤ hi → D i) : K3.first.Safe σ lo hi p D := by
  by_cases h : lo ≤ hi
  · exact first_safe hB (by rw [abs_le] at *; omega) h2 hD
  · refine ⟨fun l r => l = lo ∧ r = hi, ⟨rfl, rfl⟩, ?_⟩
    rintro l r ⟨rfl, rfl⟩
    exact ⟨fun c => absurd c h, fun c => absurd c h, fun c => absurd c h, fun c => absurd c h, fun c => absurd c h, fun c => absurd c h, fun c => absurd c h, fun c => absurd c h, fun _ => fit_abs (by rw [abs_le] at *; omega)⟩

theorem last_safe' {lo hi : ℤ} {p : ℤ → Steps Bool} {D : ℤ → Prop} (hB : 2 * H + 1 ≤ Top σ) (h1 : -H ≤ lo) (h2 : |hi| ≤ H) (hD : ∀ i, lo ≤ i → i ≤ hi → D i) : K3.last.Safe σ lo hi p D := by
  refine ⟨first_safe' hB h1 h2 hD, ?_⟩
  rintro _ rfl
  have := DynLIS.CubeBlock.K3.first_near (fun i => do let b ← p i; pure !b) lo hi
  exact fit_abs (by rw [abs_le] at *; omega)

/-- The two searches of `both`. -/
theorem both_safe {lo hi : ℤ} {p q : ℤ → Steps Bool} {D E : ℤ → Prop} (hB : 2 * H + 1 ≤ Top σ) (h1 : |lo| ≤ H) (h2 : |hi| ≤ H) (hD : ∀ i, |i| ≤ H → D i) (hE : ∀ i, |i| ≤ H → E i) :
    Store.both.Safe σ lo hi p q D E := by
  have : ∀ i, lo ≤ i → i ≤ hi → |i| ≤ H := fun i a b => by rw [abs_le] at *; omega
  exact ⟨first_safe' hB (neg_le_of_abs_le h1) h2 fun i a b => hD i (this i a b), last_safe' hB (neg_le_of_abs_le h1) h2 fun i a b => hE i (this i a b)⟩

theorem both_near {lo hi : ℤ} (p q : ℤ → Steps Bool) (h1 : |lo| ≤ H) (h2 : |hi| ≤ H) : |(Store.both lo hi p q).val.1| ≤ H + 1 ∧ |(Store.both lo hi p q).val.2| ≤ H + 1 := by
  have a := Dual.first_near p lo hi
  have b := Dual.last_near q lo hi
  simp only [Store.both, val_bind, val_pure]
  constructor <;> (rw [abs_le] at *; omega)

/-- The two searches of `around`: the end at the left may be far to the right, not to the left. -/
theorem around_safe {lo hi m : ℤ} {p : ℤ → Steps Bool} {D : ℤ → Prop} (hB : 2 * H + 1 ≤ Top σ) (h1 : -H ≤ lo) (h2 : |hi| ≤ H) (h3 : |m| ≤ H) (hD : ∀ i, D i) : Store.around.Safe σ lo hi m p D :=
  ⟨first_safe' hB h1 h3 fun i _ _ => hD i, last_safe' hB (neg_le_of_abs_le h3) h2 fun i _ _ => hD i⟩

theorem around_near {lo hi m : ℤ} (p : ℤ → Steps Bool) (h1 : -H ≤ lo) (h2 : |hi| ≤ H) (h3 : |m| ≤ H) : |(Store.around lo hi m p).val.1| ≤ H + 1 ∧ |(Store.around lo hi m p).val.2| ≤ H + 1 := by
  have a := Dual.first_near p lo m
  have b := Dual.last_near p m hi
  simp only [Store.around, val_bind, val_pure]
  constructor <;> (rw [abs_le] at *; omega)

/-! ### Reading -/

theorem far_le : Far σ ≤ Top σ := by have := far_top σ; have := far_pos (σ := σ); omega

theorem small_pos (hC : C.Small C₀) : 0 ≤ C₀ := (abs_nonneg _).trans (hC.1 0)

/-- The ends of the axis. -/
def Within (H : ℤ) (v : Vec) : Prop := |v.lo| ≤ H ∧ |v.hi| ≤ H

/-- **`Vec.get`**, at any place. -/
theorem get_safe (hT : 4 * (H + V) + 20 ≤ Far σ) (hC : C.Small C₀) (hV : C₀ + O ≤ V) {v : Vec} (hv : v.Fits O V) (hw : Within H v) (i : ℤ) (hD : D0 i) : Store.Vec.get.Safe σ C v i D0 D1 := by
  obtain ⟨h1, h2⟩ := hw
  have c0 := small_pos hC; have o0 := hv.pos; have := (abs_nonneg _).trans h1; have := far_pos (σ := σ)
  exact BelowStart.vec_get hC hV (by omega) hD (Wd.of (by omega)) (Wd.of (by rw [abs_le] at *; omega)) hv

/-- **`Vec.least`** on `l … h`. -/
theorem least_safe (hT : 4 * (H + V) + 20 ≤ Far σ) (hC : C.Small C₀) (hV : C₀ + O ≤ V) {v : Vec} (hv : v.Fits O V) (hw : Within H v) {l h : ℤ} (hh : |h| ≤ H + V + 2)
    (hD : ∀ a b, |a| ≤ H + 1 → |b| ≤ H + 1 → D1 (max l a) (min h (b - 1))) : Store.Vec.least.Safe σ C v l h D0 D1 := by
  have tp := far_le (σ := σ)
  obtain ⟨h1, h2⟩ := hw
  have H0 : 0 ≤ H := (abs_nonneg _).trans h1
  have c0 := small_pos hC; have o0 := hv.pos
  refine ⟨fit_abs (by rw [abs_le] at *; omega), fun l' h' t a b => l' = l ∧ h' = h ∧ |a| ≤ H + 1 ∧ |b| ≤ H + 1 ∧ ∃ s, t.Fits O V s, ⟨rfl, rfl, by omega, by rw [abs_le] at *; omega, 0, hv⟩, ?_⟩
  rintro l h t a b ⟨rfl, rfl, ha, hb, s, ht⟩
  have m := mid_safe (σ := σ) (B := H + 1) (by omega) ha hb
  have n := mid_near ha hb
  have sum : ∀ {k v : ℤ}, |s| ≤ O → |s + k + v| ≤ V → |k + v| ≤ O + V := fun h1 h2 => by rw [abs_le] at *; omega
  have lx : ∀ {k m' x y}, t = .tag k m' x y → |k + (Node.low C l h x a (DynLIS.CubeBlock.K3.mid a b)).val| ≤ O + V := by
    rintro k m' x y rfl; exact sum ht.1 (Node.low_size hC hV l h x _ _ _ ht.2.2.1)
  have ly : ∀ {k m' x y}, t = .tag k m' x y → |k + (Node.low C l h y (DynLIS.CubeBlock.K3.mid a b) b).val| ≤ O + V := by
    rintro k m' x y rfl; exact sum ht.1 (Node.low_size hC hV l h y _ _ _ ht.2.2.2)
  have px : ∀ {k m' x y}, t = .tag k m' x y → ∃ s, x.Fits O V s := by rintro k m' x y rfl; exact ⟨_, ht.2.2.1⟩
  have py : ∀ {k m' x y}, t = .tag k m' x y → ∃ s, y.Fits O V s := by rintro k m' x y rfl; exact ⟨_, ht.2.2.2⟩
  refine ⟨fun _ => fit_abs (by rw [abs_le] at *; omega), fun _ => hD a b ha hb, fun _ _ _ _ _ => fit_abs (by rw [abs_le] at *; omega), fun _ _ _ _ _ _ => m, fun _ _ _ _ e _ _ => ⟨rfl, rfl, ha, n, px e⟩,
    fun _ _ _ _ _ _ _ => m, ?_, fun _ _ _ _ _ _ _ => m, fun _ _ _ _ e _ _ _ => ⟨rfl, rfl, n, hb, py e⟩, fun _ _ _ _ _ _ _ _ => m, ?_, fun _ _ _ _ e _ _ _ => ⟨rfl, rfl, ha, n, px e⟩,
    fun _ _ _ _ _ _ _ _ => m, fun _ _ _ _ e _ _ _ => ⟨rfl, rfl, n, hb, py e⟩, fun _ _ _ _ _ _ _ _ => m, ?_⟩
  · rintro k m' x y e - - _ rfl; exact fit_abs ((lx e).trans (by omega))
  · rintro k m' x y e - - - _ rfl; exact fit_abs ((ly e).trans (by omega))
  · rintro k m' x y e - - - _ rfl _ rfl
    have a1 := lx e; have a2 := ly e
    exact fit_abs (by rw [abs_le] at *; omega)

/-- The least values that a search in `l … h` asks for. -/
theorem part_near {Y l h a b : ℤ} (hl : |l| ≤ Y + 2) (hh : |h| ≤ Y + 2) (ha : |a| ≤ Y + 1) (hb : |b| ≤ Y + 1) : |max l a| ≤ Y + 2 ∧ |min h (b - 1)| ≤ Y + 2 := by constructor <;> (rw [abs_le] at *; omega)

/-- **`Vec.firstLe`** on `l … h`; if the interval is not empty, its ends are at most `H + 2`. -/
theorem firstLe_safe (hT : 4 * (H + V) + 20 ≤ Far σ) (hC : C.Small C₀) (hV : C₀ + O ≤ V) {v : Vec} (hv : v.Fits O V) (hw : Within H v) {l h : ℤ} (h1 : -(H + V + 2) ≤ l) (hh : |h| ≤ H + V + 2)
    (hn : l ≤ h → |l| ≤ H + 2 ∧ |h| ≤ H + 2) (hD : ∀ a b, |a| ≤ H + 2 → |b| ≤ H + 2 → D1 a b) (c : ℤ) : Store.Vec.firstLe.Safe σ C v l h c D0 D1 := by
  have tp := far_le (σ := σ)
  have h0 := abs_nonneg h
  refine first_safe' (H := H + V + 2) (by omega) h1 hh fun i a b => ?_
  obtain ⟨n1, n2⟩ := hn (a.trans b)
  have ni : |i| ≤ H + 2 := by rw [abs_le] at *; omega
  exact least_safe hT hC hV hv hw (by rw [abs_le] at *; omega) fun x y hx hy => hD _ _ (part_near n1 ni hx hy).1 (part_near n1 ni hx hy).2

/-- **`Vec.lastLe`** on `l … h`. -/
theorem lastLe_safe (hT : 4 * (H + V) + 20 ≤ Far σ) (hC : C.Small C₀) (hV : C₀ + O ≤ V) {v : Vec} (hv : v.Fits O V) (hw : Within H v) {l h : ℤ} (h1 : -(H + V + 2) ≤ l) (hh : |h| ≤ H + V + 2)
    (hn : l ≤ h → |l| ≤ H + 2 ∧ |h| ≤ H + 2) (hD : ∀ a b, |a| ≤ H + 2 → |b| ≤ H + 2 → D1 a b) (c : ℤ) : Store.Vec.lastLe.Safe σ C v l h c D0 D1 := by
  have tp := far_le (σ := σ)
  have h0 := abs_nonneg h
  refine last_safe' (H := H + V + 2) (by omega) h1 hh fun i a b => ?_
  obtain ⟨n1, n2⟩ := hn (a.trans b)
  have ni : |i| ≤ H + 2 := by rw [abs_le] at *; omega
  exact least_safe hT hC hV hv hw hh fun x y hx hy => hD _ _ (part_near ni n2 hx hy).1 (part_near ni n2 hx hy).2

/-- What `firstLe` finds is in the interval. -/
theorem firstLe_mem {v : Vec} {l h c z : ℤ} (e : some z = (v.firstLe C l h c).val) : l ≤ z ∧ z ≤ h := by
  simp only [Vec.firstLe, val_bind, val_pure] at e
  split_ifs at e with k
  · cases e
    have := (Dual.first_near (fun i => do let m ← v.least C l i; return decide (m ≤ c)) l h).1
    exact ⟨by omega, k⟩

/-! ### Writing -/

/-- `whole` on a node with sums of tags `s` above it. -/
theorem node_whole_safe (hT : 4 * (H + V) + 20 ≤ Far σ) (hC : C.Small C₀) (hV : C₀ + O ≤ V) {set : Bool} {c a b s : ℤ} {t : Node} (hb : |b| ≤ H + 1) (ht : t.Fits O V s) (hc : set = false → |c| ≤ 1)
    (hD : D1 a (b - 1)) : Store.Node.whole.Safe σ C set c a b t D0 D1 := by
  have hT := hT.trans (far_le (σ := σ))
  have c0 := small_pos hC
  have o0 : 0 ≤ O := (abs_nonneg _).trans ht.above
  have H0 : -1 ≤ H := by have := abs_nonneg b; omega
  have hc : ¬ set = true → |c| ≤ 1 := fun h => hc (by simpa using h)
  refine ⟨fun _ _ => fit_abs (by rw [abs_le] at *; omega), fun _ _ => hD, ?_, ?_, ?_, ?_⟩
  · rintro h - _ rfl; have := hc h; have := hC.2 a (b - 1); exact fit_abs (by rw [abs_le] at *; omega)
  · rintro h v rfl; have := hc h; obtain ⟨h1, h2⟩ := ht; exact fit_abs (by rw [abs_le] at *; omega)
  · rintro h k m l r rfl; have := hc h; have h1 := ht.1; have h2 := ht.2.2.1.above; exact fit_abs (by rw [abs_le] at *; omega)
  · rintro h k m l r rfl; have := hc h; have h1 := ht.1; have h2 := ht.2.1; exact fit_abs (by rw [abs_le] at *; omega)

theorem node_top_safe (hT : 4 * (H + V) + 20 ≤ Far σ) (hV : 0 ≤ V) {a b : ℤ} {t : Node} (hb : |b| ≤ H + 1) (hD : D1 a (b - 1)) : Store.Node.top.Safe σ C t a b D0 D1 :=
  ⟨fun _ => fit_abs (by have := far_le (σ := σ); have := abs_nonneg b; rw [abs_le] at *; omega), fun _ => hD⟩

/-- One change of a node, `add` or `set`. `c` is the number that is handed down. -/
theorem node_edit_safe (hT : 4 * (H + V) + 20 ≤ Far σ) (hC : C.Small C₀) (hV : C₀ + O ≤ V) {set : Bool} {l h c a b s : ℤ} {d : ℕ} {t : Node} (hh : |h| ≤ H + V + 2) (ha : |a| ≤ H + 1) (hb : |b| ≤ H + 1)
    (ht : t.Fits O V s) (h1 : set = false → |c| ≤ 1) (h2 : set = true → |s + c| ≤ V) (hD : ∀ a b, |a| ≤ H + 1 → |b| ≤ H + 1 → D1 a (b - 1)) : Store.Node.edit.Safe σ C set l h d c a b t D0 D1 := by
  have tp := far_le (σ := σ)
  have c0 := small_pos hC
  have o0 : 0 ≤ O := (abs_nonneg _).trans ht.above
  have H0 : -1 ≤ H := by have := abs_nonneg b; omega
  refine ⟨fun st l' h' _ c a b t => st = set ∧ l' = l ∧ h' = h ∧ |a| ≤ H + 1 ∧ |b| ≤ H + 1 ∧ (set = false → |c| ≤ 1) ∧ ∃ s, t.Fits O V s ∧ (set = true → |s + c| ≤ V), ⟨rfl, rfl, rfl, ha, hb, h1, s, ht, h2⟩, ?_⟩
  clear ht h1 h2 ha hb
  rintro set l h d c a b t ⟨rfl, rfl, rfl, ha, hb, h1, s, ht, h2⟩
  have m := mid_safe (σ := σ) (B := H + 1) (by omega) ha hb
  have n := mid_near ha hb
  have w : Store.Node.whole.Safe σ C set c a b t D0 D1 := node_whole_safe hT hC hV hb ht h1 (hD a b ha hb)
  obtain ⟨fl, fr⟩ := Node.tagOf_fits ht
  have down : |t.tagOf| ≤ 2 * O := by have := fl.above; have := ht.above; rw [abs_le] at *; omega
  have minus : set = true → σ.fits (c - t.tagOf) = true := fun e => by have := h2 e; have := fl.above; exact fit_abs (by rw [abs_le] at *; omega)
  have c1 : set = false → |if set = true then c - t.tagOf else c| ≤ 1 := by rintro rfl; simpa using h1 rfl
  have c2 : set = true → |s + t.tagOf + if set = true then c - t.tagOf else c| ≤ V := by
    rintro rfl; have := h2 rfl; simp only [ite_true]; rwa [show s + t.tagOf + (c - t.tagOf) = s + c by ring]
  have new : ∀ (e : ℕ) (a b : ℤ) (x : Node), x.Fits O V (s + t.tagOf) → ((x.edit C set l h e (if set = true then c - t.tagOf else c) a b).val).Fits (O + 1) (V + 1) (s + t.tagOf) := by
    intro e a b x hx
    cases set with
    | false => exact (Node.edit_add hC hV l h _ e a b _ x hx).mono (by have := c1 rfl; omega) (by have := c1 rfl; omega)
    | true => exact (Node.edit_set hC hV l h e _ a b _ x hx (c2 rfl)).mono (by omega) (by omega)
  refine ⟨fun _ _ => w, fun _ _ _ => fit_abs (by rw [abs_le] at *; omega), fun _ _ _ _ => w, fun _ _ _ _ => ⟨rfl, rfl, rfl, ha, n, c1, _, fl, c2⟩, fun _ _ _ _ => minus, fun _ _ _ _ => m,
    fun _ _ _ _ => ⟨rfl, rfl, rfl, n, hb, c1, _, fr, c2⟩, fun _ _ _ _ => minus, fun _ _ _ _ => m, fun _ _ _ _ => m, fun _ _ _ _ _ _ => node_top_safe hT (by omega) n (hD _ _ ha n), fun _ _ _ _ => m,
    fun _ _ _ _ _ _ => node_top_safe hT (by omega) hb (hD _ _ n hb), ?_⟩
  rintro e - - - _ rfl _ rfl _ rfl _ rfl
  have x := Node.top_size hC (V := V + 1) (by omega) (new e a (DynLIS.CubeBlock.K3.mid a b) _ fl) a (DynLIS.CubeBlock.K3.mid a b)
  have y := Node.top_size hC (V := V + 1) (by omega) (new e (DynLIS.CubeBlock.K3.mid a b) b _ fr) (DynLIS.CubeBlock.K3.mid a b) b
  have z := ht.above
  exact fit_abs (by rw [abs_le] at *; omega)

/-- **`Vec.add`** of one more or one less on `l … h`. -/
theorem add_safe (hT : 4 * (H + V) + 20 ≤ Far σ) (hC : C.Small C₀) (hV : C₀ + O ≤ V) {v : Vec} (hv : v.Fits O V) (hw : Within H v) (l : ℤ) {h c : ℤ} (hh : |h| ≤ H + V + 2) (hc : |c| ≤ 1)
    (hD : ∀ a b, |a| ≤ H + 2 → |b| ≤ H + 2 → D1 a b) : Store.Vec.add.Safe σ C v l h c D0 D1 := by
  have tp := far_le (σ := σ)
  obtain ⟨h1, h2⟩ := hw
  have H0 : 0 ≤ H := (abs_nonneg _).trans h1
  have c0 := small_pos hC; have o0 := hv.pos
  exact ⟨fit_abs (by rw [abs_le] at *; omega), node_edit_safe hT hC hV hh (by omega) (by rw [abs_le] at *; omega) hv (fun _ => hc) (fun h => by simp at h) fun a b ha hb => hD _ _ (by omega) (by rw [abs_le] at *; omega)⟩

/-- **`Vec.set`** to `c` on `l … h`. -/
theorem set_safe (hT : 4 * (H + V) + 20 ≤ Far σ) (hC : C.Small C₀) (hV : C₀ + O ≤ V) {v : Vec} (hv : v.Fits O V) (hw : Within H v) (l : ℤ) {h c : ℤ} (hh : |h| ≤ H + V + 2) (hc : |c| ≤ V)
    (hD : ∀ a b, |a| ≤ H + 2 → |b| ≤ H + 2 → D1 a b) : Store.Vec.set.Safe σ C v l h c D0 D1 := by
  have tp := far_le (σ := σ)
  obtain ⟨h1, h2⟩ := hw
  have H0 : 0 ≤ H := (abs_nonneg _).trans h1
  have c0 := small_pos hC; have o0 := hv.pos
  exact ⟨fit_abs (by rw [abs_le] at *; omega), node_edit_safe hT hC hV hh (by omega) (by rw [abs_le] at *; omega) hv (fun h => by simp at h) (fun _ => by rwa [zero_add]) fun a b ha hb => hD _ _ (by omega) (by rw [abs_le] at *; omega)⟩

theorem start_safe {lo hi : ℤ} (h1 : |lo| ≤ Far σ) (h2 : |hi| ≤ Far σ) : Store.Vec.start.Safe σ lo hi := BelowStart.vec_start (Wd.of h1) (Wd.of h2)

end RangeLIS.Machine.Below.Ask.Max
