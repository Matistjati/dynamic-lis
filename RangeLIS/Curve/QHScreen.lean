import RangeLIS.Curve.QHServed
import RangeLIS.Curve.QHLog
import RangeLIS.Curve.QNestGood
import RangeLIS.Curve.QNestTest
import RangeLIS.Curve.TMild

/-!
# (17) for one leg of a high cell, between two dates of one period

**Paper:** `lem:row-screen`, `cor:row-long`.

`Good.screen`: `Flank.screen` is right for the difference of the true scores of the names at the last cut; at most `≲ a` flags for `a` events of the span between the two dates; a member of a list for `≲ 1`, and once
`≲ (1 + g + F) (D + 1) + Σ_G P'_G`, with the `D` events of the period and the loads of the groups at three dates: the start of the period and the two tested ones.
Every hypothesis of `nestScreenGood` comes from `Flank.Good` or from the claims of the groups; nothing is left open.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.BelowHalf.Store (tableGood)
open RangeLIS.BelowHalf.Meet (Shape)
open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Linked)
open RangeLIS.Curve.Low (scores)
open RangeLIS.Curve.Pass (nestScreenGood levels test_looser)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (lg_mono)

/-- The price of one read: of a table, a log, a stored profile, a claim. -/
def reads (n K κ₀ : ℕ) : ℕ := K + tableGood.1.unit (16 * n) 0 + κ₀ + (4 * Little.Log.price.1.unit n 0 + 1)

/-- A number above all lengths. -/
def longest (n B : ℕ) : ℕ := (B + 1) * n + 2 ^ bits n

/-- The factor of the recursion of P5. -/
def depthC (n B K : ℕ) : ℕ := levels (longest n B) (B + 1) * (K + 1) * (K + 1)

/-- **The constant of a screen**: a power of the logarithm and of `K`, `κ₀` (`screenC_mild`). -/
def screenC (n B K κ₀ : ℕ) : ℕ := 40 * (nestScreenGood.1.unit (longest n B) (reads n K κ₀) + 1) ^ 2 * depthC n B K ^ 2 * (B + 1) ^ 2 * (K + 1)

theorem linked_last : ∀ {L : List Role} {c z : ℤ}, Linked c L z → z ∈ c :: L.map Role.y
  | [], _, _, h => by rw [show _ = _ from h]; exact List.mem_cons_self
  | _ :: _, _, _, h => List.mem_cons_of_mem _ (linked_last h.2)

theorem levels_mono (n : ℕ) {m m' : ℕ} (h : m ≤ m') : levels n m ≤ levels n m' := Nat.pow_le_pow_right (by omega) h

theorem levels_pos (n m : ℕ) : 1 ≤ levels n m := Nat.pow_pos (by omega)

theorem two_bits (n : ℕ) : 8 * n + 8 < 2 ^ bits n := by
  have : NN n ≤ 2 ^ bits n := Nat.le_pow_clog (by norm_num) _
  unfold NN at this; omega

theorem bits_longest (n B : ℕ) : bits n ≤ lg (longest n B) := by
  have h1 : 2 ^ bits n ≤ longest n B + 2 := by unfold longest; omega
  have : bits n ≤ Nat.log 2 (longest n B + 2) := Nat.le_log_of_pow_le (by norm_num) h1
  exact this.trans (Nat.le_succ _)

/-- The arithmetic of the price: `m ≤ B + 1` levels. -/
theorem screen_price {u u' y y' m b w f D K s t : ℕ} (hm : m ≤ b) (hy : y ≤ y') (hb : 1 ≤ b) (hu : u ≤ u') (h1 : 1 ≤ y') (ht : t ≤ K * s) :
    40 * u ^ 2 * y ^ 2 * m * ((1 + w + m * f) * (D + 1)) + u ^ 2 * (y * (K * s) + t) ≤ 40 * u' ^ 2 * y' ^ 2 * b ^ 2 * (K + 1) * ((1 + w + f) * (D + 1) + s) := by
  have a1 : 1 + w + m * f ≤ b * (1 + w + f) := by nlinarith [Nat.mul_le_mul_right f hm]
  have a2 : 40 * u ^ 2 * y ^ 2 * m * ((1 + w + m * f) * (D + 1)) ≤ 40 * u' ^ 2 * y' ^ 2 * b ^ 2 * ((1 + w + f) * (D + 1)) := by
    calc _ ≤ 40 * u' ^ 2 * y' ^ 2 * b * ((b * (1 + w + f)) * (D + 1)) := by gcongr
      _ = _ := by ring
  have a3 : y * (K * s) + t ≤ 2 * y' ^ 2 * (K * s) := by
    have : y * (K * s) ≤ y' ^ 2 * (K * s) := Nat.mul_le_mul_right _ (hy.trans (Nat.le_self_pow (by norm_num) _))
    have : K * s ≤ y' ^ 2 * (K * s) := Nat.le_mul_of_pos_left _ (Nat.pow_pos h1)
    nlinarith
  have b1 : 1 ≤ b ^ 2 := Nat.pow_pos hb
  have a4 : u ^ 2 * (y * (K * s) + t) ≤ 40 * u' ^ 2 * y' ^ 2 * b ^ 2 * (K * s) := by
    calc _ ≤ u' ^ 2 * (2 * y' ^ 2 * (K * s)) := Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) a3
      _ = 2 * u' ^ 2 * y' ^ 2 * 1 * (K * s) := by ring
      _ ≤ 40 * u' ^ 2 * y' ^ 2 * b ^ 2 * (K * s) := by gcongr; norm_num
  calc _ ≤ _ := Nat.add_le_add a2 a4
    _ ≤ 40 * u' ^ 2 * y' ^ 2 * b ^ 2 * ((1 + w + f) * (D + 1)) * (K + 1) + 40 * u' ^ 2 * y' ^ 2 * b ^ 2 * s * (K + 1) := by
        refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos K)) ?_
        rw [Nat.mul_assoc (_ * b ^ 2) s, Nat.mul_comm s]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ K))
    _ = _ := by ring

/-- The other two places of the constant. -/
theorem screen_const {u y y' m b K a : ℕ} (hm : m ≤ b) (hy : y ≤ y') (hb : 1 ≤ b) (h1 : 1 ≤ y') : u ≤ 40 * (u + 1) ^ 2 * y' ^ 2 * b ^ 2 * (K + 1) ∧ 5 * y * (m * a) ≤ 40 * (u + 1) ^ 2 * y' ^ 2 * b ^ 2 * (K + 1) * a := by
  have b1 : 1 ≤ b ^ 2 := Nat.pow_pos hb
  have y1 : 1 ≤ y' ^ 2 := Nat.pow_pos h1
  constructor
  · calc u ≤ 1 * (u + 1) ^ 2 * 1 * 1 * 1 := by nlinarith
      _ ≤ _ := by gcongr <;> omega
  · calc 5 * y * (m * a) ≤ 5 * y' ^ 2 * (b ^ 2 * a) := by gcongr; exacts [hy.trans (Nat.le_self_pow (by norm_num) _), hm.trans (Nat.le_self_pow (by norm_num) _)]
      _ = 5 * 1 ^ 2 * y' ^ 2 * b ^ 2 * 1 * a := by ring
      _ ≤ _ := by gcongr <;> omega

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D K : ℕ} {F : Flank A} {tms : ℕ → ℕ} {N : Num} {scr : Role → Script A}

namespace Flank

/-- The names, and for each the exits at the last cut. -/
def shape (F : Flank A) : Shape := ⟨F.n₀, F.n₁ + 1, F.J.e + 1, fun i => (F.at_ i).2⟩

/-- The loads of all groups at a date. -/
def loads (Z : Spec A) (W : Truth) (F : Flank A) (scr : Role → Script A) (t : ℕ) : ℕ := (F.net.roles.map (F.load Z W scr t)).sum

/-- **(17) for boxes.** -/
theorem Good.screen (h : F.Good Z W p k κ₀ B fan tms D) (hW : W.Ok B) (hT : F.Team N K Z W p k κ₀ (tableGood.1.unit (16 * W.n) 0) tms D scr) (hf : 1 ≤ fan ∧ fan ≤ W.n)
    {m u t : ℕ} (hu : F.Within tms D m u) (ht : F.Within tms D m t) (hut : u ≤ t) :
    let S := F.shape
    let G := gap fun s => F.kept W (if s then t else u) F.J.b
    let C := screenC W.n B K κ₀
    let a := (F.J.own W u t).length
    let ρ := C * ((1 + F.net.width + fan) * ((F.J.own W (tms m) t).length + 1) + (F.loads Z W scr (tms m) + F.loads Z W scr u + F.loads Z W scr t))
    (F.screen (bits W.n) (tms m) u t).Good (rect S F.J.d) (wide S G) C (C * a) ρ ∧ (F.screen (bits W.n) (tms m) u t).Good S G C (C * a) ρ := by
  intro S G C a ρ
  have hπ : F.J.D₀ ≤ tms m := by rw [← h.dates.1]; obtain ⟨_, l⟩ := h.log; exact l.mono.monotone (Nat.zero_le m)
  have later : (F.field W (tms m) u).later (evsAt W.X W.n W.es F.J.g u t) = F.field W (tms m) t := by
    show (⟨_, _, _, _, evsAt _ _ _ _ _ _ ++ _⟩ : Pass.Field) = ⟨_, _, _, _, _⟩
    rw [← Place.evs_split hu.since hut]; rfl
  have at_ : ∀ s : Bool, (F.field W (tms m) u).at_ (evsAt W.X W.n W.es F.J.g u t) s = F.field W (tms m) (if s then t else u) := fun s => by
    cases s
    · rfl
    · exact later
  have wit : ∀ s : Bool, F.Within tms D m (if s then t else u) := fun s => by cases s; exacts [hu, ht]
  have now : ∀ s : Bool, ((F.field W (tms m) u).at_ (evsAt W.X W.n W.es F.J.g u t) s).now = F.J.file W (if s then t else u) := fun s => by
    rw [at_]; exact (Low.file_run hW.one hW.run (wit s).since).2.2.symm
  have hn := two_bits W.n
  have hb := bits_longest W.n B
  have lab := h.place.1.labels
  have nm := h.names
  have ln : W.n ≤ longest W.n B := by unfold longest; nlinarith
  obtain ⟨sl, slc⟩ := h.slots (hπ.trans hu.since) hut ht.now
  have own : (F.evs.between u t).val = (F.field W (tms m) u).slots (evsAt W.X W.n W.es F.J.g u t) F.J.a F.J.b := sl
  have len : (F.evs.between u t).val.length = a := by rw [sl, List.length_map]
  have size : a ≤ W.n := by
    obtain ⟨day, slot, l, -, e⟩ := h.evs
    have e := congrArg List.length e
    simp only [List.length_map, List.length_range'] at e
    have := l.few
    rw [Place.dated_split (hπ.trans hu.since) (hut.trans ht.now), Place.dated_split hut ht.now, List.length_append, List.length_append] at e
    have q : a = (F.J.dated W u t).length := by rw [← List.length_map (f := Prod.snd), Place.dated_own hut (hπ.trans hu.since)]
    omega
  have net := Pass.netGood (F.field W (tms m) t) F.m fan F.net F.J.a F.J.b F.n₀ F.n₁ (h.field_good hW ht.since) h.tree_at h.below.1 h.below.2
  have r1 : K ≤ reads W.n K κ₀ := by unfold reads; omega
  have r2 : K + tableGood.1.unit (16 * W.n) 0 + κ₀ ≤ reads W.n K κ₀ := by unfold reads; omega
  have r3 : 4 * Little.Log.price.1.unit W.n 0 + 1 ≤ reads W.n K κ₀ := by unfold reads; omega
  set PG : Role → ℕ := fun r => K * (F.load Z W scr (tms m) r + F.load Z W scr u r + F.load Z W scr t r) with hPG
  set PR : Role → ℕ := fun r => K * (F.load Z W scr u r + F.load Z W scr t r) with hPR
  have served : ∀ s : Bool, F.net.Served ((F.field W (tms m) u).at_ (evsAt W.X W.n W.es F.J.g u t) s) (note Z W scr (if s then t else u)) (reads W.n K κ₀) K (F.desk (tms m) (if s then t else u)) PG := fun s => by
    rw [at_]
    refine Pass.Nest.Served.of_roles h.tree_at fun r hr w q1 q2 q3 q4 => (hT.desk h hW (wit s) hr q1 q2 q3 q4).looser r2 (Nat.mul_le_mul_left _ ?_)
    cases s
    · show _ + F.load Z W scr u r ≤ _; omega
    · show _ + F.load Z W scr t r ≤ _; omega
  have res := nestScreenGood.2 (Notes ℕ) (F.field W (tms m) u) (evsAt W.X W.n W.es F.J.g u t) (fun s => F.tools (tms m) (if s then t else u)) (fun s => note Z W scr (if s then t else u)) PG PR
    (F.scoreT (tms m) F.J.b) (F.evs.between u t) (F.net₆ (bits W.n) (tms m) u t).raw (reads W.n K κ₀) K (K + 1) (longest W.n B) (bits W.n) (bits W.n) (bits W.n) F.m fan F.net F.J.a F.J.b F.n₀ F.n₁
    ⟨hf.1, h.sizes.1.1, Nat.succ_pos K⟩ (by rw [later]; exact h.field_good hW ht.since) h.tree_at h.below.1 h.below.2 nm.1
    (fun s => ⟨⟨rfl, rfl⟩, fun i _ _ => ⟨rfl, by show 1 ≤ _; omega⟩⟩) served
    ⟨by show F.J.e - F.J.d < _; zify at hn; omega, by omega⟩ ⟨by show F.n₁ + F.J.e - (F.n₀ + F.J.d) + 1 < _; zify at hn; omega, by omega⟩ ⟨by have := h.sizes.2; omega, by omega, by omega⟩
    (fun i j i1 i2 j1 j2 => by
      obtain ⟨s1, s2⟩ := h.score m hu.le i i1 i2 F.J.b (linked_last (net.route i i1 i2)) j j1 j2
      exact ⟨s1, s2.trans (by omega)⟩)
    ⟨own, by rw [len]; exact slc.trans (Nat.mul_le_mul_right _ r3)⟩
    (by rw [len]; unfold longest; have := Nat.mul_le_mul h.sizes.1.2 size; omega)
  rw [show (fun s => ((F.field W (tms m) u).at_ (evsAt W.X W.n W.es F.J.g u t) s).now) = fun s => F.J.file W (if s then t else u) from funext now, len, later] at res
  have ownc : ∀ r : Role, (F.field W (tms m) u).own (evsAt W.X W.n W.es F.J.g u t) r = ((F.spot r).own W u t).length := fun r => List.countP_eq_length_filter
  have cnt : (F.field W (tms m) t).count F.J.a F.J.b = (F.J.own W (tms m) t).length := List.countP_eq_length_filter
  have sub : ∀ X : List ℤ, (((F.net.net (F.field W (tms m) u) F.J.b F.n₀ F.n₁).touched X).map PR).sum ≤ (F.net.roles.map PR).sum := fun X => ((List.filter_sublist).map _).sum_le_sum fun _ _ => Nat.zero_le _
  obtain ⟨-, g1, g2⟩ := res fun r hr => test_looser (hT.test (hπ.trans hu.since) hut ht.now (List.mem_of_mem_filter hr)) (by rw [ownc]; exact Nat.mul_le_mul_right _ (Nat.le_succ K)) (by nlinarith) (by
    rw [ownc]
    have e : K * (((F.spot r).own W u t).length + 1) + PR r ≤ (reads W.n K κ₀ + 1) * (K * (((F.spot r).own W u t).length + 1) + PR r) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact e.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ K)) _)))
  have sums : (F.net.roles.map PG).sum = K * (F.loads Z W scr (tms m) + F.loads Z W scr u + F.loads Z W scr t) := by
    rw [hPG]; unfold Flank.loads
    induction F.net.roles with
    | nil => simp
    | cons r R ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have sumr : (F.net.roles.map PR).sum ≤ K * (F.loads Z W scr (tms m) + F.loads Z W scr u + F.loads Z W scr t) := by
    rw [← sums]; exact List.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (by omega)
  have dc : levels (longest W.n B) F.m * (K + 1) * (K + 1) ≤ depthC W.n B K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (levels_mono _ h.sizes.1.2))
  have d1 : 1 ≤ depthC W.n B K := Nat.mul_pos (Nat.mul_pos (levels_pos _ _) (Nat.succ_pos K)) (Nat.succ_pos K)
  obtain ⟨c1, c2⟩ := screen_const (u := nestScreenGood.1.unit (longest W.n B) (reads W.n K κ₀)) (K := K) (a := a) h.sizes.1.2 dc (Nat.succ_pos B) d1
  have c3 := screen_price (u := nestScreenGood.1.unit (longest W.n B) (reads W.n K κ₀)) (w := F.net.width) (f := fan) (D := (F.J.own W (tms m) t).length) h.sizes.1.2 dc (Nat.succ_pos B) (Nat.le_succ _) d1 ((sub (F.evs.between u t).val).trans sumr)
  rw [cnt] at g1 g2
  unfold Pass.Nest.allow at g1 g2
  rw [sums] at g1 g2
  exact ⟨g1.looser c1 c2 c3, g2.looser c1 c2 c3⟩

end Flank

end RangeLIS.Curve.Ind.Tall
