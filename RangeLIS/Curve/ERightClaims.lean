import RangeLIS.Curve.ERightPar

/-!
# E1–E4: the claims of the root in the form of `Rates.outer`

**Paper:** `lem:query`, `lem:assignments`, `sec:left`, `lem:pick`, `lem:right`.

* `Epoch.Claims.mono`: a larger power of the logarithm.
* `Epoch.Claims.narrow`: E3 for `1/2 ≤ α`: with at most `S²` records no crossing is large, so the claims hold with `J = S` and `P_C = 0`.
* `Kh_pow`, `bits_le`: `K_h` of (34a) is a fixed power of the logarithm.
* **`top_holds`**: the first half of `outermost`: the induction hypothesis for the outermost group; `root_shows`: its scores are those of the file.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open DynLIS.CubeOuter (lg)
open RangeLIS.PaperText.Below (bits NN)

/-! ### Larger logarithms -/

theorem Points.mono {f : List (ℤ × ℤ) → Steps (List ℤ)} {M : BelowHalf.Meet.Mat} {ok : ℤ → ℤ → Prop} {κ κ' P : ℕ} (h : Points f M ok κ (κ * P)) (hk : κ ≤ κ') : Points f M ok κ' (κ' * P) := fun L h1 h2 =>
  ⟨(h L h1 h2).1, (h L h1 h2).2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul_right _ hk))⟩

theorem Door.Good.mono {Q : Door} {G : History} {s S K K' J q : ℕ} {PC : Term → ℕ} (h : Q.Good G s S PC K J q) (hk : K ≤ K') : Q.Good G s S PC K' J q := ⟨fun x j h1 h2 h3 => by
  obtain ⟨c, g, hg, ht, ho, m⟩ := h.find x j h1 h2 h3
  refine ⟨c.trans hk, g, hg, ht, ho, ?_⟩
  generalize (Q.find x j).val = o at *
  obtain ⟨t, k⟩ := o
  cases k with
  | direct => exact ⟨m.1, m.2.trans hk⟩
  | low => exact ⟨m.1, m.2.mono hk⟩
  | few =>
    obtain ⟨m1, m2, ps, A, B, m3, m4⟩ := m
    exact ⟨m1.trans hk, m2.trans hk, ps, A, B, m3, fun l hl => ⟨(m4 l hl).1, (m4 l hl).2.trans (Nat.mul_le_mul_right _ hk)⟩⟩
  | high =>
    obtain ⟨m0, m1, m2, ps, A, B, m3, m4⟩ := m
    refine ⟨m0, m1.trans hk, m2.trans hk, ps, A, B, m3, fun l hl => ?_⟩
    obtain ⟨⟨a, b, c⟩, d, e⟩ := m4 l hl
    exact ⟨⟨a, b.trans (Nat.mul_le_mul_right _ hk), c.trans (Nat.mul_le_mul_right _ hk)⟩, d.mono hk, e.mono hk⟩⟩

theorem Epoch.Claims.mono {e : Epoch} {n S E J Ep q K K' : ℕ} (h : e.Claims n S E J Ep q K) (hk : K ≤ K') : e.Claims n S E J Ep q K' where
  good := h.good
  ruled := h.ruled.imp fun _ a => ⟨a.1, a.2.trans (Nat.mul_le_mul_right _ hk)⟩
  start := h.start
  levels := h.levels.trans hk
  prices := ⟨fun s g hg => (h.prices.born s g hg).trans (Nat.mul_le_mul_right _ hk), fun g v hv => (h.prices.fin g v hv).trans (Nat.mul_le_mul_right _ hk)⟩
  inner := by
    obtain ⟨δ, ρ, U, M, ⟨a, b, c, d⟩, i⟩ := h.inner
    exact ⟨δ, ρ, U, M, ⟨a.trans (Nat.mul_le_mul_right _ hk), b.trans (Nat.mul_le_mul_right _ hk), c.trans (Nat.mul_le_mul_right _ hk), d.trans hk⟩, i⟩
  paid := h.paid
  priced := ⟨fun s g hg hl => (h.priced.few s g hg hl).trans hk, fun s g hg hl C hC => (h.priced.price s g hg hl C hC).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))⟩
  door t ht := (h.door t ht).mono hk

/-! ### No large crossing -/

/-- The same epoch with other prices for the statements. -/
def Epoch.free (e : Epoch) : Epoch := { e with PC := fun _ => 0 }

/-- **E3 for `1/2 ≤ α`**: "all crossings stay small".  Then the numbers of the large ones do not matter. -/
theorem Epoch.Claims.narrow {e : Epoch} {n S E J Ep q K : ℕ} (h : e.Claims n S E J Ep q K) (hE : n + E ≤ S ^ 2) : e.free.Claims n S E S 1 q K where
  good := h.good
  ruled := h.ruled
  start := h.start
  levels := h.levels
  prices := h.prices
  inner := h.inner
  paid := h.paid
  priced := ⟨h.priced.few, fun s g hg hl C hC => by simp [Epoch.free]⟩
  door t ht := ⟨fun x j h1 h2 h3 => by
    obtain ⟨c, g, hg, hC, ho, m⟩ := (h.door t ht).find x j h1 h2 h3
    refine ⟨c, g, hg, hC, ho, ?_⟩
    have no : g.dom.Small := by
      by_contra hl
      obtain ⟨w, hw⟩ := h.good
      obtain ⟨Qs, hr, -⟩ := h.ruled
      have a1 := hr.large t g hg hl
      have a2 := held_le_card (e.recs g.birth) g.dom
      have a3 := records_le hr g.birth
      have a4 := hw.birth_le hg
      have a5 := h.start
      omega
    unfold Epoch.free
    dsimp only at m ⊢
    generalize ((e.door t).find x j).val = o at *
    obtain ⟨u, k⟩ := o
    cases k with
    | direct => exact m
    | low => exact absurd no m.1
    | few => exact m
    | high => exact absurd no m.1⟩

/-! ### The logarithms -/

theorem bits_le (n : ℕ) : bits n ≤ 7 * lg n := by
  have h : n + 1 < 2 ^ lg n := by
    have : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
    change n + 1 < 2 ^ (Nat.log 2 (n + 2) + 1)
    omega
  have h1 : 1 ≤ lg n := Nat.le_add_left _ _
  have h2 : NN n ≤ 2 ^ (6 + lg n) := by
    rw [pow_add]; unfold NN
    have : (2 : ℕ) ^ 6 = 64 := by norm_num
    omega
  have : bits n ≤ 6 + lg n := Nat.clog_le_of_le_pow h2
  omega

theorem Kh_pow (b : ℕ) : ∀ h, ∃ e, ∀ L, Ind.Kh L b h = (2 * L) ^ e
  | 0 => ⟨b, fun _ => rfl⟩
  | h + 1 => by
    obtain ⟨e, he⟩ := Kh_pow b h
    exact ⟨b + e * b, fun L => by rw [Ind.Kh, he, ← pow_mul, ← pow_add]⟩

theorem bits_pow (n e : ℕ) : (2 * bits n) ^ e ≤ 14 ^ e * lg n ^ e := by
  rw [← mul_pow]; exact Nat.pow_le_pow_left (by have := bits_le n; omega) e

end RangeLIS.Curve.Rates

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (bits)

variable {B : ℕ} {p : Par} {U : Num} {h κ₀ K E k N : ℕ} {A : Maker} {Z : Spec A} {W : Truth} {st : Stage}

/-! ### The outermost group -/

/-- **The induction hypothesis for the outermost group**, as in `outermost`. -/
theorem top_holds {Φ : Step} {Ψ : Sense Φ} (P : Parts B Φ Ψ) : ∃ b : ℕ, ∀ (p : Par) (o : Maker) (z : Spec o) (st : Stage) (h : ℕ), 1 ≤ bits p.n → p.Ok ((2 * bits p.n) ^ b) → p.n < p.F ^ B → st.Ok p ((2 * bits p.n) ^ b) →
    (∀ k, st.high = some k ∨ st.low = some k → k.1 = h) → ∃ κ₀, Holds B p st.N st.top κ₀ (Kh (bits p.n) b (h + 1)) (rootMaker Φ p o st) (rootSpec Ψ p z st) := by
  obtain ⟨b, b₀, -, -, hb⟩ := holds_all P
  refine ⟨b, fun p o z st h hL hp hF hst hk => ?_⟩
  obtain ⟨all, top⟩ := hb p o z hL hp hF
  have kids : ∀ x : Option (ℕ × ℕ), (∀ k, x = some k → k.1 = h) → ∀ k, x = some k → Holds B p (p.num k.2) k ((2 * bits p.n) ^ b₀) (Kh (bits p.n) b h) (kid Φ p o x) (kid.spec Ψ p z x) := fun x hx k e => by
    subst e
    obtain rfl := hx k rfl
    exact all k.1 k.2
  exact ⟨_, top st h _ _ _ _ hst ⟨kids st.high fun k h => hk k (Or.inl h), kids st.low fun k h => hk k (Or.inr h)⟩⟩

/-- **The scores of the root are those of the file**, in every epoch. -/
theorem root_shows (H : Holds B p U (h, 0) κ₀ K A Z) (hp : p.Ok 1) (hW : W.Ok B) (hn : W.n = p.n) (hE : E ≤ p.n) (hk : (k + 1) * E ≤ W.es.length) (hh : 2 * p.n ≤ p.S ^ 2 * p.F ^ h) {t : ℕ} (ht : t ≤ E) {x j : ℤ} (h1 : 0 ≤ x)
    (h2 : x ≤ j) (h3 : j ≤ W.n) : (Z.of W (rootScript A W E k)).G.T t x j = (rootPlace W 0).score W (k * E + t) x j ∧ (Z.of W (rootScript A W E k)).G.d = 0 ∧ (Z.of W (rootScript A W E k)).G.e = W.n := by
  have hk' : k * E + E ≤ W.es.length := by rw [Nat.succ_mul] at hk; exact hk
  have cap : (rootPlace W (k * E)).cap W ((k + 1) * E) ≤ 2 * p.n := by
    unfold Place.cap
    have h1 := root_pop hW (k * E)
    have h2 := root_loc hW hk'
    rw [show (k + 1) * E = k * E + E by rw [Nat.succ_mul]]
    show ((rootPlace W (k * E)).pop W (k * E)).card + _ ≤ _
    omega
  have rank : (rootScript A W E k).I.Rank W p (h, 0) (rootScript A W E k).now := by
    refine ⟨Nat.zero_le _, cap.trans hh, ?_⟩
    rw [pow_zero, Nat.mul_one]
    calc _ ≤ 2 * p.n := cap
      _ ≤ 2 * (p.S ^ 2 * p.R) := Nat.mul_le_mul_left _ hp.grid
      _ = p.S ^ 2 * (2 * p.R) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hp.root
  have L := (H W hW hn (rootScript A W E k) (root_right hW hk p.S) rank).life.shows
  have l : (rootScript A W E k).I.loc W (k * E + t) = t := root_loc hW (by omega)
  have s := L.score (k * E + t) (Nat.le_add_right _ _) (show k * E + t ≤ (k + 1) * E by rw [Nat.succ_mul]; omega) x j h1 h2 h3
  rw [l] at s
  exact ⟨s, L.ends⟩

end RangeLIS.Curve.Ind
