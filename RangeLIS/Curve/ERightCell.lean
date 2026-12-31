import RangeLIS.Curve.ERightLayer
import RangeLIS.Curve.ERightLife

/-!
# E3, first change: one high cell through its life — what is true of it, and its programs layer by layer

**Paper:** `lem:right`.

* `HighIs`: a cell of B4 at the present date: the versions of its log are states of the leg index for the points of their dates, and their lists `VA`, `VC` are the changed intervals.
* `Fit`: the fixed facts: every drawn layer that is not empty is there, `Λ`, and `D = ⌈Λ/S⌉`.
* `FastIs`: the selectors: the log of `Fast` follows the same events, each version comes from the one before by `turnsT`.
* `starts_val`, `starts_cost`, `turns_spec`: `startsT` and `turnsT` layer by layer.
* `span_life`: the longest chain of the span changes by at most one for each event, so it stays below `2 Λ`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf (band layersS mem_band sorted_band)
open RangeLIS.BelowHalf.Piece (Turns Keep Imported winOf strip_span band_off band_out)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (Selector buildT eventT)
open DynLIS.CubeOuter (Price)

variable {σs σl : Type} {q : Site} {t : BelowHalf.Term}

/-! ### What is true of a cell -/

/-- The points of the span of `t` at the version `i`. -/
def spanAt (Z : ℕ → List Point) (t : BelowHalf.Term) (date : ℕ → ℕ) (i : ℕ) : List Point := band (Z (date i)) t.l t.w

/-- **A high cell of B4 at the date `now`**; `ver i`: its version after `i` events on the span. -/
structure HighIs (V : Keep σs σl) (q : Site) (c : High σl) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now k : ℕ) (date : ℕ → ℕ) (ver : ℕ → List (LayVer σl)) : Prop where
  track : Track q.n c.log (evT c.t act) s₀ now date ver
  len : ∀ i ≤ c.log.size, (ver i).length = c.lays.length
  state : ∀ i ≤ c.log.size, ∀ (γ : ℕ) l v, c.lays[γ]? = some l → (ver i)[γ]? = some v → ∃ a ≤ i, V.legs q.spot v.st (winOf c.t k) (spanAt Z c.t date i) l.ps.toList a
  turned : ∀ i < c.log.size, ∃ up z, ∀ (γ : ℕ) l v, c.lays[γ]? = some l → (ver (i + 1))[γ]? = some v → Turned q c.t l up z (spanAt Z c.t date i) (spanAt Z c.t date (i + 1)) v.VA v.VC

/-- The longest chain of the birth points of a term: `Λ`. -/
def lam (e : Item) : ℕ := DynLIS.lis (e.pts.map Prod.snd)

/-- **The fixed facts of a high cell** that was built from the item `e` with the points `Z₀`. -/
structure Fit (q : Site) (Z₀ : List Point) (e : Item) (c : High σl) : Prop where
  term : c.t = e.term
  room : Room q e.term
  pts : e.pts = band Z₀ e.term.l e.term.w
  all : ∀ P ∈ (layersS q.M q.ws e.pts).val.2, P ≠ [] → ∃ l ∈ c.lays, l.ps.toList = P
  layer : ∀ l ∈ c.lays, Layer q e.term l ∧ l.ps.size * lam e ≤ q.M * e.pts.length
  few : c.lays.length ≤ q.ws.length
  scale : q.S ≤ 2 * lam e ∧ q.quota ≤ lam e ∧ lam e ≤ e.pts.length ∧ e.pts.length ≤ Z₀.length

/-- **The selectors of the cell** at the date `now`; `sel i`: those after `i` events on the span. -/
structure FastIs (K : Kit σs σl) (q : Site) (e : Item) (c : High σl) (E : Fast) (act : ℕ → Act) (s₀ now : ℕ) (date : ℕ → ℕ) (ver : ℕ → List (LayVer σl)) (sel : ℕ → List Selector) : Prop where
  D : E.D = (lam e + q.S - 1) / q.S
  track : Track q.n E.log (evT c.t act) s₀ now date sel
  first : sel 0 = (startsT K q c.t E.D c.lays (ver 0)).val
  next : ∀ i < c.log.size, sel (i + 1) = (turnsT K q c.t E.D c.lays (ver (i + 1)) (sel i)).val

/-! ### The programs, layer by layer -/

theorem starts_val (K : Kit σs σl) (q : Site) (t : BelowHalf.Term) (D : ℕ) : ∀ (B : List Lay) (V : List (LayVer σl)), V.length = B.length → let r := startsT K q t D B V
    r.val.length = B.length ∧ ∀ (γ : ℕ) l v, B[γ]? = some l → V[γ]? = some v → r.val[γ]? = some (buildT D (legsOf K q l v.st) (geoOf t l)).val
  | [], V, h => by
    obtain rfl := List.length_eq_zero_iff.1 h
    exact ⟨by simp [startsT], fun γ l v h => by simp at h⟩
  | l :: B, [], h => by simp at h
  | l :: B, v :: V, h => by
    obtain ⟨a, b⟩ := starts_val K q t D B V (by simpa using h)
    simp only [startsT, val_bind, val_pure, List.length_cons]
    refine ⟨by rw [a], fun γ l' v' h1 h2 => ?_⟩
    cases γ with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2 ⊢
      rw [h1, h2]
    | succ γ => simp only [List.getElem?_cons_succ] at h1 h2 ⊢; exact b γ l' v' h1 h2

theorem starts_cost (K : Kit σs σl) (q : Site) (t : BelowHalf.Term) (D : ℕ) {κ : ℕ} : ∀ (B : List Lay) (V : List (LayVer σl)),
    (∀ (γ : ℕ) l v, B[γ]? = some l → V[γ]? = some v → (buildT D (legsOf K q l v.st) (geoOf t l)).cost ≤ κ) → (startsT K q t D B V).cost ≤ B.length * (κ + 1) + 1
  | [], V, _ => by simp [startsT]
  | l :: B, [], _ => by simp [startsT]
  | l :: B, v :: V, hκ => by
    have c := starts_cost K q t D B V fun γ l' v' h1 h2 => hκ (γ + 1) l' v' (by simpa using h1) (by simpa using h2)
    have k := hκ 0 l v rfl rfl
    simp only [startsT, cost_bind, cost_tick, cost_pure, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- The price of one layer in one event. -/
def turnCost (K : Kit σs σl) (q : Site) (t : BelowHalf.Term) (D : ℕ) : Option Lay → Option (LayVer σl) → Option Selector → ℕ
  | some l, some v, some s => 1 + ((spreadT l.ps.size 0 v.VA).cost + ((spreadT l.ps.size 0 v.VC).cost +
      (eventT D (legsOf K q l v.st) (geoOf t l) s (spreadT l.ps.size 0 v.VA).val (spreadT l.ps.size 0 v.VC).val).cost))
  | _, _, _ => 0

theorem turns_spec (K : Kit σs σl) (q : Site) (t : BelowHalf.Term) (D : ℕ) : ∀ (B : List Lay) (V : List (LayVer σl)) (S : List Selector), V.length = B.length → S.length = B.length → let r := turnsT K q t D B V S
    r.val.length = B.length ∧ (∀ (γ : ℕ) l v s, B[γ]? = some l → V[γ]? = some v → S[γ]? = some s →
      r.val[γ]? = some (eventT D (legsOf K q l v.st) (geoOf t l) s (spreadT l.ps.size 0 v.VA).val (spreadT l.ps.size 0 v.VC).val).val) ∧
    r.cost = 1 + ∑ γ ∈ Finset.range B.length, turnCost K q t D B[γ]? V[γ]? S[γ]?
  | [], V, S, h, h' => by
    obtain rfl := List.length_eq_zero_iff.1 h
    obtain rfl := List.length_eq_zero_iff.1 h'
    refine ⟨by simp [turnsT], fun γ l v s h => by simp at h, by simp [turnsT]⟩
  | l :: B, [], _, h, _ => by simp at h
  | l :: B, _ :: _, [], _, h => by simp at h
  | l :: B, v :: V, s :: S, h, h' => by
    obtain ⟨a, b, c⟩ := turns_spec K q t D B V S (by simpa using h) (by simpa using h')
    simp only [turnsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
    refine ⟨by rw [a], fun γ l' v' s' h1 h2 h3 => ?_, ?_⟩
    · cases γ with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2 h3 ⊢
        rw [h1, h2, h3]
      | succ γ => simp only [List.getElem?_cons_succ] at h1 h2 h3 ⊢; exact b γ l' v' s' h1 h2 h3
    · rw [Finset.sum_range_succ', c]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, turnCost]
      omega

theorem nth_spec {α : Type} : ∀ (L : List α) (γ : ℕ), (nthT L γ).val = L[γ]? ∧ (nthT L γ).cost ≤ L.length + 1
  | [], γ => by simp [nthT]
  | x :: L, 0 => by simp [nthT]
  | x :: L, γ + 1 => by
    obtain ⟨a, b⟩ := nth_spec L γ
    simp only [nthT, val_bind, cost_bind, cost_tick, List.getElem?_cons_succ, List.length_cons]
    exact ⟨a, by omega⟩

/-! ### The span through the life -/

theorem band_twice (Y : List Point) (l w : ℤ) : band (band Y l w) l w = band Y l w := by
  unfold band; rw [List.filter_filter]; simp

variable {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

/-- **The longest chain of the span** grows by at most one for each event on it. -/
theorem span_life (hs : Story q Z act s₀ now) (t : BelowHalf.Term) : ∀ {s : ℕ}, s₀ ≤ s → s ≤ now →
    DynLIS.lis ((band (Z s) t.l t.w).map Prod.snd) ≤ DynLIS.lis ((band (Z s₀) t.l t.w).map Prod.snd) + evs (evT t act) s₀ s := by
  intro s h1
  induction s, h1 using Nat.le_induction with
  | base => intro _; exact Nat.le_add_right _ _
  | succ s h1 ih =>
    intro h2
    have ih := ih (by omega)
    rw [evs_succ _ h1]
    have hY := hs.holds h1 (show s ≤ now by omega)
    have hY' := hs.holds (show s₀ ≤ s + 1 by omega) h2
    have key : ∀ (W W' : List Point), q.spot.Holds W → q.spot.Holds W' → (∃ z, W = W'.erase z ∨ W' = W.erase z) →
        DynLIS.lis ((band W' t.l t.w).map Prod.snd) ≤ DynLIS.lis ((band W t.l t.w).map Prod.snd) + 1 := fun W W' a b ⟨z, h⟩ => by
      have e1 := strip_span a (e := ⟨0, t, band W t.l t.w⟩) rfl
      have e2 := strip_span b (e := ⟨0, t, band W' t.l t.w⟩) rfl
      simp only [BelowHalf.strip] at e1 e2
      rcases h with h | h
      · have := score_erase_unit b.sorted z (q.a, t.l) (q.b, t.w)
        rw [← h] at this
        change score W (q.a, t.l) (q.b, t.w) = _ at e1; change score W' (q.a, t.l) (q.b, t.w) = _ at e2
        omega
      · have := score_erase_le a.sorted z (q.a, t.l) (q.b, t.w)
        rw [← h] at this
        change score W (q.a, t.l) (q.b, t.w) = _ at e1; change score W' (q.a, t.l) (q.b, t.w) = _ at e2
        omega
    by_cases h0 : evT t act s = 0
    · have := hs.quiet (t := t) h1 (Nat.le_succ s) h2 (by rw [evs_succ _ le_rfl, evs_self, h0])
      rw [this]; omega
    · have h0 : evT t act s = 1 := by have := evT_one t act s; omega
      obtain ⟨a, ha, -⟩ := evT_eq_one.1 h0
      have tr := hs.at_ h1 (by omega) ha
      have : ∃ z, Z s = (Z (s + 1)).erase z ∨ Z (s + 1) = (Z s).erase z := by
        refine ⟨a.2, ?_⟩
        cases hu : a.1 with
        | true => rw [hu] at tr; exact Or.inl tr.2
        | false => rw [hu] at tr; exact Or.inr tr.2
      have := key _ _ hY hY' this
      omega

/-- The points of a version are those of every date until the next one. -/
theorem HighIs.span {V : Keep σs σl} {c : High σl} {k : ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} (h : HighIs V q c Z act s₀ now k date ver) (hs : Story q Z act s₀ now) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) :
    spanAt Z c.t date (evs (evT c.t act) s₀ s) = band (Z s) c.t.l c.t.w := by
  obtain ⟨a, b, d, -⟩ := h.track.quiet h1 h2
  exact (hs.quiet a b h2 d).symm

end RangeLIS.Curve.Few
