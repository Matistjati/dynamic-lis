import RangeLIS.PaperText.DFull
import RangeLIS.PaperText.DSwitchEvent

/-!
# `lem:full` for strip `ν₀` of a layer

`P` is the set of points without `c`; `[t₀,t₁] = {t : c ≤ Γ_ν(t)}`; `[r₀(t), r₁(t)]` are the rows that gain at column
`t`; `Fu` is "full"; `B t s` is "row `s` is a best row for `i` and `t` in the state `↑`", among the rows of the text
(the single row `s_i` for `ν₀ = 1`, the feasible rows of (step) otherwise).
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P₀ P : Finset Pair} {S g ν : ℕ} {Γ : ℕ → Staircase M Y} {c : Pair}

namespace Legs

/-- A column is asked for by search (A) if it is full and all best rows gain. -/
def Hit (Fu : ℕ → Prop) (B : ℕ → ℕ → Prop) (r₀ r₁ : ℕ → ℕ) (t : ℕ) : Prop :=
  Fu t ∧ ∀ s, B t s → r₀ t ≤ s ∧ s ≤ r₁ t

theorem val_gain (hcs : c ∈ strip p Γ (insert c P) ν) (i : Fin r) {s t : ℕ} (hs : s ≤ M + Y)
    (h : Gain (strip p Γ P ν) c (Γ (ν - 1) s) (Γ ν t)) :
    val p Γ (insert c P) ν i t s = val p Γ P ν i t s + 1 := by
  have h1 : ¬ Under (Γ (ν - 1)) c := (Finset.mem_filter.mp hcs).2.2.1
  have := h.eq
  unfold val KK KM
  rw [dd_insert h1 i hs, strip_insert hcs, this]; ring

/-- "So as in Lemma "Interval", `t ∈ H_i` if and only if `t` is full and all best rows for `i` and `t` in the state
`↑` lie in `[r₀(t), r₁(t)]`." -/
theorem hit_iff (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hP : PointSet M Y (insert c P))
    (hΓ : LayerStairs p P₀ S g Γ) (h2 : ν ≤ g) (hcs : c ∈ strip p Γ (insert c P) ν) {r₀ r₁ : ℕ → ℕ}
    (hr : IsRows (Γ (ν - 1)) (Γ ν) (strip p Γ P ν) c r₀ r₁) {i : Fin r} {t : ℕ} (ht : t ≤ M + Y)
    (hpt : p i ≤ Γ ν t) :
    dd p Γ (insert c P) ν i t ≠ dd p Γ P ν i t ↔
      Hit (Full (Γ (ν - 1)) (Γ ν) (strip p Γ P ν) c)
        (fun t => Best (rowsA p Γ ν i t) (val p Γ (insert c P) ν i t)) r₀ r₁ t := by
  have m1 := eq_step hp h₀ hP hΓ h2 ht hpt
  have m2 := eq_step hp h₀ (hP.mono (Finset.subset_insert _ _)) hΓ h2 ht hpt
  have hN : ∀ s ∈ rowsA p Γ ν i t, s ≤ M + Y := by
    intro s hs
    unfold rowsA at hs
    split_ifs at hs
    · simp only [Finset.mem_filter, Finset.mem_range] at hs; omega
    · exact (mem_feas.mp hs).1
  have ch := (m1.change m2 (G := fun s => Gain (strip p Γ P ν) c (Γ (ν - 1) s) (Γ ν t))
    (fun s hs h => val_gain hcs i (hN s hs) h) (fun s hs h => val_insert hcs i (hN s hs) h)).1
  rw [ch]
  constructor
  · intro h
    obtain ⟨s, hs, e⟩ := m1.2
    have hb := m1.best.mpr ⟨hs, e⟩
    exact ⟨⟨s, hN s hs, h s hb⟩, fun s hs => (hr.gain (hN s hs.1) ht).mp (h s hs)⟩
  · intro h s hs
    exact (hr.gain (hN s hs.1) ht).mpr (h.2 s hs)

theorem best_exists (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hP : PointSet M Y P)
    (hΓ : LayerStairs p P₀ S g Γ) (h2 : ν ≤ g) {i : Fin r} {t : ℕ} (ht : t ≤ M + Y) (hpt : p i ≤ Γ ν t) :
    ∃ s, Best (rowsA p Γ ν i t) (val p Γ P ν i t) s := by
  have m := eq_step hp h₀ hP hΓ h2 ht hpt
  obtain ⟨s, hs, e⟩ := m.2
  exact ⟨s, m.best.mpr ⟨hs, e⟩⟩

/-- The columns of `Γ_μ` at which `d_μ(i,·)` changes form an interval (Lemma "One point"). -/
theorem dd_convex (hc : c ∉ P) (hP : PointSet M Y (insert c P)) {μ : ℕ} {i : Fin r} {t t' t'' : ℕ} (h : t ≤ t')
    (h' : t' ≤ t'') (ht : t'' ≤ M + Y) (g1 : dd p Γ (insert c P) μ i t ≠ dd p Γ P μ i t)
    (g2 : dd p Γ (insert c P) μ i t'' ≠ dd p Γ P μ i t'') : dd p Γ (insert c P) μ i t' ≠ dd p Γ P μ i t' :=
  gain_box hc hP.injPos g1 g2 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ((Γ μ).nw h (h'.trans ht)) ((Γ μ).nw h' ht)

end Legs

/-- **lem:full.**  "Both answers are no up to some `t` and yes from there on.  Let `a` and `b` be the first
`t ∈ [t₀,t₁]` with the answer yes to Low and to High, or `t₁+1` if there is none.  If `a < b`, then
`H_i = [u(a), b-1]`, and otherwise `H_i = ∅`."  `H_i` is the set of the columns `t` with `p_i ≤ Γ_ν(t)` at which
`d_ν(i,t)` changes.  Difference: none (`ua` is `u(a)`; it is finite in the first case, which is part of the claim). -/
theorem lem_full (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hc : c ∉ P) (hP : PointSet M Y (insert c P))
    (hΓ : LayerStairs p P₀ S g Γ) (h2 : ν ≤ g) (hcs : c ∈ strip p Γ (insert c P) ν) {r₀ r₁ : ℕ → ℕ}
    (hr : IsRows (Γ (ν - 1)) (Γ ν) (strip p Γ P ν) c r₀ r₁) {t₀ t₁ : ℕ} (htN : t₁ ≤ M + Y)
    (ht : ∀ t ≤ M + Y, c ≤ Γ ν t ↔ t₀ ≤ t ∧ t ≤ t₁) {i : Fin r} (hi : p i ≺ c)
    (Fu : ℕ → Prop) (hFu : Fu = Full (Γ (ν - 1)) (Γ ν) (strip p Γ P ν) c)
    (B : ℕ → ℕ → Prop) (hB : B = fun t => Best (rowsA p Γ ν i t) (val p Γ (insert c P) ν i t)) :
    (∀ t t', t₀ ≤ t → t ≤ t' → Low Fu B r₀ t₁ t → Low Fu B r₀ t₁ t') ∧
    (∀ t t', t₀ ≤ t → t ≤ t' → High Fu B r₁ t₁ t → High Fu B r₁ t₁ t') ∧
    ∀ a b, IsFirst (Low Fu B r₀ t₁) t₀ t₁ a → IsFirst (High Fu B r₁ t₁) t₀ t₁ b →
      (a < b → ∃ ua, IsNextFull Fu t₁ a ua ∧ ∀ t ≤ M + Y, p i ≤ Γ ν t →
        (dd p Γ (insert c P) ν i t ≠ dd p Γ P ν i t ↔ ua ≤ t ∧ t ≤ b - 1)) ∧
      (b ≤ a → ∀ t ≤ M + Y, p i ≤ Γ ν t → dd p Γ (insert c P) ν i t = dd p Γ P ν i t) := by
  have hcA : c ∉ strip p Γ P ν := fun h => hc (Finset.mem_filter.mp h).1
  have hAi : InjPos (insert c (strip p Γ P ν)) := by
    rw [← strip_insert hcs]; exact (strip_pts hP).injPos
  have hpt : ∀ t, t₀ ≤ t → t ≤ t₁ → p i ≤ Γ ν t := fun t h0 h1 => by
    have := (ht t (h1.trans htN)).mpr ⟨h0, h1⟩
    exact ⟨hi.1.le.trans this.1, hi.2.le.trans this.2⟩
  have hit : ∀ t, t₀ ≤ t → t ≤ t₁ → (dd p Γ (insert c P) ν i t ≠ dd p Γ P ν i t ↔
      (Fu t ∧ ∀ s, B t s → r₀ t ≤ s ∧ s ≤ r₁ t)) := by
    intro t h0 h1
    rw [hit_iff hp h₀ hP hΓ h2 hcs hr (h1.trans htN) (hpt t h0 h1), hFu, hB]
    exact Iff.rfl
  have hex : ∀ t, t₀ ≤ t → t ≤ t₁ → ∃ s, Best (rowsA p Γ ν i t) (val p Γ (insert c P) ν i t) s :=
    fun t h0 h1 => best_exists hp h₀ hP hΓ h2 (h1.trans htN) (hpt t h0 h1)
  have mono := fun t t' (h0 : t₀ ≤ t) (htt : t ≤ t') (h1 : t' ≤ t₁) =>
    best_rows_mono (p := p) (Γ := Γ) (ν := ν) hP (i := i) htt (h1.trans htN) (Or.inl ⟨rfl, rfl⟩)
      (hex t h0 (htt.trans h1)) (hex t' (h0.trans htt) h1)
  obtain ⟨m1, m2, m3⟩ := search_full Fu B r₀ r₁ t₀ t₁
    (fun t t' h0 htt h1 => by rw [hB]; exact (mono t t' h0 htt h1).1)
    (fun t t' h0 htt h1 => by rw [hB]; exact (mono t t' h0 htt h1).2)
    (fun t t' h0 htt h1 f f' => by
      rw [hFu] at f f'; exact (rows_anti hcA hAi hr htt (h1.trans htN) f f').1)
    (fun t t' h0 htt h1 f f' => by
      rw [hFu] at f f'; exact (rows_anti hcA hAi hr htt (h1.trans htN) f f').2)
    (fun t t' t'' h0 a b h1 f f' => by
      rw [← hit t h0 (by omega)] at f
      rw [← hit t'' (by omega) h1] at f'
      rw [← hit t' (by omega) (by omega)]
      exact dd_convex hc hP a b (h1.trans htN) f f')
  have out : ∀ t ≤ M + Y, dd p Γ (insert c P) ν i t ≠ dd p Γ P ν i t → t₀ ≤ t ∧ t ≤ t₁ := fun t htN' h =>
    (ht t htN').mp (Gain.dom h).2
  refine ⟨m1, m2, fun a b ha hb => ⟨fun hab => ?_, fun hba t ht' _ => ?_⟩⟩
  · obtain ⟨ua, hua, h⟩ := (m3 a b ha hb).1 hab
    refine ⟨ua, hua, fun t ht' _ => ⟨fun hne => ?_, fun hin => ?_⟩⟩
    · have o := out t ht' hne
      exact (h t o.1 o.2).mp ((hit t o.1 o.2).mp hne)
    · have h3 := hua.1; have h4 := ha.1; have h5 := hb.2.1
      exact (hit t (by omega) (by omega)).mpr ((h t (by omega) (by omega)).mpr hin)
  · by_contra hne
    have o := out t ht' hne
    exact (m3 a b ha hb).2 hba t o.1 o.2 ((hit t o.1 o.2).mp hne)

end RangeLIS.PaperText
