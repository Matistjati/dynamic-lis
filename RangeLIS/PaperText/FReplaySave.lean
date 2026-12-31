import RangeLIS.PaperText.FReplayDefs

/-!
# `Save` is right (a section of an earlier version of the text): "so were the other saved states"
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P P' : Finset Pt} {a b l xp X x₁ μ z₂ : ℤ} {Q : ℕ} {χ : Fin Q → ℕ}

/-- The same points with heights in `(lo,hi]`. -/
def Same (x z : ℤ) (P P' : Finset Pt) : Prop := ∀ c : Pt, x < c.2 → c.2 ≤ z → (c ∈ P ↔ c ∈ P')

theorem Same.tr {x z s t : ℤ} (h : Same x z P P') (hs : x ≤ s) (ht : t ≤ z) : tr P' a b s t = tr P a b s t := by
  unfold Below.tr ch
  congr 1
  ext c
  rw [mem_btw, mem_btw]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨(h c (hs.trans_lt h2.2) (h3.2.trans ht)).2 h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨(h c (hs.trans_lt h2.2) (h3.2.trans ht)).1 h1, h2, h3⟩

theorem Same.qf {s : ℤ} (h : Same x₁ z₂ P P') (hs : x₁ ≤ s) (hμ : μ ≤ z₂) : qf P' X μ s = qf P X μ s := by
  unfold Below.qf; rw [h.tr hs hμ]

theorem Same.refl (x z : ℤ) (P : Finset Pt) : Same x z P P := fun _ _ _ => Iff.rfl

theorem Same.trans {x z : ℤ} {P'' : Finset Pt} (h : Same x z P P') (h' : Same x z P' P'') : Same x z P P'' :=
  fun c h1 h2 => (h c h1 h2).trans (h' c h1 h2)

/-- An event with a height outside does not matter. -/
theorem same_event {x z : ℤ} {e : Ev} (h : ¬ (x < e.c.2 ∧ e.c.2 ≤ z)) : Same x z P (e.app P) := by
  intro c h1 h2
  have hne : c ≠ e.c := fun e' => h (e' ▸ ⟨h1, h2⟩)
  unfold Ev.app
  split_ifs
  · simp [hne]
  · simp [hne]

namespace LowData
variable {D : LowData}

/-- The versions `vs` are the state of the forward route for the artificial input of `x`, at the points `P`. -/
def ArtState (D : LowData) (birth : ℤ × ℤ → Finset Pt) (P : Finset Pt) (x : ℤ) (vs : List (ℤ → ℤ)) : Prop :=
  vs.length = D.pathF.length ∧ IsState P D.x₁ D.z₂ (art (qf P D.X D.μ) x) (D.fwd.chain birth 0 vs)

theorem fwd_ok (hD : D.Ok) : D.fwd.Ok where
  size := by have := hD.gap; change 1 ≤ D.S; omega
  few := by have := hD.gap; change 1 ≤ D.S; omega
  range := (hD.starts.trans_le hD.ends).le
  sources := ⟨fun _ _ _ => le_rfl, fun i i' h => absurd h (by rw [Subsingleton.elim i i']; exact lt_irrefl _)⟩
  inside _ := ⟨le_rfl, (hD.starts.trans_le hD.ends).le⟩
  paths _ := hD.pathsF

theorem bwd_ok (hD : D.Ok) : D.bwd.Ok where
  size := by have := hD.gap; change 1 ≤ D.S; omega
  few := by have := hD.gap; change 1 ≤ D.S; omega
  range := by have := hD.starts; change D.n - D.μ ≤ D.n - D.x₁; omega
  sources := ⟨fun _ _ _ => le_rfl, fun i i' h => absurd h (by rw [Subsingleton.elim i i']; exact lt_irrefl _)⟩
  inside _ := by have := hD.starts; change D.n - D.μ ≤ D.n - D.μ ∧ D.n - D.μ ≤ D.n - D.x₁; omega
  paths _ := by
    change PathOk D.S D.X (D.X - D.X) D.pathB
    rw [sub_self]; exact hD.pathsB

/-- The pieces of the forward route can be used for the points `P`. -/
def UseAt (D : LowData) (χ : Fin Q → ℕ) (birth : ℤ × ℤ → Finset Pt) (P : Finset Pt) : Prop :=
  ∀ vs, ∀ x ∈ D.fwd.chain birth 0 vs, Fit χ P D.x₁ D.z₂ x.1

theorem useAt (hD : D.Ok) {birth : ℤ × ℤ → Finset Pt} (hb : ∀ L, OneEach (birth L))
    (hg : ∀ L ∈ D.pathF, (D.fwd.piece birth L).Good χ P) : D.UseAt χ birth P := by
  intro vs x hx
  have h1 : x.1 ∈ D.pathF.map (D.fwd.piece birth) := (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).1
  obtain ⟨L, hL, e⟩ := List.mem_map.1 h1
  rw [← e]
  exact ⟨RouteData.piece_valid (fwd_ok hD) hb (i := 0) hL, hg L hL, le_rfl, rfl⟩

theorem chain_parts {birth : ℤ × ℤ → Finset Pt} {vs : List (ℤ → ℤ)} (h : vs.length = D.pathF.length) :
    (D.fwd.chain birth 0 vs).map Prod.fst = D.pathF.map (D.fwd.piece birth) :=
  RouteData.chain_fst (D := D.fwd) (i := 0) h

/-- A chain with the pieces of the route is given by its versions. -/
theorem chain_of {birth : ℤ × ℤ → Finset Pt} {C : Chain} (h : C.map Prod.fst = D.pathF.map (D.fwd.piece birth)) :
    D.fwd.chain birth 0 (C.map Prod.snd) = C := by
  have := zip_parts C
  rw [h] at this; exact this

theorem versions_length {birth : ℤ × ℤ → Finset Pt} {C : Chain} (h : C.map Prod.fst = D.pathF.map (D.fwd.piece birth)) :
    (C.map Prod.snd).length = D.pathF.length := by
  have := congrArg List.length h
  rw [List.length_map, List.length_map] at this
  rw [List.length_map]; exact this

theorem pick_none {x : ℤ} : ∀ {l : List (ℤ × List (ℤ → ℤ))} {vs : List (ℤ → ℤ)}, (∀ p ∈ l, x < p.1) → pick x vs l = vs
  | [], _, _ => rfl
  | (y, vs') :: l, vs, h => by
    unfold pick
    rw [ite_eq_right (not_le.2 (h _ List.mem_cons_self))]
    exact pick_none fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem saveLoop_fst {birth : ℤ × ℤ → Finset Pt} : ∀ (xs : List ℤ) (vs : List (ℤ → ℤ)),
    (D.saveLoop χ birth P vs xs).map Prod.fst = xs
  | [], _ => rfl
  | x :: xs, _ => by unfold saveLoop; rw [List.map_cons, saveLoop_fst xs]

/-- Between two drops the inputs are the same. -/
theorem art_same {q : ℤ → ℤ} {x₀ : ℤ} : ∀ k : ℕ, (∀ y, x₀ < y → y ≤ x₀ + k → q y = q (y - 1)) →
    art q (x₀ + k) = art q x₀
  | 0, _ => by simp
  | k + 1, h => by
    rw [← art_same k fun y h1 h2 => h y h1 (by push_cast; omega)]
    have := h (x₀ + (k + 1 : ℕ)) (by push_cast; omega) le_rfl
    rw [show x₀ + ((k + 1 : ℕ) : ℤ) - 1 = x₀ + k by push_cast; ring] at this
    funext s; unfold art; rw [this]

/-- The loop of `Save`: if `vs` is the state for `x₀` and the list contains the drops in `(x₀,μ)` in increasing order,
then for every start `x ∈ [x₀,μ)` "the last state that was saved with a number `≤ x` is that for `ω_x`". -/
theorem saveLoop_spec (hP : OneEach P) {birth : ℤ × ℤ → Finset Pt} (hu : D.UseAt χ birth P)
    (hends : D.μ ≤ D.z₂) : ∀ (xs : List ℤ) (vs : List (ℤ → ℤ)) (x₀ : ℤ), D.x₁ ≤ x₀ → D.ArtState birth P x₀ vs →
    xs.Pairwise (· < ·) → (∀ y, y ∈ xs ↔ (x₀ < y ∧ y < D.μ) ∧ qf P D.X D.μ y = qf P D.X D.μ (y - 1) - 1) →
    ∀ x, x₀ ≤ x → x < D.μ → D.ArtState birth P x (pick x vs (D.saveLoop χ birth P vs xs))
  | [], vs, x₀, h0, hv, _, hx, x, h1, h2 => by
    have e : art (qf P D.X D.μ) x = art (qf P D.X D.μ) x₀ := by
      have := art_same (q := qf P D.X D.μ) (x₀ := x₀) (x - x₀).toNat fun y y1 y2 => by
        rcases drop_or (P := P) (X := D.X) (μ := D.μ) y with c | c
        · exact c
        · exact absurd ((hx y).2 ⟨⟨y1, by omega⟩, c⟩) List.not_mem_nil
      rwa [show x₀ + ((x - x₀).toNat : ℤ) = x by omega] at this
    unfold ArtState; rw [e]; exact hv
  | y :: ys, vs, x₀, h0, hv, hs, hx, x, h1, h2 => by
    rw [List.pairwise_cons] at hs
    have hy := (hx y).1 List.mem_cons_self
    -- no drop between `x₀` and `y`
    have none : ∀ w, x₀ < w → w < y → qf P D.X D.μ w = qf P D.X D.μ (w - 1) := by
      intro w w1 w2
      rcases drop_or (P := P) (X := D.X) (μ := D.μ) w with c | c
      · exact c
      · rcases List.mem_cons.1 ((hx w).2 ⟨⟨w1, by omega⟩, c⟩) with e | e
        · omega
        · have := hs.1 w e; omega
    have same : ∀ x, x₀ ≤ x → x < y → art (qf P D.X D.μ) x = art (qf P D.X D.μ) x₀ := by
      intro x x1 x2
      have := art_same (q := qf P D.X D.μ) (x₀ := x₀) (x - x₀).toNat fun w w1 w2 => none w w1 (by omega)
      rwa [show x₀ + ((x - x₀).toNat : ℤ) = x by omega] at this
    unfold saveLoop
    simp only
    unfold pick
    split_ifs with hyx
    · -- the state after the wave of `-1` on `[x₁,y-1]`
      obtain ⟨w1, -, -, -, w5, -⟩ := wave_spec (χ := χ) hP (.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1)
        (I := Icc D.x₁ (y - 1)) (hu vs)
        (fun a ha b hb c c1 c2 => by rw [mem_Icc] at *; omega) (fun s hs => by rw [mem_Icc] at hs; omega) hv.2
      rw [chain_parts hv.1] at w5
      have hv' : D.ArtState birth P y
          ((wave χ D.x₁ P (-1) (D.fwd.chain birth 0 vs) (Icc D.x₁ (y - 1))).1.map Prod.snd) := by
        refine ⟨versions_length w5, ?_⟩
        rw [chain_of w5]
        refine isState_congr (fun s s1 s2 => ?_) (fun _ _ _ _ _ _ _ => rfl) w1
        rw [(lem_drops.2 y (by omega : D.x₁ < y)).2 hy.2 s s1, same (y - 1) (by omega) (by omega)]
        unfold chg bump
        simp only [mem_Icc]
      refine saveLoop_spec hP hu hends ys _ y (by omega) hv' hs.2 (fun w => ?_) x hyx h2
      constructor
      · intro hw
        have h3 := hs.1 w hw
        have h4 := (hx w).1 (List.mem_cons_of_mem _ hw)
        exact ⟨⟨h3, h4.1.2⟩, h4.2⟩
      · rintro ⟨⟨w1, w2⟩, w3⟩
        rcases List.mem_cons.1 ((hx w).2 ⟨⟨by omega, w2⟩, w3⟩) with e | e
        · omega
        · exact e
    · rw [pick_none fun p hp => ?_]
      · unfold ArtState; rw [same x h1 (not_le.1 hyx)]; exact hv
      · have : p.1 ∈ ys := by
          have := List.mem_map_of_mem (f := Prod.fst) hp
          rwa [saveLoop_fst] at this
        have := hs.1 _ this; omega

end LowData
end RangeLIS.PaperText.Below
