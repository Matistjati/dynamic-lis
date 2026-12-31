import RangeLIS.Machine.BelowStartSel

/-!
# Start of the n^(4/9) structure: the selectors of a term in two stages

`LayOk`: the readers of a layer (`Layer`), with bounds and conditions. `src2_ok`: with a tree of the first stage it gives the readers of the second. `two_build`: both trees. `legs_build`, `short_build`: from the points of a term, for a high layer and for a short term.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Sel Steps WaveLIS BlocksSafe

variable {σ : Setting} {L : Layer} {Q W A₀ M₀ : ℤ} {D0 : ℤ → ℤ → Prop} {D1 : ℤ → Prop} {D2 : ℤ → ℤ → Prop} {D3 : ℤ → Prop} {D4 : ℤ → ℤ → Prop} {D5 : ℤ → Prop}

structure LayOk (L : Layer) (Q W A₀ M₀ : ℤ) (D0 : ℤ → ℤ → Prop) (D1 : ℤ → Prop) (D2 : ℤ → ℤ → Prop) (D3 : ℤ → Prop) (D4 : ℤ → ℤ → Prop) (D5 : ℤ → Prop) : Prop where
  one : SrcOk L.src1 Q W A₀ D0 D1 D2 D3
  M : ∀ z x, |(L.M z x).val| ≤ M₀
  adm : ∀ z, |(L.adm z).val| ≤ Q
  dM : ∀ z x, |z| ≤ Q → |x| ≤ Q → D4 z x
  da : ∀ z, |z| ≤ Q → D5 z

structure Fr2Ok (Q : ℤ) (B : Frame2) : Prop where
  n0 : |B.n0| ≤ Q
  n1 : |B.n1| ≤ Q
  s0 : |B.s0| + 1 ≤ Q
  s1 : |B.s1| + 2 ≤ Q
  p0 : |B.p0| + 1 ≤ Q
  p1 : |B.p1| + 2 ≤ Q
  x1 : |B.x1| ≤ Q

theorem Fr2Ok.one {B : Frame2} (h : Fr2Ok Q B) : FrOk Q B.one := ⟨h.n0, h.n1, by have := h.s0; simp only [Frame2.one]; omega, by have := h.s1; simp only [Frame2.one]; omega, by have := h.p1; simp only [Frame2.one]; omega⟩

theorem Fr2Ok.two {B : Frame2} (h : Fr2Ok Q B) : FrOk Q B.two := ⟨h.n0, h.n1, by have := h.p0; simp only [Frame2.two]; omega, by have := h.p1; simp only [Frame2.two]; omega, h.x1⟩

variable (H : LayOk L Q W A₀ M₀ D0 D1 D2 D3 D4 D5) (hQ : Q ≤ Far σ) (hF : W + A₀ + M₀ ≤ 2 ^ 50 * Far σ)
include H hQ hF

theorem low2_safe {B : Frame2} (hB : Fr2Ok Q B) {i : ℤ} (hi : |i| ≤ Q) : C.RangeLIS.BelowHalf.Sel.Layer.low2.Safe σ L B i D0 D1 D2 D3 D4 D5 := by
  have hp := far_pos (σ := σ)
  have h0 := hB.s0; have h1 := hB.s1; have h2 := hB.p1
  refine ⟨H.one.dl i hi, ?_, ?_⟩
  · rintro _ rfl h
    exact H.one.da _ (by have := abs_le.1 (show |B.s0| ≤ Q by omega); have := abs_le.1 (show |B.s1| ≤ Q by omega); rw [abs_le]; omega)
  · rintro _ rfl _
    exact wd_fit (by have := abs_le.1 (show |B.p1| ≤ Q by omega); rw [abs_le]; omega)

/-- The readers of the second stage. -/
theorem src2_ok {B : Frame2} (hB : Fr2Ok Q B) {T : Tree} (hT : TreeOk Q T) :
    SrcOk (L.src2 B T) Q (W + A₀) M₀ (fun i p => True → C.RangeLIS.BelowHalf.Sel.Tree.best.Safe σ L.src1 B.one T i p B.s0 B.s1 D0 D1 D2 D3) (fun i => C.RangeLIS.BelowHalf.Sel.Layer.low2.Safe σ L B i D0 D1 D2 D3 D4 D5) D4 D5 where
  small := src2_small H.one.small H.M fun z => (abs_le.1 (H.adm z)).1
  adm z _ := (abs_le.1 (H.adm z)).2
  dF i z hi hz _ := best_safe H.one hQ (by have := (abs_nonneg _).trans (H.M 0 0); omega) hB.one hT hi hz (by have := hB.s1; omega)
  dl i hi := low2_safe H hQ hF hB hi
  dM := H.dM
  da := H.da

omit H hF in
theorem upto_safe {b a : ℤ} (hb : |b| ≤ Q) (ha : -Q ≤ a) : C.RangeLIS.BelowHalf.Sel.upto.Safe σ b a := by
  have hp := far_pos (σ := σ)
  refine ⟨fun b a => |b| ≤ Q ∧ -Q ≤ a, ⟨hb, ha⟩, ?_⟩
  rintro b a ⟨hb, ha⟩
  exact ⟨fun _ => ⟨hb, by omega⟩, fun _ => wd_fit (by rw [abs_le] at *; omega)⟩

omit H hF hQ in
theorem upto_in (b : ℤ) : ∀ (n : ℕ) (a : ℤ), (b + 1 - a).toNat ≤ n → (upto b a).val.length ≤ n ∧ ∀ x ∈ (upto b a).val, a ≤ x ∧ x ≤ b
  | 0, a, h => by rw [upto]; simp [show ¬ a ≤ b by omega]
  | n + 1, a, h => by
    rw [upto]
    by_cases hl : a ≤ b
    · simp only [val_bind, val_ite, val_pure, hl, if_true]
      obtain ⟨h1, h2⟩ := upto_in b n (a + 1) (by omega)
      refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨le_rfl, hl⟩
      · have := h2 x hx; omega
    · simp [hl]

/-- **Both trees.** -/
theorem two_build {B : Frame2} (hB : Fr2Ok Q B) (hp : B.p1 - B.p0 ≤ Far σ) {es : List ℤ} (he : ∀ e ∈ es, |e| + 1 ≤ Q) (hl : (es.length : ℤ) ≤ Far σ) : C.RangeLIS.BelowHalf.Sel.Two.build.Safe σ L B es D0 D1 D2 D3 D4 D5 := by
  have h0 := hB.p0; have h1 := hB.p1; have h2 := far_pos (σ := σ)
  have hW := (abs_nonneg _).trans (H.M 0 0)
  have b0 := abs_le.1 (show |B.p0| ≤ Q - 1 by omega); have b1 := abs_le.1 (show |B.p1| ≤ Q - 2 by omega)
  refine ⟨tree_build H.one hQ (by omega) hB.one hB.s0 hB.s1 he hl, wd_fit (by rw [abs_le]; omega), upto_safe (Q := Q) hQ (by omega) (by omega), ?_⟩
  rintro _ rfl _ rfl
  obtain ⟨u1, u2⟩ := upto_in B.p1 _ (B.p0 + 1) le_rfl
  exact tree_build (src2_ok H hQ hF hB (tree_ok H.one hB.one hB.s0 hB.s1 he)) hQ hF hB.two h0 h1 (fun e he => by have := u2 e he; have := (abs_le (a := e) (b := Q - 1)).2 (by omega); omega) (by omega)

omit H hF hQ in
/-- The borders from the points of a term. -/
theorem edges_in {s0 s1 : ℤ} {Z : List Point} (h0 : |s0| + 1 ≤ Q) (h1 : |s1| + 2 ≤ Q) : (edges s0 s1 Z).val.length ≤ Z.length ∧ ∀ e ∈ (edges s0 s1 Z).val, |e| + 1 ≤ Q := by
  simp only [edges, val_bind, val_filterL, val_lenL, val_mapL, val_ofPair]
  generalize hF : Z.filter (fun z => decide (s0 < z.2 ∧ z.2 ≤ s1)) = F
  have p := msort_perm DynLIS.CubeOuter.O2.byKey F.length F
  refine ⟨by rw [List.length_map, p.length_eq, ← hF]; exact List.length_filter_le _ _, fun e he => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
  have hz := p.mem_iff.1 hz
  rw [← hF] at hz
  have hz := of_decide_eq_true (List.mem_filter.1 hz).2
  have a := abs_le.1 (show |s0| ≤ Q - 1 by omega); have b := abs_le.1 (show |s1| ≤ Q - 2 by omega)
  have : |z.2| ≤ Q - 1 := by rw [abs_le]; omega
  omega

omit H hF hQ in
theorem edges_safe {s0 s1 : ℤ} {Z : List Point} (hl : (Z.length : ℤ) ≤ Far σ) : C.RangeLIS.BelowHalf.Sel.edges.Safe σ s0 s1 Z := by
  refine ⟨filterL_safe σ fun _ _ => trivial, ?_, ?_⟩
  · rintro _ rfl
    have h := far_pos (σ := σ)
    have : (Z.filter fun z => decide (s0 < z.2 ∧ z.2 ≤ s1)).length ≤ Z.length := List.length_filter_le _ _
    exact len_ok (by rw [val_filterL]; omega)
  · rintro _ rfl _ rfl _ rfl; exact mapL_safe σ fun _ _ => trivial

/-- **The selectors of a layer.** -/
theorem legs_build {B : Frame2} (hB : Fr2Ok Q B) (hp : B.p1 - B.p0 ≤ Far σ) {Z : List Point} (hl : (Z.length : ℤ) ≤ Far σ) : C.RangeLIS.BelowHalf.Sel.buildLegs.Safe σ L B Z D0 D1 D2 D3 D4 D5 := by
  refine ⟨edges_safe hl, ?_⟩
  rintro _ rfl
  obtain ⟨e1, e2⟩ := edges_in (Z := Z) hB.s0 hB.s1
  exact two_build H hQ hF hB hp e2 (by omega)

omit H hF hQ in
/-- **The selectors of a short term.** -/
theorem short_build {S : Src} (H : SrcOk S Q W M₀ D0 D1 D2 D3) (hQ : Q ≤ Far σ) (hF : W + M₀ ≤ 2 ^ 50 * Far σ) {B : Sel.Frame} (hB : FrOk Q B) (h0 : |B.s0| + 1 ≤ Q) (h1 : |B.s1| + 2 ≤ Q) {Z : List Point}
    (hl : (Z.length : ℤ) ≤ Far σ) : C.RangeLIS.BelowHalf.Sel.buildShort.Safe σ S B Z D0 D1 D2 D3 := by
  refine ⟨edges_safe hl, ?_⟩
  rintro _ rfl
  obtain ⟨e1, e2⟩ := edges_in (Z := Z) h0 h1
  exact tree_build H hQ hF hB h0 h1 e2 (by omega)

end RangeLIS.Machine.BelowStart
