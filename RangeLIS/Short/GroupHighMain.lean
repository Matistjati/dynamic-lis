import RangeLIS.Short.GroupHighSpec

/-!
# Short proof: one high term, **`highT_spec`**: result and time for a list of pairs

**Paper:** `lem:group-points`, a high term: "in `≲ 1 + ℓ + ν + k_t + P` time" for the pairs of the list with ends in the term; `Q ≲ 1` layers.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass
open OldRow (Old Req)

section
variable {τ : Type} {Q : ℕ} {K : Fin Q → LayDesk τ} {t : Term} {Go G : Group} {a b : ℤ} {nF nT : ℕ} {lo l : Fin Q → Layer} {κ φ ρ w M : ℕ} {First : ℕ → ℤ → ℤ → ℤ → Prop}

/-- All runs of a list of visits. -/
def vruns (V : List Visit) : ℕ := (V.map fun v => v.runs.length).sum

/-- **One layer for all pairs.** -/
theorem useT_spec (H : HighSit K t Go G a b nF nT lo l κ φ ρ w M) (hF : ∀ (q : Fin Q) x z p, First q x z p → (l q).First G.T x z p) {n : ℕ} {v : Fin n → Visit} (g : ∀ i, (v i).Ok t Go G a b First) (o : ∀ i j, i < j → (v i).Before (v j)) (len : n ≤ M)
    (q : Fin Q) {m0 m1 : Fin n → Option ℤ} {c0 c1 : Fin n → Option (ℤ × ℤ)} (h0 : ∀ i p, hitF (c0 i) (m0 i) = some p ↔ (l q).First G.T (v i).xl t.C₀ p) (h1 : ∀ i p, hitF (c1 i) (m1 i) = some p ↔ (l q).First G.T (v i).xh t.C₁ p) :
    ∃ u : Fin n → Option (ℤ × ℤ × ℤ), (useT t w (List.ofFn fun i => (v i, m0 i, m1 i)) (K q, List.ofFn c0, List.ofFn c1)).val = List.ofFn u ∧
      (∀ i, (∀ y, u i = some y → (∃ pm pp, 1 ≤ (l q).W ∧ EdgeLow (l q) t G.T ((v i).lo.map trip) pm ∧ EdgeHigh (l q) t G.T ((v i).up.map trip) pp) ∧ LayRight t G.F (l q) (v i).i (v i).z y) ∧ (u i ≠ none ↔ 1 ≤ (l q).W ∧ loU (l q) G.T t (v i) q ∧ upU (l q) G.T t (v i) q)) ∧
      (useT t w (List.ofFn fun i => (v i, m0 i, m1 i)) (K q, List.ofFn c0, List.ofFn c1)).cost ≤ 20 * (big w * pay κ (1 + n + vruns (List.ofFn v) + nF + nT + φ) ρ) + 4 * n + 4 := by
  set U : Fin n → Option LReq := fun i => mkReq t (K q) (v i, m0 i, m1 i) (c0 i, c1 i) with hU
  have M' := fun i => mkReq_spec H hF (g i) q (h0 i) (h1 i)
  have L := H.lay q
  obtain ⟨z1, z1'⟩ := zipT_spec Prod.mk (List.ofFn c0) (List.ofFn c1)
  obtain ⟨z2, z2'⟩ := zipT_spec (mkReq t (K q)) (List.ofFn fun i => (v i, m0 i, m1 i)) (List.ofFn fun i => (c0 i, c1 i))
  rw [zipWith_ofFn] at z1 z2
  change _ = List.ofFn U at z2
  rw [List.length_ofFn] at z1' z2'
  -- the call
  have call : there (List.ofFn U) ≠ [] → List.Forall₂ (fun (r : LReq) y => LayRight t G.F (l q) r.i r.z y) (there (List.ofFn U)) (layerT (K q) t w (there (List.ofFn U))).val ∧
      (layerT (K q) t w (there (List.ofFn U))).cost ≤ 20 * (big w * pay κ (1 + n + vruns (List.ofFn v) + nF + nT + φ) ρ) := fun ne => by
    obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨i0, hi0⟩ := reduce_mem hr0
    have W1 := ((M' i0).1 r0 hi0).1.1
    have ln : (there (List.ofFn U)).length ≤ n := reduce_length U
    obtain ⟨h1, h2⟩ := layerT_spec L H.inn.x H.ends H.names.2.1 W1 H.one H.dp H.size.1 (H.size.2 q) (rs := there (List.ofFn U)) (fun r hr => by obtain ⟨i, hi⟩ := reduce_mem hr; exact ((M' i).1 r hi).2.1)
      (reduce_pairwise fun i j ij r hr r' hr' => by
        obtain ⟨⟨-, -, e2⟩, -, e3, e4, -, e6, -⟩ := (M' i).1 r hr
        obtain ⟨⟨-, d1, -⟩, -, d3, d4, d5, -, -⟩ := (M' j).1 r' hr'
        obtain ⟨b1, b2⟩ := visits_before H.ok L.okN (g i) (g j) (o i j ij)
        have b0 := o i j ij
        exact ⟨by rw [e3, d3]; exact b0.1, by rw [e4, d4]; exact b0.2.1, by rw [e6, d5]; exact b1, b2 _ _ e2 d1⟩) (by omega)
    have lr : lruns (there (List.ofFn U)) ≤ vruns (List.ofFn v) := by
      have := reduce_sum U (fun r => r.runs.length) (fun i => (v i).runs.length) fun i r hr => by rw [((M' i).1 r hr).2.2.2.2.2.2]
      unfold lruns vruns; rw [List.map_ofFn]; exact this
    exact ⟨h1, h2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pay_mono (by omega) le_rfl)))⟩
  obtain ⟨o1, o2⟩ := optT_spec call
  obtain ⟨u, hu, h3⟩ := forall_ofFn o1
  rw [List.length_ofFn] at o2
  unfold useT
  simp only [val_bind, cost_bind, z1, z2]
  refine ⟨u, hu, fun i => ⟨fun y hy => ?_, ?_⟩, by omega⟩
  · rcases h3 i with ⟨h4, -⟩ | ⟨r, y', h4, h5, h6⟩
    · rw [h4] at hy; cases hy
    · rw [h5] at hy; obtain rfl := Option.some.inj hy
      obtain ⟨⟨W1, e1, e2⟩, -, e3, e4, -⟩ := (M' i).1 r h4
      rw [e3, e4] at h6
      exact ⟨⟨_, _, W1, e1, e2⟩, h6⟩
  · rw [← (M' i).2]
    rcases h3 i with ⟨h4, h5⟩ | ⟨r, y', h4, h5, h6⟩
    · have h5 : mkReq t (K q) (v i, m0 i, m1 i) (c0 i, c1 i) = none := h5
      rw [h4, h5]; simp
    · have h4 : mkReq t (K q) (v i, m0 i, m1 i) (c0 i, c1 i) = some r := h4
      rw [h4, h5]; simp

theorem sum_ofFn_le {n c : ℕ} (f : Fin n → ℕ) (h : ∀ i, f i ≤ c) : (List.ofFn f).sum ≤ n * c := by
  have := List.sum_le_card_nsmul (List.ofFn f) c fun x hx => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact h i
  simpa using this

/-- A counted pass over `Q` places. -/
theorem traverse_ofFn {α β : Type} {n c : ℕ} (f : α → Steps β) (x : Fin n → α) (h : ∀ i, (f (x i)).cost ≤ c) : (traverseL f (List.ofFn x)).val = List.ofFn (fun i => (f (x i)).val) ∧ (traverseL f (List.ofFn x)).cost ≤ n * (c + 1) + 1 := by
  refine ⟨by rw [val_traverseL, List.map_ofFn]; rfl, ?_⟩
  have := cost_traverseL_le f (List.ofFn x) c fun y hy => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy; exact h i
  rw [List.length_ofFn, Nat.mul_comm] at this; exact this

theorem highT_ofFn (H : HighSit K t Go G a b nF nT lo l κ φ ρ w M) (hF : ∀ (q : Fin Q) x z p, First q x z p → (l q).First G.T x z p) {n : ℕ} {v : Fin n → Visit} (g : ∀ i, (v i).Ok t Go G a b First) (o : ∀ i j, i < j → (v i).Before (v j)) (len : n ≤ M) :
    List.Forall₂ (fun v r => AnsOk G t l v.i v.z (fun q => loU (l q) G.T t v q ∧ upU (l q) G.T t v q) r) (List.ofFn v) (highT t w (List.ofFn K) (List.ofFn v)).val ∧
      (highT t w (List.ofFn K) (List.ofFn v)).cost ≤ (Q + 1) * (60 * (big w * pay κ (1 + n + vruns (List.ofFn v) + nF + nT + φ) ρ)) := by
  set Y := big w * pay κ (1 + n + vruns (List.ofFn v) + nF + nT + φ) ρ with hY
  have Y1 : 1 + n + vruns (List.ofFn v) + nF + nT + φ ≤ Y := (up H.one _).trans ((Nat.le_add_right _ ρ).trans (Nat.le_mul_of_pos_left _ (by unfold big; positivity)))
  -- the sites
  have sl : ∀ i, t.Site (v i).xl ∧ t.Site (v i).xh ∧ (v i).xl ≤ (v i).xh := fun i => by
    obtain ⟨s, hs⟩ := (g i).meets
    have cs := cut_iff.2 hs
    rw [(g i).cut.1, (g i).cut.2]
    exact ⟨(cut_iff.1 ⟨le_rfl, cs.1.trans cs.2⟩).1, (cut_iff.1 ⟨cs.1.trans cs.2, le_rfl⟩).1, cs.1.trans cs.2⟩
  by_cases Q0 : Q = 0
  · -- no pair has a layer that hits
    by_cases n0 : n = 0
    · subst n0; subst Q0
      simp only [List.ofFn_zero, highT, colT, traverseL, foldT, zipT, val_bind, cost_bind, cost_tick, val_mapL, cost_mapL, val_pure, cost_pure, List.map_nil, List.length_nil]
      refine ⟨.nil, ?_⟩
      have : 1 ≤ Y := by omega
      omega
    · obtain ⟨q, -⟩ := H.hit _ _ (sl ⟨0, by omega⟩).1 (g ⟨0, by omega⟩).fin
      exact absurd q.2 (by omega)
  have q0 : Fin Q := ⟨0, by omega⟩
  -- columns
  have mono : ∀ i j, i < j → (v i).xl ≤ (v j).xl ∧ (v i).xh ≤ (v j).xh := fun i j ij => by
    have b := (visits_before H.ok (H.lay q0).okN (g i) (g j) (o i j ij)).1
    have := (sl i).2.2; have := (sl j).2.2; omega
  choose c0 c0v c0a c0c using colT_spec H false (xs := fun i => (v i).xl) (fun i => (sl i).1) (fun i j ij => (mono i j ij).1) len
  choose c1 c1v c1a c1c using colT_spec H true (xs := fun i => (v i).xh) (fun i => (sl i).2.1) (fun i j ij => (mono i j ij).2) len
  have pY : big w * pay κ (2 + n + φ) ρ ≤ 2 * Y := by
    calc _ ≤ big w * pay κ (2 * (1 + n + vruns (List.ofFn v) + nF + nT + φ)) (2 * ρ) := Nat.mul_le_mul_left _ (pay_mono (by omega) (by omega))
      _ = _ := by rw [hY]; unfold pay; ring
  obtain ⟨t0, t0'⟩ := traverse_ofFn (c := 4 * Y) (colT t w false (List.ofFn fun i => (v i).xl)) K fun q => (c0c q).trans (by omega)
  obtain ⟨t1, t1'⟩ := traverse_ofFn (c := 4 * Y) (colT t w true (List.ofFn fun i => (v i).xh)) K fun q => (c1c q).trans (by omega)
  simp only [c0v] at t0; simp only [c1v] at t1
  have fr : ∀ {β : Type} (f : Fin Q → β), List.ofFn f = (List.finRange Q).map f := fun f => List.ofFn_eq_map
  have non : ∀ β : Type, (List.ofFn v).map (fun _ => (none : Option β)) = List.ofFn fun _ : Fin n => none := fun β => by rw [List.map_ofFn]; rfl
  obtain ⟨f0, f0'⟩ := foldT_ofFn maxF (fun _ : Fin n => none) c0 (List.finRange Q)
  obtain ⟨f1, f1'⟩ := foldT_ofFn maxF (fun _ : Fin n => none) c1 (List.finRange Q)
  rw [List.length_finRange] at f0' f1'
  set m0 : Fin n → Option ℤ := fun i => (List.finRange Q).foldr (fun x r => maxF (c0 x i) r) none with hm0
  set m1 : Fin n → Option ℤ := fun i => (List.finRange Q).foldr (fun x r => maxF (c1 x i) r) none with hm1
  -- the layers
  choose u uv ua uc using fun q => useT_spec H hF g o len q (m0 := m0) (m1 := m1) (c0 := c0 q) (c1 := c1 q) (fun i p => col_hits H false (sl i).1 (c := fun q => c0 q i) (fun q => c0a q i) q p) fun i p => col_hits H true (sl i).2.1 (c := fun q => c1 q i) (fun q => c1a q i) q p
  obtain ⟨t2, t2'⟩ := traverse_ofFn (c := 28 * Y) (useT t w (List.ofFn fun i => (v i, m0 i, m1 i))) (fun q => (K q, List.ofFn (c0 q), List.ofFn (c1 q))) fun q => (uc q).trans (by omega)
  simp only [uv] at t2
  obtain ⟨f2, f2'⟩ := foldT_ofFn bestF (fun _ : Fin n => none) u (List.finRange Q)
  set s : Fin n → Option (ℤ × ℤ) := fun i => (List.finRange Q).foldr (fun x r => bestF (u x i) r) none with hs
  obtain ⟨f3, f3'⟩ := foldT_ofFn repF (fun i => (s i, [])) u (List.finRange Q)
  rw [List.length_finRange] at f2' f3'
  simp only [rep_fold] at f3
  have m2 : (List.ofFn s).map (fun s => (s, ([] : List (Option ℤ)))) = List.ofFn fun i => (s i, []) := by rw [List.map_ofFn]; rfl
  have z1 := (zipT_spec Prod.mk (List.ofFn m0) (List.ofFn m1)).2
  have z2 := (zipT_spec Prod.mk (List.ofFn v) (List.ofFn fun i => (m0 i, m1 i))).2
  have z3 := (zipT_spec Prod.mk (List.ofFn fun q => List.ofFn (c0 q)) (List.ofFn fun q => List.ofFn (c1 q))).2
  have z4 := (zipT_spec Prod.mk (List.ofFn K) (List.ofFn fun q => (List.ofFn (c0 q), List.ofFn (c1 q)))).2
  rw [List.length_ofFn] at z1 z2 z3 z4
  have ml : (List.ofFn v).map Visit.xl = List.ofFn fun i => (v i).xl := by rw [List.map_ofFn]; rfl
  have mh : (List.ofFn v).map Visit.xh = List.ofFn fun i => (v i).xh := by rw [List.map_ofFn]; rfl
  rw [← fr] at f0 f1 f2 f3 f0' f1' f2' f3'
  unfold highT
  simp only [val_bind, cost_bind, val_mapL, cost_mapL, ml, mh, t0, t1, non, f0, f1, zipT_ofFn, t2, f2, m2, f3, List.length_ofFn]
  refine ⟨forall_ofFn' fun i => ans_of_layers H (g i) fun q => ua q i, ?_⟩
  have e1 : (Q + 1) * (60 * Y) = 60 * (Q * Y) + 60 * Y := by ring
  have e2 : Q * (4 * Y + 1) = 4 * (Q * Y) + Q := by ring
  have e3 : Q * (28 * Y + 1) = 28 * (Q * Y) + Q := by ring
  have e4 : Q * (n + 2) ≤ 2 * (Q * Y) := by rw [show 2 * (Q * Y) = Q * (2 * Y) by ring]; exact Nat.mul_le_mul_left _ (by omega)
  have e5 : Q ≤ Q * Y := Nat.le_mul_of_pos_right _ (by omega)
  rw [e1]; rw [e2] at t0' t1'; rw [e3] at t2'
  omega

/-- **lem:group-points, one high term.** -/
theorem highT_spec (H : HighSit K t Go G a b nF nT lo l κ φ ρ w M) (hF : ∀ (q : Fin Q) x z p, First q x z p → (l q).First G.T x z p) {V : List Visit} (g : ∀ v ∈ V, v.Ok t Go G a b First) (o : V.Pairwise Visit.Before) (len : V.length ≤ M) :
    List.Forall₂ (fun v r => AnsOk G t l v.i v.z (fun q => loU (l q) G.T t v q ∧ upU (l q) G.T t v q) r) V (highT t w (List.ofFn K) V).val ∧
      (highT t w (List.ofFn K) V).cost ≤ (Q + 1) * (60 * (big w * pay κ (1 + V.length + vruns V + nF + nT + φ) ρ)) := by
  obtain ⟨v, hv⟩ := list_ofFn V
  have := highT_ofFn H hF (v := v) (fun i => g _ (by rw [hv]; simp)) (pairwise_ofFn'.1 (hv ▸ o)) len
  rwa [← hv] at this

end

end RangeLIS.Short.Grp
