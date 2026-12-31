module

public import RangeLIS.BelowHalf.PieceAMake

/-!
# Part 7, the geometry of a small piece: the installation of a high term

`climb` finds the scale `k` of the leg indices: the chain of the span is at most `800 T 2 ^ k` long, as the indices ask, and `(r + 1) (1 + 2 ^ k) T ≤ 4 m` (`leg_fits`), so the indices of a
layer cost `O(m)` to install. **`make_high`**; with `make_short`: **`make_spec`**, for every term.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open DynLIS.CubeOuter (lg Price Stairs)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σs σl : Type} {A : Setup} {K : Inner σs σl} {V : Keep σs σl} {PL PS P₁ P₂ : Price} {e : Entry} {κ κ₁ : ℕ}

theorem buildLeg_eq (K : Inner σs σl) (q : Spot) (e : Entry) (k : ℕ) (M : List Point) : buildLeg K q e k M = match M with
    | [] => do tick; return none
    | _ :: _ => do let s ← (K.legs q).build (winOf e.term k) e.pts M; return some s := by cases M <;> rfl

theorem buildSel_eq (K : Inner σs σl) (q : Spot) (I : Ink) (e : Entry) (G : TermGeo σs σl) {Ps : Array (List Point)} {k : ℕ} {M : List Point} (h : Ps.getD k [] = M) :
    (M = [] → (buildSel K q I e G Ps k).val = none ∧ (buildSel K q I e G Ps k).cost = 1) ∧
    (M ≠ [] → let two := buildLegs (srcL K q I e.term G k M.toArray) (q.frame2 e.term M.toArray.size) e.pts
      (buildSel K q I e G Ps k).val = some ⟨M.toArray, two.val⟩ ∧ (buildSel K q I e G Ps k).cost = M.length + 1 + two.cost) := by
  unfold buildSel
  rw [h]
  cases M with
  | nil => exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  | cons p l => exact ⟨fun h => (List.cons_ne_nil _ _ h).elim, fun _ => ⟨rfl, by simp only [cost_bind, cost_toArrayL, val_toArrayL, cost_pure]; omega⟩⟩

theorem getD_map {α β : Type} (f : α → β) (l : List α) (j : ℕ) (x : α) (y : β) (h : f x = y) : (l.map f).toArray.getD j y = f (l.getD j x) := by
  by_cases hj : j < l.length
  · simp [Array.getD, hj, List.getD_eq_getElem]
  · simp [Array.getD, hj, List.getD_eq_default _ _ (not_lt.1 hj), h]

/-- The sum of the costs. -/
theorem high_sum {d m T g u v c₁ c₂ c₃ c₄ : ℕ} (hT : 1 ≤ T) (hg : 1 ≤ g) (h1 : c₁ ≤ (40 * g + 5 * d) * (m + 1)) (h2 : c₂ ≤ g + 2) (h3 : c₃ ≤ (5 * u * m + 1 + 1) * d + 1)
    (h4 : c₄ ≤ d * (m + 1 + 2 * v * m + 2) + 2) : c₁ + c₂ + c₃ + 2 * (d + 1) + c₄ ≤ (45 * g + 5 * u + 2 * v + 30) * ((d + 1) * (m + T)) := by
  generalize hX : (d + 1) * (m + T) = X
  have x1 : m + 1 ≤ X := by rw [← hX]; nlinarith
  have x2 : d * (m + 1) + (m + 1) ≤ X := by rw [← hX]; nlinarith
  have x3 : g * (m + 1) ≤ g * X := Nat.mul_le_mul_left _ x1
  have x4 : u * (d * m) ≤ u * X := Nat.mul_le_mul_left _ (by nlinarith)
  have x5 : v * (d * m) ≤ v * X := Nat.mul_le_mul_left _ (by nlinarith)
  have x6 : g ≤ g * X := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : (40 * g + 5 * d) * (m + 1) = 40 * (g * (m + 1)) + 5 * (d * (m + 1)) := by ring
  have e2 : (5 * u * m + 1 + 1) * d + 1 = 5 * (u * (d * m)) + 2 * d + 1 := by ring
  have e3 : d * (m + 1 + 2 * v * m + 2) + 2 = d * (m + 1) + 2 * (v * (d * m)) + 2 * d + 2 := by ring
  have e4 : (45 * g + 5 * u + 2 * v + 30) * X = 45 * (g * X) + 5 * (u * X) + 2 * (v * X) + 30 * X := by ring
  have x7 : d ≤ d * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

/-- **A high rectangle.** -/
theorem make_high (H : Imported K V PL PS) (h₂ : LegSel P₂) (hA : A.Good) (hs : Seat A.q A.Z₀ e) (hk : e.term.kind = .high) (hκ₁ : A.κ + (PL.unit A.q.n 0 + PS.unit A.q.n 0) ≤ κ₁)
    (hκ : 3 * (lg A.q.n * (κ₁ + 1) + 1) + P₂.unit A.q.n κ₁ ≤ κ) : let r := make K A.q A.I A.q.ws.length e
    ((e.term.kind = .high ↔ ∃ Ls, r.val.1 = .high Ls) ∧ Fixed K A.q A.I A.W e.term κ κ A.Z₀ (A.layers e) r.val) ∧ Own V A.q e.term e.pts.length e.pts 0 r.val.1 r.val.2 ∧
      r.cost ≤ (45 * lg A.q.n + 5 * PL.unit A.q.n 0 + 2 * P₂.unit A.q.n κ₁ + 30) * ((A.q.ws.length + 1) * (e.pts.length + A.q.T)) := by
  have hq := hA.spot
  have hT := hq.scale.1
  have ht := hs.takes
  have L := lot_of hq hA.holds e.term.l e.term.w
  have wp := fun k => winOf_pts hA.holds e.term k
  rw [← hs.pts] at L wp
  obtain ⟨s1, s2⟩ := layersS_spec (B := A.q.B) L.sorted A.q.ws
  have s3 := layersS_cost (B := A.q.B) L.size A.q.ws
  have hH : (layersS A.q.B A.q.ws e.pts).val.1 ≤ e.pts.length := by
    rw [s1]; exact (DynLIS.lis_le_length _).trans (by rw [List.length_map])
  have hh := hs.high hk
  rw [← s1] at hh
  have rim : ∀ ps : Array Point, ps.toList ∈ A.layers e → Rim A.q e.term ps := fun ps h => rim_of hA.holds hs h
  have wid : ∀ M ∈ A.layers e, M.length ≤ e.pts.length ∧ M.length * (layersS A.q.B A.q.ws e.pts).val.1 ≤ A.q.B * e.pts.length ∧ ∀ p ∈ M, p ∈ e.pts := fun M hM => by
    have a := rim_width hq hA.holds hs hk hM
    obtain ⟨r, hr⟩ := mem_layers L.sorted hM
    refine ⟨(Nat.le_mul_of_pos_right _ hT).trans a, by rw [hr, s1]; exact layer_size _ _ _ _, fun p hp => ?_⟩
    rw [hr] at hp; exact (mem_layer.1 hp).2.1
  have len : (A.layers e).length = A.q.ws.length := by rw [Setup.layers, s2, List.length_map]
  have cl := climb_spec (H := (layersS A.q.B A.q.ws e.pts).val.1) (S := 800 * A.q.T) (layersS A.q.B A.q.ws e.pts).val.1 0 (by
    rw [Nat.zero_add]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [pow_zero, mul_one] at cl
  simp only [make, if_pos (Kind.isHigh_iff.2 hk), val_bind, val_pure, cost_bind, cost_pure, val_toArrayL, cost_toArrayL, val_traverseL]
  have eL : (layersS A.q.B A.q.ws e.pts).val.2 = A.layers e := rfl
  rw [eL]
  generalize (layersS A.q.B A.q.ws e.pts).val.1 = Hh at *
  generalize hc : climb Hh Hh (800 * A.q.T) 0 = cb at *
  obtain ⟨-, k2, k3, k4⟩ := cl
  set k := cb.val with hkdef
  have big : ∀ M ∈ A.layers e, (M.length + 1) * (1 + 2 ^ k) * A.q.T ≤ 4 * e.pts.length := fun M hM => leg_fits hq.bins hh hH (wid M hM).2.1 k3
  -- the leg indices
  have leg : ∀ M ∈ A.layers e, (M = [] → (buildLeg K A.q e k M).val = none) ∧ (M ≠ [] → ∃ s, (buildLeg K A.q e k M).val = some s ∧ V.legs A.q s (winOf e.term k) e.pts M 0) ∧
      (buildLeg K A.q e k M).cost ≤ 5 * PL.unit A.q.n 0 * e.pts.length + 1 := fun M hM => by
    obtain ⟨r, hr⟩ := mem_layers L.sorted hM
    obtain ⟨b1, b2⟩ := (H.legs A.q hT).2.1 (winOf e.term k) e.pts M L.sorted L.small
      (by unfold DynLIS.CubeBlock.Low; rw [wp, ← s1]; exact k2.trans (le_of_eq (by simp only [winOf]; ring)))
      (by rw [hr]; exact (layer_anti L.sorted r).imp fun h => ⟨h.2, h.1⟩) (fun p hp => by rw [wp]; exact (wid M hM).2.2 p hp) (by rw [wp]; exact L.size)
    rw [wp] at b1 b2
    have pr : (M.length + 1) * (1 + 2 ^ k) ≤ 4 * e.pts.length := (Nat.le_mul_of_pos_right _ hT).trans (big M hM)
    have c1 : PL.unit A.q.n 0 * (e.pts.length + (M.length + 1) * (1 + 2 ^ k)) ≤ 5 * PL.unit A.q.n 0 * e.pts.length := by
      calc _ ≤ PL.unit A.q.n 0 * (5 * e.pts.length) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    rw [buildLeg_eq]
    cases M with
    | nil => exact ⟨fun _ => rfl, fun h => absurd rfl h, by simp only [cost_bind, cost_tick, cost_pure]; omega⟩
    | cons p l => exact ⟨fun h => (List.cons_ne_nil _ _ h).elim, fun _ => ⟨_, rfl, b1⟩, by simp only [cost_bind, cost_pure]; exact (Nat.le_succ_of_le (b2.trans c1))⟩
  have mem : ∀ j, (A.layers e).getD j [] ≠ [] → (A.layers e).getD j [] ∈ A.layers e ∧ j < A.q.ws.length := fun j hj => by
    have h : j < (A.layers e).length := by by_contra h; exact hj (List.getD_eq_default _ _ (not_lt.1 h))
    rw [List.getD_eq_getElem _ _ h]; exact ⟨List.getElem_mem h, by omega⟩
  set G := ((A.layers e).map fun M => (buildLeg K A.q e k M).val).toArray with hG
  have Gv : ∀ j, G.getD j none = (buildLeg K A.q e k ((A.layers e).getD j [])).val := fun j => getD_map _ _ j [] none (by rw [buildLeg_eq]; rfl)
  have Sv := fun j => buildSel_eq K A.q A.I e (.high G) (Ps := (A.layers e).toArray) (k := j) (M := (A.layers e).getD j []) (by simp)
  -- the states
  have own : ∀ S : Array (Option LayerSt), S.size = A.q.ws.length → (∀ j L, S.getD j none = some L → (A.layers e).getD j [] ≠ [] ∧ L.ps.toList = (A.layers e).getD j []) →
      Own V A.q e.term e.pts.length e.pts 0 (.high S) (.high G) := fun S hS h => by
    refine ⟨by rw [hS, hG]; simp [len], k, fun j L' hL => ?_⟩
    obtain ⟨n1, n2⟩ := h j L' hL
    obtain ⟨s, s4, s5⟩ := (leg _ (mem j n1).1).2.1 n1
    refine ⟨?_, s, by rw [Gv]; exact s4, 0, le_rfl, by rw [n2]; exact s5⟩
    have := big _ (mem j n1).1
    rwa [← n2, Array.length_toList] at this
  -- one layer
  have one : ∀ j, (A.layers e).getD j [] ≠ [] → let ps := ((A.layers e).getD j []).toArray
      let two := buildLegs (srcL K A.q A.I e.term (.high G) j ps) (A.q.frame2 e.term ps.size) e.pts
      LayerFixed K A.q A.I A.W e.term (.high G) κ κ A.Z₀ j ⟨ps, two.val⟩ ∧ two.cost ≤ P₂.unit A.q.n κ₁ * (e.pts.length + ps.size) := fun j hj => by
    intro ps two
    obtain ⟨m1, m2⟩ := mem j hj
    have r := rim ps m1
    let S : Array (Option LayerSt) := ((List.range A.q.ws.length).map fun i => if i = j then some ⟨ps, ⟨.one 0 0, .one 0 0⟩⟩ else none).toArray
    have Sj : ∀ i, S.getD i none = if i = j then some ⟨ps, ⟨.one 0 0, .one 0 0⟩⟩ else none := fun i => by
      by_cases hi : i < A.q.ws.length
      · simp [S, Array.getD, hi]
      · rw [if_neg (by omega)]; simp [S, Array.getD, hi]
    have o := own S (by simp [S]) fun i L' h => by
      rw [Sj] at h
      split_ifs at h with c
      cases h; subst c; exact ⟨hj, rfl⟩
    have rd := own_reads H hT ht (B := .high S) (fun Ls h i L' h' => by
      cases h; rw [Sj] at h'; split_ifs at h' with c; cases h'; exact r) o j _ (by rw [Sj, if_pos rfl])
    have sz : 0 < ps.size := by simp only [ps, List.size_toArray]; exact List.length_pos_iff.2 hj
    exact layer_fixed h₂ hA hs r sz (by have := (wid _ m1).1; have := L.size; simp only [ps, List.size_toArray]; omega) (reads_more (by omega) rd.1) (reads_more (by omega) rd.2) (by omega) hκ
  have selc : ∀ j < A.q.ws.length, (buildSel K A.q A.I e (.high G) (A.layers e).toArray j).cost ≤ e.pts.length + 1 + 2 * P₂.unit A.q.n κ₁ * e.pts.length := fun j _ => by
    by_cases hj : (A.layers e).getD j [] = []
    · rw [((Sv j).1 hj).2]; omega
    · have c := (one j hj).2
      have w := (wid _ (mem j hj).1).1
      rw [((Sv j).2 hj).2]
      refine Nat.add_le_add (by omega) (c.trans ?_)
      calc _ ≤ P₂.unit A.q.n κ₁ * (2 * e.pts.length) := Nat.mul_le_mul_left _ (by simp only [List.size_toArray]; omega)
        _ = _ := by ring
  obtain ⟨d1, d2, d3⟩ := each_spec _ _ selc
  have dv : ∀ j, (each A.q.ws.length (buildSel K A.q A.I e (.high G) (A.layers e).toArray)).val.getD j none = (buildSel K A.q A.I e (.high G) (A.layers e).toArray j).val := fun j => by
    rw [d2]
    split_ifs with h
    · rfl
    · exact (((Sv j).1 (List.getD_eq_default _ _ (by omega))).1).symm
  generalize hE : each A.q.ws.length (buildSel K A.q A.I e (.high G) (A.layers e).toArray) = E at *
  refine ⟨⟨⟨fun _ => ⟨_, rfl⟩, fun _ => hk⟩, by rw [d1, len], fun j => ?_⟩, own _ d1 fun j L' h => ?_, ?_⟩
  · rw [dv]
    by_cases hj : (A.layers e).getD j [] = []
    · rw [((Sv j).1 hj).1]; exact hj
    · rw [((Sv j).2 hj).1]; exact ⟨rfl, (one j hj).1⟩
  · rw [dv] at h
    by_cases hj : (A.layers e).getD j [] = []
    · rw [((Sv j).1 hj).1] at h; cases h
    · rw [((Sv j).2 hj).1] at h; cases h; exact ⟨hj, rfl⟩
  · have t1 := cost_traverseL_le (buildLeg K A.q e k) (A.layers e) _ fun M hM => (leg M hM).2.2
    have kl : cb.cost ≤ lg A.q.n + 2 := by
      have : k ≤ lg A.q.n + 1 := by
        rcases k3 with h | h
        · omega
        · have a : 2 ^ (k - 1) < 2 ^ lg A.q.n := by
            have := DynLIS.CubeBlock.K3.lt_two_pow_lg A.q.n
            have := L.size
            have : 2 ^ (k - 1) ≤ 800 * A.q.T * 2 ^ (k - 1) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 a
          omega
      omega
    rw [List.length_map, len]
    rw [len] at t1
    have := high_sum hT (DynLIS.CubeBlock.K3.one_le_lg A.q.n) s3 kl t1 d3
    omega

/-- **Every term of the partition.** -/
def make_spec (PL PS : Price) : {P : Price // ∀ {σs σl : Type} {K : Inner σs σl} {V : Keep σs σl} (A : Setup) (e : Entry) (κ : ℕ), Imported K V PL PS → A.Good → Seat A.q A.Z₀ e →
    P.unit A.q.n A.κ ≤ κ → let r := make K A.q A.I A.q.ws.length e
    ((e.term.kind = .high ↔ ∃ Ls, r.val.1 = .high Ls) ∧ Fixed K A.q A.I A.W e.term κ κ A.Z₀ (A.layers e) r.val) ∧ Own V A.q e.term e.pts.length e.pts 0 r.val.1 r.val.2 ∧
      r.cost ≤ P.unit A.q.n A.κ * ((A.q.ws.length + 1) * (e.pts.length + A.q.T))} := by
  obtain ⟨P₁, h₁⟩ := shortSel
  obtain ⟨P₂, h₂⟩ := legSel
  obtain ⟨P, hP⟩ : Cheap fun n κ => (45 * lg n + 5 * PL.unit n 0 + 2 * P₂.unit n (κ + (PL.unit n 0 + PS.unit n 0)) + 30) +
    (PS.unit n 0 + P₁.unit n (κ + (PL.unit n 0 + PS.unit n 0))) + (3 * (lg n * ((κ + (PL.unit n 0 + PS.unit n 0)) + 1) + 1) + (κ + (PL.unit n 0 + PS.unit n 0))) := by cheap
  refine ⟨P, fun A e κ H hA hs hκ => ?_⟩
  have p := hP A.q.n A.κ
  beta_reduce at p
  by_cases hk : e.term.kind = .high
  · obtain ⟨a1, a2, a3⟩ := make_high (κ₁ := A.κ + (PL.unit A.q.n 0 + PS.unit A.q.n 0)) (κ := κ) H h₂ hA hs hk le_rfl (by omega)
    exact ⟨a1, a2, a3.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · obtain ⟨a1, a2, a3⟩ := make_short (κ₁ := A.κ + (PL.unit A.q.n 0 + PS.unit A.q.n 0)) (κ := κ) H h₁ hA hs hk le_rfl (by omega) A.q.ws.length (A.layers e)
    exact ⟨a1, a2, a3.trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))⟩

end RangeLIS.BelowHalf.Piece
