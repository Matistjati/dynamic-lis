import RangeLIS.Short.FixedScene

/-!
# lem:fixed, part 6: the scores of the birth, and the present ones made anew

**Paper:** `lem:fixed`, "Few points": "we compute … the signed rectangles of the present scores by lem:static-index and prepare the difference to those of `τ₀` by lem:signed.  This takes `≲ 1 + m + p + k` time.  … The difference is a sum of `k` signed patches by lem:event-mask.  So lem:history with a single part gives a screen with `≲ k` flags and price `≲ k`."

**`base_ok`**: `baseT`.  **`fresh_ok`**: `Base.freshT`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le lg_le_L)
open RangeLIS.BelowHalf.Sel (Marks)
open DynLIS.CubeOuter (lg)
open RangeLIS.PaperText.Below (evsAt)

variable {b : ℕ} {W : Truth} {leg : Bool} {G : Given} {D : ℕ}

/-- A power of the logarithm of `12 n + 1` is one of that of `n`. -/
theorem L_more (n a : ℕ) : L (12 * n + 1) ^ a ≤ L n ^ (2 * a) := by
  have six := six_le n
  have h : L (12 * n + 1) ≤ L n + 4 := by
    unfold L
    refine (Nat.clog_le_iff_le_pow (by norm_num)).2 ?_
    have := Curve.Text.lt_L n
    unfold L at this
    rw [pow_add]; omega
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) a

/-- **`k` events change the scores by `k` patches.** -/
theorem mat_path (hW : W.Ok b) (h : Right leg W G) {u : ℕ} (hD : u ≤ D) : Low.Near (shapeOf leg G) (G.I.own W u D).length (matOf leg W G u) (matOf leg W G D) := by
  cases leg with
  | true => exact (Bottom.legs_path hW h.place h.srcs hD).near
  | false =>
    have m : Marks G.I.a G.I.b G.I.d G.I.e fun x : ℤ => ((G.I.a, x) : PaperText.Below.Pt) := ⟨fun x _ _ => ⟨le_rfl, h.place.slab.2.1⟩, fun x y _ _ l => ⟨le_rfl, l⟩⟩
    exact ((steep_a_path (Ω := Om W.n) (dates_own hW hD) (by have := (Om_big W.n).2; omega) G.I.d G.I.e G.I.d G.I.e h.place.slab.2.1 m).1).near

/-- The scores of the birth. -/
noncomputable def baseOf (leg : Bool) (W : Truth) (G : Given) : Base := ⟨G, r₀Of leg G, r₁Of leg G, (sceneT leg G (ptsOf W G.I G.I.D₀)).val.1, (sceneT leg G (ptsOf W G.I G.I.D₀)).val.2⟩

theorem base_ok : ∃ a, ∀ {b : ℕ} {W : Truth} {leg : Bool} {G : Given}, W.Ok b → Right leg W G → G.Z = ptsOf W G.I G.I.D₀ → (baseT leg G).val = baseOf leg W G ∧ (baseT leg G).cost ≤ L W.n ^ a * (1 + G.Z.length + G.src.length) := by
  obtain ⟨a, ha⟩ := scene_ok
  refine ⟨a + 1, fun {b W leg G} hW h hZ => ?_⟩
  obtain ⟨c, -⟩ := ha G.I.D₀ hW h
  have o := L_one W.n a
  have six := six_le W.n
  rw [← hZ] at c
  have k1 := Nat.mul_le_mul_right (1 + G.Z.length + G.src.length) o
  have k2 : 2 * (L W.n ^ a * (1 + G.Z.length + G.src.length)) ≤ L W.n ^ (a + 1) * (1 + G.Z.length + G.src.length) := by
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  unfold baseOf
  rw [← hZ]
  cases leg with
  | true =>
    have e : (baseT true G).cost = (sceneT true G G.Z).cost + (G.src.length + 1) := by simp [baseT]
    exact ⟨by simp [baseT, r₀Of, r₁Of], by rw [e]; omega⟩
  | false =>
    have e : (baseT false G).cost = (sceneT false G G.Z).cost := by simp [baseT]
    exact ⟨by simp [baseT, r₀Of, r₁Of], by rw [e]; omega⟩

/-- The logarithm of the length of a log. -/
theorem lg_log (b : ℕ) {n N : ℕ} (h : N ≤ n ^ b + n) : lg N ≤ (b + 2) * L n := by
  have t := Curve.Text.lt_L n
  have p : 1 ≤ 2 ^ L n := Nat.one_le_two_pow
  have p' : 1 ≤ (2 ^ L n) ^ b := Nat.one_le_pow _ _ p
  refine DynLIS.CubeBlock.K3.lg_le_of_lt ?_
  have e : 2 ^ ((b + 2) * L n) = (2 ^ L n) ^ b * (2 ^ L n * 2 ^ L n) := by rw [Nat.mul_comm, pow_mul, pow_add, pow_two]
  have h1 : n ^ b ≤ (2 ^ L n) ^ b := Nat.pow_le_pow_left (by omega) _
  rw [e]
  generalize 2 ^ L n = x at *
  have h2 : x ^ b * 4 ≤ x ^ b * x := Nat.mul_le_mul_left _ (by omega)
  have h3 : x ≤ x ^ b * x := Nat.le_mul_of_pos_left _ p'
  have h4 : x ^ b * x * 4 ≤ x ^ b * x * x := Nat.mul_le_mul_left _ (by omega)
  have : x ^ b * (x * x) = x ^ b * x * x := by ring
  omega

/-- **The present scores, made anew.** -/
theorem fresh_ok (b : ℕ) : ∃ a, ∀ {W : Truth} {leg : Bool} {G : Given} {D : ℕ}, W.Ok b → Right leg W G → G.Z = ptsOf W G.I G.I.D₀ → G.I.D₀ ≤ D → let k := (G.I.own W G.I.D₀ D).length
    1 ≤ k → let r := (baseOf leg W G).freshT leg (G.I.own W G.I.D₀ D).reverse
    let M : BelowHalf.Meet.Mat := fun i z => matOf leg W G D i z - matOf leg W G G.I.D₀ i z
    r.cost ≤ L W.n ^ a * (1 + G.Z.length + G.src.length + k) ∧ r.val.1.Reads (shapeOf leg G) (matOf leg W G D) (L W.n ^ a) ∧
      Exact r.val.2.testT (shapeOf leg G) M (L W.n ^ a) ∧ (gapScreen r.val.2).Good (shapeOf leg G) M (L W.n ^ a) (L W.n ^ a * k) (L W.n ^ a * k) := by
  obtain ⟨a₁, h₁⟩ := scene_ok
  obtain ⟨a₂, h₂⟩ := gap_spec
  obtain ⟨a₃, h₃⟩ : ∃ a₃, ∀ n, 12 * (b + 2) + 18 ≤ L n ^ a₃ := ⟨_, fun n => Curve.Text.const_le n _⟩
  refine ⟨a₁ + 2 * a₂ + a₃ + 2, fun {W leg G D} hW h hZ hD => ?_⟩
  intro k hk r M
  have six := six_le W.n
  obtain ⟨c1, c2, ⟨c3, c4⟩, -⟩ := h₁ D hW h
  obtain ⟨-, -, ⟨d3, d4⟩, d5⟩ := h₁ G.I.D₀ hW h
  -- the present points
  have pz : (nowT G.Z (G.I.own W G.I.D₀ D).reverse).val = ptsOf W G.I D := by rw [hZ]; exact now_own hW hD
  obtain ⟨-, -, n1, n2⟩ := now_spec G.Z (G.I.own W G.I.D₀ D).reverse
  rw [pz, List.length_reverse] at n1
  change _ ≤ k + G.Z.length at n1
  have kn : k ≤ W.n ^ b := by
    refine le_trans ?_ hW.short
    show (G.I.own W G.I.D₀ D).length ≤ _
    unfold Place.own evsAt
    refine (List.length_filter_le _ _).trans ?_
    split_ifs <;> simp only [List.length_drop, List.length_take, List.length_map] <;> omega
  have zn : G.Z.length ≤ W.n := by rw [hZ]; exact pts_le hW h.place _
  have n3 := n2 _ (show _ ≤ W.n ^ b + W.n by rw [List.length_reverse]; exact Nat.add_le_add kn zn)
  rw [List.length_reverse] at n3
  change _ ≤ _ * (k + G.Z.length + 1) at n3
  have lgs := lg_log b (le_refl (W.n ^ b + W.n))
  -- the difference
  have dn := pts_le hW h.place D
  have dn' := pts_le hW h.place G.I.D₀
  obtain ⟨g1, g2, g3⟩ := h₂ (12 * W.n + 1) (r₀Of leg G) (r₁Of leg G) G.I.d G.I.e (sceneT leg G (ptsOf W G.I D)).val.2 (sceneT leg G (ptsOf W G.I G.I.D₀)).val.2 M k h.sizes (by omega) (by omega) c4 d4
    (fun i z f => d5 D i z f) (mat_path hW h hD).masks hk
  have ev : r.val = ((sceneT leg G (ptsOf W G.I D)).val.1 G.I.b, (gapT (r₀Of leg G) (r₁Of leg G) G.I.d G.I.e (sceneT leg G (ptsOf W G.I D)).val.2 (sceneT leg G (ptsOf W G.I G.I.D₀)).val.2).val) := by
    simp only [r, Base.freshT, baseOf, val_bind, val_pure, pz]
  have ec : r.cost = (nowT G.Z (G.I.own W G.I.D₀ D).reverse).cost + ((sceneT leg G (ptsOf W G.I D)).cost + (gapT (r₀Of leg G) (r₁Of leg G) G.I.d G.I.e (sceneT leg G (ptsOf W G.I D)).val.2 (sceneT leg G (ptsOf W G.I G.I.D₀)).val.2).cost) := by
    simp only [r, Base.freshT, baseOf, cost_bind, val_bind, cost_pure, pz, Nat.add_zero]
  have p2 : L (12 * W.n + 1) ^ a₂ ≤ L W.n ^ (2 * a₂) := L_more _ _
  have up : ∀ x, x ≤ a₁ + 2 * a₂ + a₃ + 2 → L W.n ^ x ≤ L W.n ^ (a₁ + 2 * a₂ + a₃ + 2) := fun x hx => pow_mono _ hx
  rw [ev, ec]
  refine ⟨?_, fun i z f => ?_, Low.exact_congr g2 (fun _ _ _ => rfl) (p2.trans (up _ (by omega))), Curve.Little.good_mono g3 (fun _ _ _ => rfl) (p2.trans (up _ (by omega))) (Nat.mul_le_mul_right _ (p2.trans (up _ (by omega)))) (Nat.mul_le_mul_right _ (p2.trans (up _ (by omega))))⟩
  · -- the time
    obtain ⟨T, hT⟩ : ∃ T, T = 1 + G.Z.length + G.src.length + k := ⟨_, rfl⟩
    rw [← hT]
    have x1 : (12 * lg (W.n ^ b + W.n) + 18) * (k + G.Z.length + 1) ≤ L W.n ^ (a₃ + 1) * T := by
      refine Nat.mul_le_mul ?_ (by omega)
      have : 12 * lg (W.n ^ b + W.n) + 18 ≤ (12 * (b + 2) + 18) * L W.n := by
        calc _ ≤ 12 * ((b + 2) * L W.n) + 18 * L W.n := by omega
          _ = _ := by ring
      rw [pow_succ]
      exact this.trans (Nat.mul_le_mul_right _ (h₃ W.n))
    have x2 : (sceneT leg G (ptsOf W G.I D)).cost ≤ L W.n ^ a₁ * T := c1.trans (Nat.mul_le_mul_left _ (by omega))
    have x3 := g1.trans (Nat.mul_le_mul p2 (show 1 + (sceneT leg G (ptsOf W G.I D)).val.2.length + (sceneT leg G (ptsOf W G.I G.I.D₀)).val.2.length ≤ 4 * T by have := congrArg List.length hZ; omega))
    have y1 := Nat.mul_le_mul_right T (pow_mono W.n (show a₃ + 1 ≤ a₁ + 2 * a₂ + a₃ + 1 by omega))
    have y2 := Nat.mul_le_mul_right T (pow_mono W.n (show a₁ ≤ a₁ + 2 * a₂ + a₃ + 1 by omega))
    have y3 := Nat.mul_le_mul_right T (pow_mono W.n (show 2 * a₂ ≤ a₁ + 2 * a₂ + a₃ + 1 by omega))
    have y4 : 6 * (L W.n ^ (a₁ + 2 * a₂ + a₃ + 1) * T) ≤ L W.n ^ (a₁ + 2 * a₂ + a₃ + 2) * T := by
      rw [pow_succ _ (a₁ + 2 * a₂ + a₃ + 1), ← Nat.mul_assoc, Nat.mul_comm 6]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ six)
    have y5 : L W.n ^ (2 * a₂) * (4 * T) = 4 * (L W.n ^ (2 * a₂) * T) := by ring
    omega
  · obtain ⟨q1, q2⟩ := c2 G.I.b i z h.place.slab.2.1 le_rfl f fun hl => by
      subst hl
      have f' := feas_full.1 f
      exact (h.srcs.inside f'.1.1 f'.1.2).1.2
    exact ⟨q1, q2.trans (up _ (by omega))⟩

end RangeLIS.Short.Fixed
