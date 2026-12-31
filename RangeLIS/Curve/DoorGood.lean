import RangeLIS.Curve.DoorLayers
import RangeLIS.Curve.WCCount

/-!
# E1: the door is right

**Paper:** `lem:query`, `lem:assignments`.

* `owner_spec`: among the terms with the exit `j` exactly one owns the pair, and the program finds it.
* `serving`: a generation in use at the date `t` serves at `t`, seen from any later date.
* **`door_good`**: every clause of `Rates.Door.Good`, from the logs, the terms, and E2 at the small high cells.

The cases of the text that need a word: a pair `(j, j)` is owned by a small triangle, and `near` lists it, since `c₁ ≤ j ≤ c₂`; two ends in one small crossing are one pair of one term; a layer without a pivot between the ends gives the empty list, and `layered` says that another layer attains the score; pivots of one layer have different heights, so nothing is asked of equal ones.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.PaperText.Below (bits)
open DynLIS.CubeOuter (lg)

/-! ### The owner of a pair -/

theorem owner_spec {x j : ℤ} : ∀ L : List (Gen × Term), (∃ c ∈ L, c.2.dom.Owns x j) → (∃ c ∈ L, (ownerT x j L).val = some c ∧ c.2.dom.Owns x j) ∧ (ownerT x j L).cost ≤ L.length + 1
  | [], h => by obtain ⟨c, hc, -⟩ := h; cases hc
  | c :: L, h => by
    by_cases k : c.2.dom.Owns x j
    · simp only [ownerT, if_pos k, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
      exact ⟨⟨c, List.mem_cons_self, rfl, k⟩, by omega⟩
    · obtain ⟨⟨c', h1, h2, h3⟩, h4⟩ := owner_spec L (by
        obtain ⟨c', h1, h2⟩ := h
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd h2 k
        · exact ⟨c', h1, h2⟩)
      simp only [ownerT, if_neg k, val_bind, cost_bind, cost_tick, List.length_cons]
      exact ⟨⟨c', List.mem_cons_of_mem _ h1, h2, h3⟩, by omega⟩

variable {W : Truth} {I : Place} {G : History} {w D t : ℕ} {g : Gen}

/-- A generation in use at the date `t` serves at this date. -/
theorem serving (h : G.Good w) (h1 : I.D₀ ≤ t) (h2 : t ≤ D) (hg : g ∈ G.V (I.loc W t)) : I.Serving W G g D t := by
  refine ⟨Place.date_le h1 (h.birth_le hg), ?_⟩
  unfold Place.until_
  split_ifs with c
  · exact h2
  · obtain ⟨v, e, v1, v2⟩ := h.ends_exists (Place.loc_mono h1 h2) hg c
    rw [h.last_ends e v2]
    obtain ⟨a1, -, a3⟩ := Place.date_spec (I := I) (W := W) (h1.trans h2) v2
    by_contra k
    have := Place.loc_mono (W := W) (I := I) a1 (not_le.1 k).le
    omega

/-! ### The door -/

theorem points_mono {f : List (ℤ × ℤ) → Steps (List ℤ)} {M : BelowHalf.Meet.Mat} {ok : ℤ → ℤ → Prop} {κ κ' P : ℕ} (h : Rates.Points f M ok κ P) (hκ : κ ≤ κ') : Rates.Points f M ok κ' P :=
  fun L h1 h2 => ⟨(h L h1 h2).1, (h L h1 h2).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hκ) _)⟩

variable {Φ : Step} {Ψ : Sense Φ} {N : Num} {K : ℕ} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {r : Script (Φ.make N A A')}

/-- **E1**: the door of a step that uses `doorT` is right at every kept date. -/
theorem door_good (E : Doors Φ) (h : Body Ψ N K Z Z' W r) {K' : ℕ} (hn : NearGoal E Ψ N K' Z Z' W r) (hK : 1 ≤ K) (hV : 20 * (K + 1) ^ 2 * bits W.n ≤ K') : DoorGoalK Ψ N K' Z Z' W r := by
  intro k D hk t h1 h2
  let M := Ψ.m N Z Z' W r
  have F := h.frame
  have sh := F.shows
  have hG := F.good
  have ends := sh.ends
  have hL := F.log k D hk
  have hKd := F.kinds k D hk
  have now : t ≤ r.now := h2.trans hk.le.2.2
  have lt : r.I.loc W t ≤ r.I.loc W D := Place.loc_mono h1 h2
  have b1 := one_le_bits W.n
  have lb := lg_le_bits W.n
  -- the constants
  have c0 : (K + 1) ^ 2 = K * K + 2 * K + 1 := by ring
  have c1 : 20 * (K + 1) ^ 2 ≤ K' := (Nat.le_mul_of_pos_right _ b1).trans hV
  have c2 : (2 * lg W.n + 8) * (K + 1) + 1 ≤ K' := by
    have a1 : (2 * lg W.n + 8) * (K + 1) ≤ (10 * bits W.n) * (K + 1) := Nat.mul_le_mul_right _ (by omega)
    have a2 : (10 * bits W.n) * (K + 1) ≤ (10 * bits W.n) * (K + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
    have a3 : 1 ≤ bits W.n * (K + 1) ^ 2 := Nat.mul_pos b1 (Nat.pow_pos (by omega))
    have a4 : 20 * (K + 1) ^ 2 * bits W.n = 10 * bits W.n * (K + 1) ^ 2 + 10 * (bits W.n * (K + 1) ^ 2) := by ring
    omega
  have ky : K * (K + 1) = K * K + K := by ring
  have kk : K ≤ K * K := Nat.le_mul_of_pos_left _ hK
  rw [E.door]
  refine ⟨fun x j hx hxj hj => ?_⟩
  have hx' : r.I.d ≤ x := ends.1 ▸ hx
  have hj' : j ≤ r.I.e := ends.2 ▸ hj
  -- the term
  obtain ⟨n1, n2⟩ := hL.near t j h1 h2 (hx'.trans hxj) hj'
  have few : ((Φ.log (r.play W.seed k)).near t j).val.length ≤ K * (K + 1) := by
    have a : ((Φ.log (r.play W.seed k)).near t j).val.length = ((M.G.V (r.I.loc W t)).map fun g => g.terms.countP fun C => decide (C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂)).sum := by
      rw [n1, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun g _ => ?_
      rw [List.length_map, ← List.countP_eq_length_filter]; rfl
    rw [a]
    exact (ends_few hG _ j).trans (Nat.mul_le_mul_right _ F.levels)
  have mem : ∀ c, c ∈ ((Φ.log (r.play W.seed k)).near t j).val ↔ c.1 ∈ M.G.V (r.I.loc W t) ∧ c.2 ∈ c.1.terms ∧ One.exit j c.2.dom = true := fun c => by
    rw [n1, List.mem_flatMap]
    constructor
    · rintro ⟨g, hg, hc⟩
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hc
      exact ⟨hg, (List.mem_filter.1 hC).1, (List.mem_filter.1 hC).2⟩
    · rintro ⟨a, b, c'⟩
      exact ⟨c.1, a, List.mem_map.2 ⟨c.2, List.mem_filter.2 ⟨b, c'⟩, rfl⟩⟩
  obtain ⟨g₀, hg₀, own₀⟩ := hG.owner (r.I.loc W t) hx hxj hj
  obtain ⟨C₀, hC₀, ownC⟩ := exists_of_countP_one ((hG.cut _ g₀ hg₀).one x j own₀)
  obtain ⟨⟨⟨g, C⟩, o1, o2, o3⟩, o4⟩ := owner_spec (x := x) (j := j) ((Φ.log (r.play W.seed k)).near t j).val ⟨(g₀, C₀), (mem _).2 ⟨hg₀, hC₀, decide_eq_true (of_decide_eq_true ownC).1.2⟩, of_decide_eq_true ownC⟩
  obtain ⟨hg, hC, -⟩ := (mem _).1 o1
  dsimp only at hg hC o3
  have ev : (findT (Φ.log (r.play W.seed k)) (Φ.terms (r.play W.seed k)) t x j).val = (C, kindOf (Φ.terms (r.play W.seed k)) (g, C)) := by
    simp only [findT, val_bind, o2]; rfl
  have ec : (findT (Φ.log (r.play W.seed k)) (Φ.terms (r.play W.seed k)) t x j).cost = ((Φ.log (r.play W.seed k)).near t j).cost + ((ownerT x j ((Φ.log (r.play W.seed k)).near t j).val).cost + 0) := by
    simp only [findT, cost_bind, val_bind, o2]; rfl
  have sc : M.G.T (r.I.loc W t) x j = r.I.score W t x j := sh.score t h1 now x j hx' hxj hj'
  have ser : r.I.Serving W M.G g D t := serving hG h1 h2 hg
  have inside : ∀ x j, C.dom.Owns x j → M.G.T (r.I.loc W t) x j = r.I.score W t x j := fun x j ho => by
    have := hG.range hg ((hG.cut _ g hg).sub C hC x j ho).1
    exact sh.score t h1 now x j (ends.1 ▸ this.1) ho.2 (ends.2 ▸ this.2)
  show (findT _ _ t x j).cost ≤ K' ∧ ∃ g ∈ M.G.V (r.I.loc W t), (findT _ _ t x j).val.1 ∈ g.terms ∧ (findT _ _ t x j).val.1.dom.Owns x j ∧ _
  rw [ec]
  refine ⟨by omega, g, hg, by rw [ev]; exact hC, by rw [ev]; exact o3, ?_⟩
  simp only [doorT, ev]
  -- the four kinds
  have hs := (h.small.1.1 k D hk) _ lt g hg C hC
  have hh := (h.high.1.1 k D hk) _ lt g hg C hC
  have hl := (h.low.1.1 k D hk) _ lt g hg C hC
  unfold kindOf
  by_cases hi : (Φ.terms (r.play W.seed k)).high C = true
  · by_cases sm : g.dom.Small
    · simp only [hi, sm, if_true]
      obtain ⟨ps, A₁, B₁, l1, l2⟩ := hn k D hk t h1 h2 g hg sm C hC hi x j o3
      have H := hs sm; rw [if_pos hi] at H
      have len : ((Φ.terms (r.play W.seed k)).stand C).length ≤ K := H.few.1.1 ▸ H.few.1.2
      rw [(seats_spec _ 0).2, seats_zero, List.length_range, sc]
      exact ⟨by omega, by omega, ps, A₁, B₁, l1, l2⟩
    · simp only [hi, sm, if_true, if_false]
      have H := hh ⟨sm, hi⟩; rw [if_pos hi] at H
      have len : ((Φ.terms (r.play W.seed k)).stand C).length ≤ K := H.few.1.1 ▸ H.few.1.2
      rw [(seats_spec _ 0).2, seats_zero, List.length_range, sc]
      refine ⟨not_false, by omega, by omega, _, _, _, layered H ser o3.1, fun γ hγ => ?_⟩
      obtain ⟨l, hl⟩ := layer_of hγ
      obtain ⟨-, m2, m3, m4⟩ := marks_spec H hl x j
      have k3 : 3 * (K + 1) ≤ K' := by omega
      have p1 := first_points H hl ser (ok := fun x' p => x' = x ∧ p ∈ (marksT (Φ.terms (r.play W.seed k)) C γ x j).val) fun x' p hp => ⟨hp.1 ▸ o3.1.1, ((m2 p).1 hp.2).1⟩
      have p2 := second_points H hl ser (ok := fun p j' => j' = j ∧ p ∈ (marksT (Φ.terms (r.play W.seed k)) C γ x j).val) fun p j' hp => ⟨((m2 p).1 hp.2).1, hp.1 ▸ o3.1.2⟩
      have eA : legA (Ψ.depth N Z Z' W r k) (Φ.terms (r.play W.seed k)) C t γ = (Ψ.depth N Z Z' W r k).A C l t := by simp only [legA, hl, Option.map_some, Option.getD_some]
      have eC : legC (Ψ.depth N Z Z' W r k) (Φ.terms (r.play W.seed k)) C t γ = (Ψ.depth N Z Z' W r k).C C l t := by simp only [legC, hl, Option.map_some, Option.getD_some]
      have price : K * M.PC C ≤ K' * M.PC C := Nat.mul_le_mul_right _ (by omega)
      have up : ∀ {f : List (ℤ × ℤ) → Steps (List ℤ)} {X : BelowHalf.Meet.Mat} {ok : ℤ → ℤ → Prop}, Rates.Points f X ok (3 * (K + 1)) (K * M.PC C) → ∀ {P : ℕ}, K' * M.PC C ≤ P → Rates.Points f X ok K' P := fun h _ hP L a b =>
        ⟨(h L a b).1, (h L a b).2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ k3) (price.trans hP))⟩
      rw [eA, eC]
      refine ⟨⟨rfl, m4.trans ?_, ?_⟩, up p1 (by first | exact le_rfl | exact Nat.le_mul_of_pos_left _ (by omega)), up p2 (by first | exact le_rfl | exact Nat.le_mul_of_pos_left _ (by omega))⟩
      · generalize (marksT (Φ.terms (r.play W.seed k)) C γ x j).val.length = u at *
        have a1 : K' * (1 + u) = K' + K' * u := by ring
        have a2 : u ≤ K' * u := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have a1 := (H.thin l (List.mem_of_getElem? hl)).1 sm
        exact (Nat.mul_le_mul_right _ m3).trans (a1.trans (Nat.mul_le_mul_right _ (by omega)))
  · by_cases sm : g.dom.Small
    · simp only [hi, sm, if_true]
      have H := hs sm; rw [if_neg hi] at H
      obtain ⟨v1, v2⟩ := H.values t ser [(x, j)] (List.pairwise_singleton _ _) fun y hy => by rw [List.mem_singleton.1 hy]; exact o3
      have z := (hKd.small _ g hg C hC sm).1
      have z' : K * M.PC C = 0 := by rw [show M.PC C = 0 from z, Nat.mul_zero]
      simp only [valueT, val_bind, val_pure, cost_bind, cost_pure, v1]
      refine ⟨sc.symm, ?_⟩
      refine Nat.le_trans v2 ?_
      change K * (1 + 1) + K * M.PC C ≤ K'
      omega
    · simp only [hi, sm, if_false]
      have H := hl ⟨sm, by simpa using hi⟩; rw [if_neg hi] at H
      refine ⟨not_false, fun L a b => ?_⟩
      obtain ⟨v1, v2⟩ := H.values t ser L a b
      refine ⟨v1.trans (List.map_congr_left fun y hy => (inside _ _ (b y hy)).symm), v2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) ?_)⟩
      have price : K * M.PC C ≤ K' * M.PC C := Nat.mul_le_mul_right _ (by omega)
      exact price.trans (by first | exact le_rfl | exact Nat.le_mul_of_pos_left _ (by omega))

end RangeLIS.Curve.Ind
