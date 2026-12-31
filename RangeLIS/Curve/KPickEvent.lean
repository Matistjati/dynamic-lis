import RangeLIS.Curve.KPickEventLayer
import RangeLIS.Curve.KPickEventShelf
import RangeLIS.Curve.KBillOk

/-!
# D4, one event of a high cell

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| "update physical children before their parent", then the points and the clock, then a due adoption | `event_hit`, `event_adopt`: value and price of `eventT` |
| "every event since the last adoption has put `K' S` aside, and the next adoption takes it" | **`eventOk : HitOk B → AdoptOk B → EventOk B`** |

An adoption costs `K₂ S H` for one layer.  There are `Q ≲ 1` layers, so `AdoptOk` is used with a smaller exponent `b₀` of the slack: `Q K₂ ≤ K'` (`env_less`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.PaperText.Below (bits Ev)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Sample (bins)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {c : Cell A} {D : ℕ} {e : Ev} {s : Shelf}

/-! ### The program -/

/-- The cell with the new layers and points. -/
def Cell.hit (c : Cell A) (D : ℕ) (e : Ev) (s : Shelf) : Cell A :=
  { c with lays := c.lays.map fun l => (l.hitT c.fx D e).val, pts := (c.pts.push D (s.put e.c e.ins).val).val, age := c.age + 1, turned := none }

theorem event_hit (hs : c.pts.top.val = some s) (h : c.age + 1 < c.H) : (eventT D e c).val = c.hit D e s ∧
    (eventT D e c).cost = (c.lays.map fun l => (l.hitT c.fx D e).cost).sum + c.lays.length + 1 + (c.pts.top.cost + ((s.put e.c e.ins).cost + (c.pts.push D (s.put e.c e.ins).val).cost)) := by
  constructor
  · simp only [eventT, val_bind, hs, val_traverseL, if_pos h, val_pure]; rfl
  · simp only [eventT, cost_bind, val_bind, hs, cost_traverseL, if_pos h, cost_pure]; omega

theorem event_adopt (hs : c.pts.top.val = some s) (h : ¬ c.age + 1 < c.H) :
    let f := fun l : Layer A => (l.hitT c.fx D e).val; let g := fun l : Layer A => ((f l).adoptT c.fx c.dom D).val
    (eventT D e c).val = { c.hit D e s with lays := c.lays.map g, age := 0, turned := some ((c.lays.map g).map fun L => L.turnedT.val) } ∧
    (eventT D e c).cost = (c.lays.map fun l => (l.hitT c.fx D e).cost + ((f l).adoptT c.fx c.dom D).cost).sum + ((c.lays.map g).map fun L => L.turnedT.cost).sum + 3 * (c.lays.length + 1) +
      (c.pts.top.cost + ((s.put e.c e.ins).cost + (c.pts.push D (s.put e.c e.ins).val).cost)) := by
  intro f g
  constructor
  · simp only [eventT, val_bind, hs, val_traverseL, if_neg h, val_pure, List.map_map]; rfl
  · simp only [eventT, cost_bind, val_bind, hs, val_traverseL, cost_traverseL, if_neg h, cost_pure, List.map_map, List.length_map, List.sum_map_add]
    simp only [f, g, Function.comp_def]; omega

/-! ### The constants -/

/-- What is not paid by the bills of the groups or by an adoption. -/
def extra (B n κ : ℕ) : ℕ := (κ + 3 + 2 * Log.price₂.1.unit n 0) * Sample.draws B n + (Log.price₂.1.unit n 0 + Log.price.1.unit n 0 + lg (12 * n) + 5)

theorem lg_twelve : Mild fun n _ => lg (12 * n) := (Mild.lg_prod (Mild.lg_of_mild (Mild.const 12)) (Mild.lg_npow 1)).mono fun n K _ => by rw [pow_one]

theorem draws_mild (B : ℕ) : Mild fun n _ => Sample.draws B n := by
  unfold Sample.draws
  exact (Mild.const _).mul (Mild.pow ⟨1, fun n K hK => by rw [pow_one, pow_one]; nlinarith [Nat.zero_le (bits n), Nat.mul_le_mul_left (bits n) hK]⟩ 5)

theorem extra_mild (B e : ℕ) : Mild fun n _ => extra B n ((2 * bits n) ^ e) := by
  have mB : Mild fun n _ => (2 * bits n) ^ e := ⟨e, fun n K hK => Nat.le_mul_of_pos_right _ (Nat.pow_pos hK)⟩
  have u : ∀ P : Price, Mild fun n _ => P.unit n 0 := fun P => Mild.unit P (Mild.const 0)
  unfold extra
  exact (((mB.add (Mild.const 3)).add ((Mild.const 2).mul (u _))).mul (draws_mild B)).add ((((u _).add (u _)).add lg_twelve).add (Mild.const 5))

theorem list_mild : Mild fun n _ => Log.price₂.1.unit n 0 + 3 * (2 * lg (12 * n) + 2) + 1 :=
  ((Mild.unit _ (Mild.const 0)).add ((Mild.const 3).mul (((Mild.const 2).mul lg_twelve).add (Mild.const 2)))).add (Mild.const 1)

theorem per_large {W : Truth} {I : Place} {N : Num} {q : Plot} {v : ℕ} (hs : Site W I N q v) (hS : 1 ≤ N.S) : q.p ≤ N.S ^ 2 * q.per ∧ 1 ≤ q.per := by
  have e : q.per = (q.p + N.S ^ 2 - 1) / N.S ^ 2 := by unfold Plot.per period; rw [hs.fix]
  have S2 : 0 < N.S ^ 2 := Nat.pow_pos hS
  have l := hs.large.1
  rw [e]
  constructor
  · have := Nat.lt_mul_div_succ (q.p + N.S ^ 2 - 1) S2
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  · exact (Nat.one_le_div_iff S2).2 (by omega)

/-- The sum of prices that are all at most `C`. -/
theorem sum_most {α : Type} (f : α → ℕ) {C : ℕ} (L : List α) (h : ∀ a ∈ L, f a ≤ C) : (L.map f).sum ≤ C * L.length := by
  have := List.sum_le_card_nsmul (L.map f) C fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha
  rwa [List.length_map, smul_eq_mul, Nat.mul_comm] at this

/-! ### The event -/

/-- **`EventOk`.** -/
theorem eventOk (B : ℕ) (hH : HitOk B) (hA : AdoptOk B) : EventOk B := by
  obtain ⟨e₁, f₁⟩ := hH
  obtain ⟨e₂, f₂⟩ := hA
  obtain ⟨e₃, f₃⟩ := list_mild
  obtain ⟨bQ, hQ⟩ := draws_mild B
  refine ⟨max e₁ (max e₂ e₃), fun x hx => ?_⟩
  obtain ⟨b₁, g₁⟩ := f₁ x (by omega)
  obtain ⟨b₂, g₂⟩ := f₂ x (by omega)
  obtain ⟨b₃, g₃⟩ := extra_mild B x
  refine ⟨max 7 (max b₁ (max b₃ (b₂ + bQ))), fun p st k κ₀ K K₁ K' A Z W I q now E c D e hD hv he G => ?_⟩
  have hit : Hits (A := A) Z W p k κ₀ B (small W x) I q now := g₁ p st k κ₀ K K₁ K' A Z W I q now (E.less (by omega))
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = (2 * bits p.n) ^ b₂ * K₁ ^ b₂ := ⟨_, rfl⟩
  have E₂ := env_less E (show b₂ ≤ max 7 (max b₁ (max b₃ (b₂ + bQ))) by omega)
  rw [← hK₂] at E₂
  have adopt : Adopts (A := A) Z W p k κ₀ B (small W x) st.N.S K₂ I q now := g₂ p st k κ₀ K K₁ K₂ A Z W I q now E₂
  have hW := E.truth.1
  have hs := E.site
  have hn := hs.dates.2.2
  have hV := env_bins E (Nat.le_max_left 7 _)
  have hS : 1 ≤ st.N.S := by rw [E.big.place.num.same.1]; exact E.big.par.one.1
  obtain ⟨hp, hH⟩ := per_large hs hS
  have L1 : 1 ≤ 2 * bits W.n := by have := Logs.seven_le_bits W.n; omega
  -- the constants
  have more : extra B W.n (small W x) ≤ K' := (E.less (show b₃ ≤ _ by omega)).pays (f := fun n => extra B n ((2 * bits n) ^ x)) (by rw [Nat.mul_one]; exact g₃ W.n 1 le_rfl)
  have sumK : Sample.draws B W.n * K₂ ≤ K' := by
    have k1 : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by rw [← E.truth.2]; exact L1)).trans (E.big.read.1.trans E.big.read.2)
    refine le_trans ?_ E.big.up
    have q1 := hQ W.n 1 le_rfl
    rw [Nat.one_pow, Nat.mul_one, E.truth.2] at q1
    rw [E.truth.2, hK₂]
    calc _ ≤ (2 * bits p.n) ^ bQ * ((2 * bits p.n) ^ b₂ * K₁ ^ b₂) := Nat.mul_le_mul_right _ q1
      _ = (2 * bits p.n) ^ (b₂ + bQ) * K₁ ^ b₂ := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by rw [← E.truth.2]; exact L1) (by omega)) (Nat.pow_le_pow_right k1 (by omega))
  have pts : Log.price₂.1.unit W.n 0 + 3 * (2 * lg (12 * W.n) + 2) + 1 ≤ small W x := by
    have := f₃ W.n 1 le_rfl
    rw [Nat.one_pow, Nat.mul_one] at this
    exact this.trans (Nat.pow_le_pow_right L1 (by omega))
  -- the cell
  obtain ⟨s1, s2, s3⟩ := G.same
  have len : c.lays.length = Sample.draws B W.n := by rw [← hW.layers, ← (picks_spec hW hs hV).1, ← G.lays, List.length_map]
  obtain ⟨u, rfl⟩ : ∃ u, D = u + 1 := ⟨D - 1, by omega⟩
  rw [Nat.add_sub_cancel] at he G
  have hu : q.D ≤ u := by omega
  have loc : (home I q).loc W (u + 1) = (home I q).loc W u + 1 := by rw [Place.loc_add (I := home I q) hu (Nat.le_add_right u 1), he]; rfl
  have small_ := (half_row hW hs hV hD.le hv).1
  obtain ⟨s, t1, t2, t3, t4, t5⟩ := Shelved.push hW hs hV hu hv he G.shelf
  have points : ∀ t, q.D ≤ t → t ≤ u + 1 → ∀ c' : Cell A, c'.pts = (c.pts.push (u + 1) (s.put e.c e.ins).val).val → (ptsT c' t).val = row W I q t ∧ (ptsT c' t).cost ≤ small W x * ((row W I q t).length + 1) := fun t h1 h2 c' hc => by
    obtain ⟨a, b⟩ := Shelved.points hW hs hV hv t4 h1 h2
    rw [← hc] at a b
    exact ⟨a, b.trans (Nat.mul_le_mul_right _ pts)⟩
  have he' : (home I q).own W (u + 1 - 1) (u + 1) = [e] := he
  have hK : K' ≤ K' * st.N.S := Nat.le_mul_of_pos_right _ hS
  unfold extra at more
  rw [← len] at more sumK
  intro r
  by_cases h : c.age + 1 < c.H
  · obtain ⟨v1, v2⟩ := event_hit (D := u + 1) (e := e) t1 h
    have step := fun L hL => layer_hit hD hv hn he' (G.each L hL) hit (by rw [loc, (G.clock L hL).1, Nat.add_mul, Nat.one_mul, ← s3]; omega)
    simp only [r, v1, v2]
    refine ⟨⟨G.same, fun L hL => ?_, ?_, fun L hL => ?_, fun t h1 h2 => points t h1 h2 _ rfl, t4, ?_⟩, fun X hX => ?_⟩
    · obtain ⟨L₀, l, rfl⟩ := List.mem_map.1 hL
      rw [s1]
      obtain ⟨-, ⟨-, z⟩, -⟩ := step L₀ l
      rw [z, loc, (G.clock L₀ l).1]
      exact ⟨by simp only [Cell.hit]; omega, by rw [← s3]; exact h⟩
    · rw [← G.lays, Cell.hit, List.map_map]
      exact List.map_congr_left fun L hL => by simp only [Function.comp, s1, (step L hL).2.1.1]
    · obtain ⟨L₀, l, rfl⟩ := List.mem_map.1 hL
      rw [s1]; exact (step L₀ l).1
    · exact (if_neg fun z => Nat.succ_ne_zero _ z.1).symm
    · obtain ⟨y, y1, rfl⟩ := hX
      obtain ⟨y', z1, z2⟩ := sum_step (fun L hL => (step L hL).2.2) y1
      refine ⟨_, ⟨y', by simp only [Cell.hit, s1]; exact z1, rfl⟩, ?_⟩
      simp only [Cell.hit, s1]
      have a1 : K' * st.N.S * (c.age + 2) = K' * st.N.S * (c.age + 1) + K' * st.N.S := by ring
      rw [a1]
      simp only [Nat.add_mul] at more
      omega
  · obtain ⟨v1, v2⟩ := event_adopt (D := u + 1) (e := e) t1 h
    have full : ∀ L ∈ c.lays, c.age + 1 = q.per := fun L hL => by have := (G.clock L hL).2; omega
    have when : ∀ L ∈ c.lays, (home I q).loc W (u + 1) = (L.two.log.size + 1) * q.per := fun L hL => by
      rw [loc, (G.clock L hL).1, Nat.add_mul, Nat.one_mul, ← full L hL]; omega
    have step := fun L hL => layer_adopt hD hv hn he' (G.each L hL) hit adopt hS hp (by have := when L hL; have := Nat.le_mul_of_pos_right (L.two.log.size + 1) hH; omega) (when L hL)
    dsimp only at v1 v2
    simp only [r, v1, v2]
    refine ⟨⟨G.same, fun L hL => ?_, ?_, fun L hL => ?_, fun t h1 h2 => points t h1 h2 _ rfl, t4, ?_⟩, fun X hX => ?_⟩
    · obtain ⟨L₀, l, rfl⟩ := List.mem_map.1 hL
      rw [s1, s2]
      obtain ⟨-, ⟨-, z⟩, -⟩ := step L₀ l
      rw [z, when L₀ l]
      exact ⟨rfl, hH⟩
    · rw [← G.lays, List.map_map]
      exact List.map_congr_left fun L hL => by simp only [Function.comp, s1, s2, (step L hL).2.1.1]
    · obtain ⟨L₀, l, rfl⟩ := List.mem_map.1 hL
      rw [s1, s2]; exact (step L₀ l).1
    · exact (if_pos ⟨rfl, by omega⟩).symm
    · obtain ⟨y, y1, rfl⟩ := hX
      obtain ⟨y', z1, z2⟩ := sum_step (fun L hL => (step L hL).2.2) y1
      refine ⟨_, ⟨y', by simp only [s1, s2]; exact z1, rfl⟩, ?_⟩
      have tc := sum_most (fun L : Layer A => L.turnedT.cost) (C := 2 * Log.price₂.1.unit W.n 0) (c.lays.map fun l => (((l.hitT c.fx (u + 1) e).val).adoptT c.fx c.dom (u + 1)).val) fun L hL => by
        obtain ⟨L₀, l, rfl⟩ := List.mem_map.1 hL
        rw [s1, s2]; exact turned_cost (step L₀ l).1
      rw [List.length_map] at tc
      simp only [s1, s2] at tc ⊢
      -- the adoptions take what is put aside
      have per : q.per ≤ c.age + 1 := by omega
      have take : K₂ * st.N.S * q.per * c.lays.length ≤ K' * st.N.S * (c.age + 1) := by
        calc _ = c.lays.length * K₂ * st.N.S * q.per := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ sumK) per
      have a1 : K' * st.N.S * (c.age + 2) = K' * st.N.S * (c.age + 1) + K' * st.N.S := by ring
      rw [a1, Nat.mul_zero]
      simp only [Nat.add_mul] at more z2
      omega

end RangeLIS.Curve.Ind.Tall
