import RangeLIS.Curve.BEnd

/-!
# B4 "Immediate small triangles": all contracts

**Paper:** `lem:small`, `lem:small-lists`.  `little` belongs to `lem:small`.

**`little`**: `Little K P k` for one price, from the programs of paper 2 (`Quick`) only: R1, T1, T2, T3 are proved in their own files.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band findS_spec)
open RangeLIS.BelowHalf.Piece (Turns Keep)
open RangeLIS.BelowHalf.Meet (Mat)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Parts} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

/-! ### Larger prices -/

theorem Standing.mono' {z : Box} {E : List StandLayer} {T : ℕ → Mat} {A C : StandLayer → ℕ → Mat} {ht : StandLayer → ℤ → ℤ} {ev : ℕ → ℕ} {at_ : StandLayer → ℕ → ℕ} {birth n₁ n κ κ' φ Pa H η : ℕ} {Λ : ℤ}
    (h : Standing z E T A C ht ev at_ birth n₁ n κ φ Pa H η Λ) (hκ : κ ≤ κ') : Standing z E T A C ht ev at_ birth n₁ n κ' φ Pa H η Λ :=
  { h with
    legs := fun l hl => let ⟨a, b, c⟩ := h.legs l hl; ⟨a, Adopted.Good.mono' b hκ, Adopted.Good.mono' c hκ⟩
    reads := fun l hl i hi => let ⟨a, b⟩ := h.reads l hl i hi; ⟨fun x p f => ⟨(a x p f).1, (a x p f).2.trans hκ⟩, fun x p f => ⟨(b x p f).1, (b x p f).2.trans hκ⟩⟩
    trees := fun l hl s i hi e he => let ⟨a, b⟩ := h.trees l hl s i hi e he; ⟨a, b.trans hκ⟩ }

theorem High.Good.mono {c : High σl} {u u' : ℕ} (h : c.Good K q Z act s₀ now u) (hu : u ≤ u') : c.Good K q Z act s₀ now u' := by
  obtain ⟨A, C, ht, at_, a, b⟩ := h.stand
  exact ⟨⟨A, C, ht, at_, fun Λ hΛ => Standing.mono' (a Λ hΛ) hu, b⟩, h.pivots, h.few, fun l hl => (h.thin l hl).trans (Nat.mul_le_mul_right _ hu), fun l hl => ⟨(h.fix l hl).1, (h.fix l hl).2.1, Fixed.Good.mono' (h.fix l hl).2.2 hu⟩⟩

/-! ### "The number of terms and the total pivot occurrences" -/

/-- The price of (24) on a triangle. -/
def Site.mass (q : Site) : ℕ := (1 + q.ws.length) * q.fan * (1 + 8 * q.M)

theorem Slight.mass : Slight Site.mass := (((Slight.const 1).add .draws).mul .fan).mul ((Slight.const 1).add ((Slight.const 8).mul .bins))

theorem lay_mass {c : High σl} {Z₀ : List Point} {k κ : ℕ} (hq : q.Good) (hl : ∀ l ∈ c.lays, LayIs q c.t Z₀ k l κ) : (c.lays.map fun l => 1 + l.ps.size).sum * q.S ≤ c.lays.length * (q.S + 8 * q.M * (band Z₀ c.t.l c.t.w).length) := by
  have M1 := hq.bins.1
  rw [← List.sum_map_mul_right]
  refine (List.sum_le_card_nsmul _ (q.S + 8 * q.M * (band Z₀ c.t.l c.t.w).length) fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])
  obtain ⟨l, h, rfl⟩ := List.mem_map.1 hx
  have w := (hl l h).wide
  have a : l.ps.size * q.S ≤ 8 * q.M * (band Z₀ c.t.l c.t.w).length := by
    calc l.ps.size * q.S ≤ (l.ps.size + 1) * (1 + 2 ^ k) * q.S := Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity)))
      _ ≤ _ := w
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul]; omega

theorem tri_weight (hP : P.Good K V) (hG : Given q Z act s₀ now) {i : ℕ} (hi : s₀ + i ≤ now) : (triAt K q s₀ (Z s₀) act i).weight * q.S ≤ q.mass * (q.S + (Z s₀).length) := by
  have tf := tree_facts hG
  have hq := hG.site
  have h := tri_state hP hG i hi
  unfold Tri.weight
  rw [h.part, ← List.sum_map_mul_right]
  have one : ∀ e ∈ (partOf q (Z s₀)).entries, (((triAt K q s₀ (Z s₀) act i).cell e).map Cell.weight).getD 1 * q.S ≤ (1 + q.ws.length) * q.S + q.ws.length * (8 * q.M) * (band (Z s₀) e.term.l e.term.w).length := fun e he => by
    obtain ⟨x, x1, x2⟩ := h.cell tf he
    rw [x1, Option.map_some, Option.getD_some]
    cases x with
    | ord o => change 1 * q.S ≤ _; exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    | high c =>
      obtain ⟨-, b, k, date, ver, H⟩ := x2
      have := lay_mass hq H.lays
      rw [b, H.count] at this
      change (1 + (c.lays.map fun l => 1 + l.ps.size).sum) * q.S ≤ _
      calc _ = q.S + (c.lays.map fun l => 1 + l.ps.size).sum * q.S := by ring
        _ ≤ q.S + q.ws.length * (q.S + 8 * q.M * (band (Z s₀) e.term.l e.term.w).length) := Nat.add_le_add_left this _
        _ = _ := by ring
  calc _ ≤ ((partOf q (Z s₀)).entries.map fun e => (1 + q.ws.length) * q.S + q.ws.length * (8 * q.M) * (band (Z s₀) e.term.l e.term.w).length).sum := List.sum_le_sum one
    _ = (1 + q.ws.length) * (q.S * (partOf q (Z s₀)).entries.length) + q.ws.length * (8 * q.M) * ((partOf q (Z s₀)).entries.map fun e => (band (Z s₀) e.term.l e.term.w).length).sum := by
      rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, List.sum_map_mul_left]; ring
    _ ≤ (1 + q.ws.length) * (q.fan * (q.S + (Z s₀).length)) + (1 + q.ws.length) * (8 * q.M) * (q.fan * (q.S + (Z s₀).length)) := by
      refine Nat.add_le_add (Nat.mul_le_mul_left _ tf.count) (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) ((tf.mass (Z s₀)).trans (Nat.mul_le_mul_left _ (by omega))))
    _ = _ := by unfold Site.mass; ring

/-! ### All together -/

/-- The price of B4. -/
def Parts.all (P : Parts) (q : Site) : ℕ :=
  P.birth triangleGood.1 q + P.step q + q.mass + (2 * q.fan + 3) + (ordPrice₂ P.PS P.PM).1.unit q.n 0 + q.unit (standPrice P.PL P.hi).1 1 + (P.shut triangleGood.1 changeGood.1 q + changeGood.1.unit q.n 0 + P.PF.unit q.n 0)

theorem Parts.all_slight (P : Parts) : Slight P.all :=
  (((((((P.birth_slight _).add P.step_slight).add .mass).add (((Slight.const 2).mul .fan).add (.const 3))).add (.price _)).add (.unit _ 1)).add (((P.shut_slight _ _).add (.price _)).add (.price _)))

/-- **B4** for the price `Parts.all`. -/
theorem little_of (hP : P.Good K V) {R : Price} {k : ℕ} (hR : ∀ q : Site, q.Good → P.all q ≤ q.unit R k) : Little K R k := by
  have big : ∀ q : Site, q.Good → P.birth triangleGood.1 q + P.step q + q.mass + (2 * q.fan + 3) + (ordPrice₂ P.PS P.PM).1.unit q.n 0 + q.unit (standPrice P.PL P.hi).1 1 +
      (P.shut triangleGood.1 changeGood.1 q + changeGood.1.unit q.n 0 + P.PF.unit q.n 0) ≤ q.unit R k := hR
  refine ⟨fun q Z act s₀ now hG => ?_, fun q Z act s₀ now hG i a hi ha => ?_, fun q Z act s₀ now hG i hi => ?_, fun q Z act s₀ now hG i hi => ?_, fun q Z act s₀ now hG i hi e he o ho => ?_, fun q Z act s₀ now hG i hi e he c hc => ?_,
    fun q Z act s₀ now hG i hi => ?_⟩ <;> have B := big q hG.site
  · exact (tri_build hP triangleGood.2 hG).2.trans (Nat.mul_le_mul_right _ (by omega))
  · exact (tri_event hP hG (by omega) hi ha (tri_state hP hG i hi.le)).2.2.trans (Nat.mul_le_mul_right _ (by omega))
  · exact (tri_weight hP hG hi).trans (Nat.mul_le_mul_right _ (by omega))
  · have h := tri_state hP hG i hi
    have tf := tree_facts hG
    refine ⟨⟨h.start, h.part⟩, fun e he => ?_, fun x j h1 h2 h3 => ?_⟩
    · rw [h.part] at he
      obtain ⟨x, x1, x2⟩ := h.cell tf he
      cases x with
      | ord o => exact ⟨fun c => absurd c x2.1, fun _ => ⟨o, x1, x2.2.1⟩⟩
      | high c => exact ⟨fun _ => ⟨c, x1, x2.2.1⟩, fun c => absurd x2.1 c⟩
    · rw [h.part]
      obtain ⟨e, e1, e2, e3, e4⟩ := findS_spec (partOf_spec hG) h1 h2 h3 tf.deep
      obtain ⟨e', -, l⟩ := (partOf_spec hG).locate x j h1 h2 h3
      have uq : ∀ y ∈ (partOf q (Z s₀)).entries, y.term.Has x j → y = e' := fun y hy hh => by
        have : y ∈ (partOf q (Z s₀)).entries.filter fun e => decide (e.term.Has x j) := List.mem_filter.2 ⟨hy, decide_eq_true hh⟩
        rw [l] at this; exact List.mem_singleton.1 this
      refine ⟨e, e1, e2, fun y hy hh => (uq y hy hh).trans (uq e e1 e2).symm, e3, e4.trans ?_⟩
      have : (q.many + 1) * lg q.n ≤ q.fan := by unfold Site.fan; nlinarith
      have e : 2 * (q.many + 1) * lg q.n = 2 * ((q.many + 1) * lg q.n) := by ring
      omega
  · have h := tri_state hP hG i hi
    rw [h.part] at he
    obtain ⟨x, x1, x2⟩ := h.cell (tree_facts hG) he
    rw [ho, Option.some_inj] at x1; subst x1
    obtain ⟨-, b, date, ver, H⟩ := x2
    exact ord_good hP.quick hG hi H (by omega)
  · have h := tri_state hP hG i hi
    rw [h.part] at he
    obtain ⟨x, x1, x2⟩ := h.cell (tree_facts hG) he
    rw [hc, Option.some_inj] at x1; subst x1
    obtain ⟨a, b, k', date, ver, H⟩ := x2
    exact (high_good hP.quick hG he a b H hi).mono (by omega)
  · have h := tri_state hP hG i hi
    obtain ⟨-, a, b, c⟩ := tri_end hP triangleGood.2 changeGood.2 hG (by omega) hi h
    refine ⟨fun B' hB => ⟨(a B' hB).1, (a B' hB).2.trans (by omega)⟩, fun e he c' hc => ?_, c.trans (Nat.mul_le_mul_right _ (by omega))⟩
    rw [h.part] at he
    obtain ⟨F, f1, f2⟩ := b e he c' hc
    exact ⟨F, f1, f2.imp fun l f hf => ⟨hf.1, hf.2.1, Fixed.Good.mono' hf.2.2 (by omega)⟩⟩

/-- The parts that are proved in other files. -/
def parts (PL PS : Price) : Parts := ⟨PL, PS, BelowHalf.Store.maskGood.1, edgeTreeGood.1, fixedGood.1, rectGood.1⟩

theorem parts_good {PL PS : Price} (hK : Quick K V PL PS) : (parts PL PS).Good K V := ⟨hK, BelowHalf.Store.maskGood.2, edgeTreeGood.2, fixedGood.2, rectGood.2⟩

/-- **B4**, from the programs of paper 2. -/
theorem little {PL PS : Price} (hK : Quick K V PL PS) : ∃ (P : Price) (k : ℕ), Little K P k :=
  let ⟨R, k, h⟩ := (parts PL PS).all_slight
  ⟨R, k, little_of (parts_good hK) h⟩

end RangeLIS.Curve.Little
