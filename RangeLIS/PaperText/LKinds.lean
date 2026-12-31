import RangeLIS.PaperText.LFinal
import RangeLIS.PaperText.FWholeEpoch

/-!
# The paragraphs *Epoch*, *Events* and *Queries* of a section of an earlier version of the text for the whole program, each kind of outer term with its own bound

**`epoch_paragraphs_all`**: for any leaves and any small piece with their contracts; `epoch_paragraphs_text`: for the program of the text.  New against `epoch_paragraphs` (`FWholeEpoch.lean`): "Then a leaf takes `Õ(S)` time, **a high rectangle `Õ(R³)`**, and a low one `Õ(RG) = Õ(S)`".
-/

namespace RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Steps
open RangeLIS.BelowHalf.Piece (PieceOps)
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf.Scale (side)

variable {ι γ τ ν : Type} {a c : ℕ}

/-- The kinds of the outer terms stay visible in the invariants, and a query of a high rectangle has its own bound. -/
structure Kinds (P : Parts a c) : Prop where
  leaf : ∀ {C s t en x φ}, P.leafInv C s t en x φ → en.term.kind = .leaf
  low : ∀ {C s t en x φ}, P.lowInv C s t en x φ → en.term.kind = .low
  ask : ∀ {C s t en x φ}, P.highInv C s t en x φ → ∀ {i j}, en.term.Has i j → (P.high.ask C.env x i j).cost ≤ unit P.K P.e C.n * side C.n ^ 3

/-- The kind of a term does not change, so it can be put into the invariant. -/
theorem kind_good {T : TermOps} {Inv : Ctx a c → ℕ → ℕ → Entry → T.State → ℕ → Prop} {k : Kind} {K e : ℕ} (h : TermGood T Inv k K e) : TermGood T (fun C s t en x φ => Inv C s t en x φ ∧ en.term.kind = k) k K e where
  build C s en h1 h2 h3 := let ⟨a, b⟩ := h.build C s en h1 h2 h3; ⟨⟨a, h3⟩, b⟩
  keep C s t en x φ H h1 h2 h3 h4 := ⟨h.keep C s t en x φ H.1 h1 h2 h3 h4, H.2⟩
  edit C s t en x φ H h1 h2 h3 h4 := let ⟨φ', a, b⟩ := h.edit C s t en x φ H.1 h1 h2 h3 h4; ⟨φ', ⟨a, H.2⟩, b⟩
  ask C s t en x φ H h1 h2 i j h3 := h.ask C s t en x φ H.1 h1 h2 i j h3

theorem unit_mono {K K' e e' : ℕ} (h : K ≤ K') (he : e ≤ e') (n : ℕ) : unit K e n ≤ unit K' e' n := Nat.mul_le_mul h (Nat.pow_le_pow_right (by have := Account.two_le_lg n; omega) he)

/-- What holds for all parts with visible kinds holds for the outer terms of the whole program. -/
theorem parts_kinds {leaf : TermOps} {O : PieceOps ι γ τ ν} (hL : LeafGood leaf) (hO : SmallGood O) (a c : ℕ) (Φ : TermOps → Prop) (hΦ : ∀ P : Parts a c, Kinds P → Φ (joinT P.leaf P.low P.high)) :
    Φ (joinT leaf (lowA O) (highA O)) := by
  obtain ⟨V, Pr, hV⟩ := hO
  obtain ⟨Inv, K₀, e₀, h₀⟩ := hL a c
  obtain ⟨K, e, hK⟩ := kit_unit Pr a c
  refine hΦ {
    leaf := leaf
    low := lowA O
    high := highA O
    leafInv := fun C s t en x φ => Inv C s t en x φ ∧ en.term.kind = .leaf
    lowInv := fun C s t en x φ => LowA V Pr C s t en x φ ∧ en.term.kind = .low
    highInv := fun C s t en x φ => HighA V Pr C s t en x φ
    K := K₀ + 3000000 * K ^ 2
    e := e₀ + 2 * e
    leafGood := (kind_good h₀).mono (by omega) (by omega)
    lowGood := (kind_good (lowA_good hV hK)).mono (by omega) (by omega)
    highGood := (highA_good hV hK).mono (by omega) (by omega) } ⟨fun h => h.2, fun h => h.2, fun {C s t en x φ} h i j hij => ?_⟩
  refine (highA_query hV h hij (hK C).1 (hK C).2).2.trans (Nat.mul_le_mul_right _ ?_)
  have ex : 60000 * unit K e C.n ^ 2 = unit (60000 * K ^ 2) (2 * e) C.n := by unfold unit; ring
  rw [ex]
  exact unit_mono (show 60000 * K ^ 2 ≤ K₀ + 3000000 * K ^ 2 by omega) (show 2 * e ≤ e₀ + 2 * e by omega) C.n

/-- The bound for a query without the logarithms: `R³` for a high rectangle, `S = R⁴` for a leaf and a low one (`RG = R⁴`). -/
def askCost (R : ℕ) : Kind → ℕ
  | .high => R ^ 3
  | _ => R ^ 4

/-- To find the outer term, and then to read it. -/
theorem find_sum (n K e : ℕ) {A : ℕ} (hA : 1 ≤ A) : 1 + (2 * (perNode 256 n + 1) * (lg n + 1) + 3) + unit K e n * A ≤ unit ((K + 1) * 2 ^ 26) (e + 3) n * A := by
  have l2 := Account.two_le_lg n
  have p := Account.node_le n
  unfold unit
  generalize lg n = l at *
  have q : 1 + (2 * (perNode 256 n + 1) * (l + 1) + 3) ≤ 2 ^ 22 * l ^ 3 := by
    have s1 : 1 ≤ l ^ 2 := Nat.one_le_pow _ _ (by omega)
    have s3 : l ^ 2 ≤ l ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc _ ≤ 1 + (2 * (2 ^ 18 * l ^ 2 + 1 * l ^ 2) * (2 * l) + 3) := by gcongr <;> omega
      _ = 4 * (2 ^ 18 + 1) * l ^ 3 + 4 := by ring
      _ ≤ _ := by omega
  have e0 : 1 ≤ l ^ e := Nat.one_le_pow _ _ (by omega)
  have l3 : 1 ≤ l ^ 3 := Nat.one_le_pow _ _ (by omega)
  have a1 : 2 ^ 22 * l ^ 3 ≤ 2 ^ 22 * (l ^ 3 * l ^ e * A) := Nat.mul_le_mul_left _ (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos e0 hA))
  have a2 : K * l ^ e * A ≤ K * (l ^ 3 * l ^ e * A) := by
    rw [Nat.mul_assoc K, Nat.mul_assoc (l ^ 3)]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ l3)
  calc _ ≤ 2 ^ 22 * (l ^ 3 * l ^ e * A) + K * (l ^ 3 * l ^ e * A) := Nat.add_le_add (q.trans a1) a2
    _ = (2 ^ 22 + K) * (l ^ 3 * l ^ e * A) := by ring
    _ ≤ (K + 1) * 2 ^ 26 * (l ^ 3 * l ^ e * A) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- The statement of the three paragraphs, for the structures `T` of the outer terms. -/
def Paragraphs (a c : ℕ) (T : TermOps) : Prop := ∃ K e : ℕ, ∀ (C : Ctx a c) (s m : ℕ), m ≤ side C.n ^ 5 → s + m ≤ C.zs.length →
    let u := unit K e C.n
    let x := (epochOps T).opn C.env (C.pts s)
    let r := eventsS (epochOps T) C.env x.val ((C.zs.drop s).take m)
    x.cost ≤ u * side C.n ^ 9 ∧ r.cost ≤ m * (u * side C.n ^ 4) + 1 ∧
    ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ 2 * C.n → ∃ en, (findS i j r.val.part).val = some en ∧ Born C s en ∧ en.term.Has i j ∧
      ((epochOps T).ask C.env r.val i j).val = C.H (s + m) i j ∧ ((epochOps T).ask C.env r.val i j).cost ≤ u * askCost (side C.n) en.term.kind

theorem paragraphs_kinds (P : Parts a c) (kd : Kinds P) : Paragraphs a c (joinT P.leaf P.low P.high) := by
  obtain ⟨K₁, e₁, h₁⟩ := paragraphs_of P
  refine ⟨K₁ + (P.K + 1) * 2 ^ 26, e₁ + (P.e + 3), fun C s m hm hl => ?_⟩
  intro u x r
  obtain ⟨b1, b2, -⟩ := h₁ C s m hm hl
  have u1 : unit K₁ e₁ C.n ≤ u := unit_mono (Nat.le_add_right _ _) (Nat.le_add_right _ _) C.n
  have u2 : unit ((P.K + 1) * 2 ^ 26) (P.e + 3) C.n ≤ u := unit_mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) C.n
  refine ⟨b1.trans (Nat.mul_le_mul_right _ u1), b2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ u1)) 1), fun i j h0 hij hj => ?_⟩
  have Gd := epoch_good (join_good P)
  obtain ⟨φ, h, -⟩ := eventsS_ok Gd C m s _ 0 (Gd.opn C s (by omega)).1 le_rfl (by change s + m ≤ s + side C.n ^ 5; omega) hl
  obtain ⟨sp, ids, sz, φs, -, st⟩ := h
  obtain ⟨en, he, has, f1, f2⟩ := findS_spec sp h0 hij hj (Account.heights_lt C.n)
  obtain ⟨y, y1, y2⟩ := st en he
  have y1 : r.val.terms.getD en.id none = some y := y1
  have f1 : (findS i j r.val.part).val = some en := f1
  have f2 : (findS i j r.val.part).cost ≤ 2 * (perNode 256 C.n + 1) * (lg C.n + 1) + 3 := f2
  have R1 := side_pos C.n
  have key : ((joinT P.leaf P.low P.high).ask C.env y i j).val = C.H (s + m) i j ∧ ((joinT P.leaf P.low P.high).ask C.env y i j).cost ≤ unit P.K P.e C.n * askCost (side C.n) en.term.kind := by
    refine ⟨((join_good P .leaf).ask C s (s + m) en y _ y2 (by omega) hl i j has).1, ?_⟩
    cases y with
    | leaf y => rw [kd.leaf y2]; exact (P.leafGood.ask C s (s + m) en y _ y2 (by omega) hl i j has).2
    | low y => rw [kd.low y2]; exact (P.lowGood.ask C s (s + m) en y _ y2 (by omega) hl i j has).2
    | high y =>
      refine (kd.ask y2 has).trans (Nat.mul_le_mul_left _ ?_)
      cases en.term.kind
      · exact Nat.pow_le_pow_right R1 (by norm_num)
      · exact Nat.pow_le_pow_right R1 (by norm_num)
      · exact le_rfl
  have pos : 1 ≤ askCost (side C.n) en.term.kind := by cases en.term.kind <;> exact Nat.one_le_pow _ _ R1
  have sum := find_sum C.n P.K P.e pos
  have ev : ((epochOps (joinT P.leaf P.low P.high)).ask C.env r.val i j).val = ((joinT P.leaf P.low P.high).ask C.env y i j).val := by
    change ((epochOps (joinT P.leaf P.low P.high)).ask C.env r.val i j).val = _
    simp only [epochOps, val_bind, f1]
    rw [y1]
  have ec : ((epochOps (joinT P.leaf P.low P.high)).ask C.env r.val i j).cost = 1 + ((findS i j r.val.part).cost + ((joinT P.leaf P.low P.high).ask C.env y i j).cost) := by
    change ((epochOps (joinT P.leaf P.low P.high)).ask C.env r.val i j).cost = _
    simp only [epochOps, cost_bind, cost_tick, f1]
    rw [y1]
  refine ⟨en, f1, ⟨_, sp, he⟩, has, ev.trans key.1, ?_⟩
  rw [ec]
  have k2 := key.2
  exact (by omega : _ ≤ 1 + (2 * (perNode 256 C.n + 1) * (lg C.n + 1) + 3) + unit P.K P.e C.n * askCost (side C.n) en.term.kind).trans (sum.trans (Nat.mul_le_mul_right _ u2))

/-- **The time of an epoch**, with `R = side n`, `S = R⁴ = O(n^(4/9))`, `E = R⁵`, `N = R⁹ = O(n)`.  The epoch may begin after any number `s` of events, and has had any number `m ≤ E` of them.  The random numbers are good for this history (in `C`).
* *Epoch*: "So `Epoch` takes `Õ(n)` time."
* *Events*: "it takes `Õ(S)` time in each of them on average": the first `m` events take `m · Õ(S)` together.
* *Queries*: "The outer term of the pair is found in `Õ(1)` time, again by testing all terms on one path.  Then a leaf takes `Õ(S)` time, a high rectangle `Õ(R³)`, and a low one `Õ(RG) = Õ(S)`": `en` is the outer term that the program finds, and the whole query, with the search, takes at most
`Õ(askCost R en.term.kind)` steps.  Its value is the score of the pair. -/
theorem epoch_paragraphs_all {leaf : TermOps} {O : PieceOps ι γ τ ν} (hL : LeafGood leaf) (hO : SmallGood O) (a c : ℕ) : ∃ K e : ℕ, ∀ (C : Ctx a c) (s m : ℕ), m ≤ side C.n ^ 5 → s + m ≤ C.zs.length →
    let u := unit K e C.n
    let x := (epochA leaf O).opn C.env (C.pts s)
    let r := eventsS (epochA leaf O) C.env x.val ((C.zs.drop s).take m)
    x.cost ≤ u * side C.n ^ 9 ∧ r.cost ≤ m * (u * side C.n ^ 4) + 1 ∧
    ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ 2 * C.n → ∃ en, (findS i j r.val.part).val = some en ∧ Born C s en ∧ en.term.Has i j ∧
      ((epochA leaf O).ask C.env r.val i j).val = C.H (s + m) i j ∧ ((epochA leaf O).ask C.env r.val i j).cost ≤ u * askCost (side C.n) en.term.kind :=
  parts_kinds hL hO a c (Paragraphs a c) paragraphs_kinds

/-- **The three paragraphs for the program of the text.** -/
theorem epoch_paragraphs_text (a c : ℕ) : ∃ K e : ℕ, ∀ (C : Ctx a c) (s m : ℕ), m ≤ side C.n ^ 5 → s + m ≤ C.zs.length →
    let O := epochA (leafT smallT) smallT
    let u := unit K e C.n
    let x := O.opn C.env (C.pts s)
    let r := eventsS O C.env x.val ((C.zs.drop s).take m)
    x.cost ≤ u * side C.n ^ 9 ∧ r.cost ≤ m * (u * side C.n ^ 4) + 1 ∧
    ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ 2 * C.n → ∃ en, (findS i j r.val.part).val = some en ∧ Born C s en ∧ en.term.Has i j ∧
      (O.ask C.env r.val i j).val = C.H (s + m) i j ∧ (O.ask C.env r.val i j).cost ≤ u * askCost (side C.n) en.term.kind :=
  epoch_paragraphs_all (leafT_all smallT_good) smallT_good a c

end RangeLIS.PaperText.Below.All
