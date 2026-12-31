import RangeLIS.Short.LowDivider

/-!
# Short proof, low calculations, 3: the inputs as a part of the calculation

**Paper:** `lem:inputs`: "the change of the inputs `ω_i` since the save has a helper with `≲ k` flags and the price `≲ P`".

* `calc_path`: `k` events change each profile by at most `3 k` patches;
* **`inputs_side`**: `LowState.inputs` is the right side for the names with the first cut `0`; the preparation, which is made for each list, goes into the price.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.Curve (Screen full Path Entry)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {W : Truth} {b u D : ℕ}

theorem calc_path {C : Calc} {now f : ℕ} (ok : C.Ok W now) (hf : f ≤ C.t) (h1 : C.I.D₀ ≤ u) (h2 : u ≤ D) (h3 : D ≤ now) : Path (C.shape C.I f) (3 * (C.I.own W u D).length) (C.F u f) (C.F D f) := by
  induction D, h2 using Nat.le_induction with
  | base => rw [Curve.Ind.Place.own_self]; exact .refl (ok.rise u h1 h3 f hf)
  | succ D h ih =>
    rw [Curve.Ind.Place.own_split h (Nat.le_succ D), List.length_append, Nat.mul_add]
    exact (ih (by omega)).trans (ok.event D (h1.trans h) (by omega) f hf)

/-- What `lem_inputs` says of a program, with its exponent. -/
def InputOk (b a' : ℕ) (inp : ℕ → ℤ → ℤ → ℤ → Screen → ℕ → Steps Screen) : Prop := ∀ (W : Truth) (I : Place) (μ : ℤ) (u D κ φ ρ : ℕ) (Q : Screen), W.Ok b → I.Ok W → I.d < μ → μ ≤ I.e → I.D₀ ≤ u → u ≤ D → D ≤ W.es.length →
    let k := (I.own W u D).length
    1 ≤ k → 1 ≤ κ → Q.Good (full 0 0 (W.n - μ) (W.n - I.d)) (fun _ z => dividerAt W I μ D (W.n - z) - dividerAt W I μ u (W.n - z)) κ φ ρ →
      let r := inp W.n I.d I.e μ Q k
      r.cost ≤ L W.n ^ a' * (κ * (1 + k + φ) + ρ) ∧
        r.val.Good (full I.d μ I.d I.e) (fun i x => inputAt W I μ D i x - inputAt W I μ u i x) (L W.n ^ a') (L W.n ^ a' * k) (L W.n ^ a' * k)

/-- A helper that is prepared for each list. -/
def lazyS (Q : Steps Screen) : Screen := ⟨fun l => do let Q ← Q; Q.points l, fun l => do let Q ← Q; Q.test l⟩

theorem lazy_good {Q : Steps Screen} {S : BelowHalf.Meet.Shape} {M : BelowHalf.Meet.Mat} {κ φ ρ c : ℕ} (h : Q.val.Good S M κ φ ρ) (hc : Q.cost ≤ c) : (lazyS Q).Good S M κ φ (c + ρ) where
  points l a o := by
    obtain ⟨e, t⟩ := h.points l a o
    refine ⟨e, ?_⟩
    show Q.cost + (Q.val.points l).cost ≤ _
    omega
  test l a o := by
    obtain ⟨e, f, t⟩ := h.test l a o
    refine ⟨e, f, ?_⟩
    show Q.cost + (Q.val.test l).cost ≤ _
    omega

/-- The numbers: with `κ' = 4 A K`. -/
theorem input_nums {A K g e : ℕ} (hA : 1 ≤ A) (hK : 1 ≤ K) (hg : 1 ≤ g) : let κ := 4 * A * K
    (∀ m : ℕ, A * (m + 1) + A * K ≤ κ * (m + 1)) ∧ A * e ≤ κ * g * e ∧ A * (K * (1 + e + K * g * e) + K * K * g ^ 2 * e) + A * e ≤ A * K + κ * κ * g ^ 2 * e := by
  intro κ
  have k1 : A ≤ A * K := Nat.le_mul_of_pos_right _ hK
  have k2 : κ = 4 * (A * K) := by show 4 * A * K = _; ring
  refine ⟨fun m => ?_, ?_, ?_⟩
  · rw [k2]; nlinarith [Nat.mul_le_mul_right (m + 1) k1, Nat.zero_le (A * K * m)]
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ hg)
  · obtain ⟨X, hX⟩ : ∃ X, X = A * K * K * g ^ 2 * e := ⟨_, rfl⟩
    have g2 : 1 ≤ g ^ 2 := Nat.one_le_pow _ _ hg
    have gg : g ≤ g ^ 2 := by nlinarith
    have x0 : A * e ≤ X := by
      calc A * e = A * 1 * 1 * 1 * e := by ring
        _ ≤ _ := by rw [hX]; gcongr
    have x1 : A * K * e ≤ X := by
      calc A * K * e = A * K * 1 * 1 * e := by ring
        _ ≤ _ := by rw [hX]; gcongr
    have x2 : A * K * K * g * e ≤ X := by rw [hX]; gcongr
    have x3 : 16 * X ≤ κ * κ * g ^ 2 * e := by
      calc 16 * X = 16 * (1 * A * K * K * g ^ 2 * e) := by rw [hX]; ring
        _ ≤ 16 * (A * A * K * K * g ^ 2 * e) := by gcongr
        _ = _ := by show _ = 4 * A * K * (4 * A * K) * g ^ 2 * e; ring
    have e1 : A * (K * (1 + e + K * g * e) + K * K * g ^ 2 * e) = A * K + A * K * e + A * K * K * g * e + X := by rw [hX]; ring
    rw [e1]; omega

variable {I : Place} {Cd : CalcData} {μ : ℤ} {now ω K g a' : ℕ} {v : Side} {inp : ℕ → ℤ → ℤ → ℤ → Screen → ℕ → Steps Screen}

/-- The inputs, read from the divider profile. -/
theorem input_read {r : Entry} (hμ : I.d < μ) (h : ∀ x, I.d ≤ x → x ≤ μ → (dividerRead W.n r x).val = dividerAt W I μ u x ∧ (dividerRead W.n r x).cost ≤ ω) {i x : ℤ} (hi : I.d ≤ i) (hx : I.d ≤ x) :
    (inputRead W.n μ r i x).val = inputAt W I μ u i x ∧ (inputRead W.n μ r i x).cost ≤ 1 + 2 * ω := by
  have m : ∀ y, dividerAt W I μ u (min y μ) = dividerAt W I μ u y := fun y => by unfold dividerAt; rw [min_assoc, min_self]
  obtain ⟨a1, a2⟩ := h (min i μ) (by omega) (min_le_right _ _)
  obtain ⟨b1, b2⟩ := h (min x μ) (by omega) (min_le_right _ _)
  constructor
  · show min 0 ((dividerRead W.n r (min i μ)).val - (dividerRead W.n r (min x μ)).val) = _
    rw [a1, b1, m, m]; rfl
  · show 1 + ((dividerRead W.n r (min i μ)).cost + ((dividerRead W.n r (min x μ)).cost + 0)) ≤ _
    omega

/-- **The part `0` of a low calculation.** -/
theorem inputs_side (T : InputOk b a' inp) (hW : W.Ok b) (ok : (lowCalc W I Cd μ).Ok W now) (hμ : I.d < μ ∧ μ ≤ I.e) (all : Cd.AllFirst I.d μ) (h1 : I.D₀ ≤ u) (h2 : u ≤ D) (h3 : D ≤ now) (hK : 1 ≤ K) (hg : 1 ≤ g)
    (rd : ∀ x, I.d ≤ x → x ≤ μ → (dividerRead W.n v.old x).val = dividerAt W I μ u x ∧ (dividerRead W.n v.old x).cost ≤ ω) (pos : 1 ≤ (I.own W u D).length)
    (df : v.diff.Good (full 0 0 (W.n - μ) (W.n - I.d)) (fun _ z => dividerAt W I μ D (W.n - z) - dividerAt W I μ u (W.n - z)) K (K * g * (I.own W u D).length) (K * K * g ^ 2 * (I.own W u D).length)) :
    let e := (I.own W u D).length; let κ := 4 * L W.n ^ a' * K
    (⟨inputRead W.n μ v.old, inputRead W.n μ v.new, lazyS (inp W.n I.d I.e μ v.diff e), fun _ => return none⟩ : Side).Good (Cd.newShape I 0) ((lowCalc W I Cd μ).F u 0) ((lowCalc W I Cd μ).F D 0) (3 * e) (1 + 2 * ω) κ (κ * g * e) (κ * κ * g ^ 2 * e) False := by
  intro e κ
  have sh : Cd.newShape I 0 = full I.d μ I.d I.e := by show full (Cd.fst 0) Cd.i₁ I.d I.e = _; rw [all.1, all.2 0 (Nat.zero_le _)]
  obtain ⟨c, q⟩ := T W I μ u D K _ _ _ hW ok.place.1 hμ.1 hμ.2 h1 h2 (h3.trans ok.place.2.2) pos hK df
  obtain ⟨n1, n2, n3⟩ := input_nums (e := e) (Nat.one_le_pow a' _ (by have := Curve.Text.six_le W.n; omega) : 1 ≤ L W.n ^ a') hK hg
  have n1 : ∀ m : ℕ, L W.n ^ a' * (m + 1) + L W.n ^ a' * K ≤ κ * (m + 1) := n1
  have n3 : L W.n ^ a' * (K * (1 + e + K * g * e) + K * K * g ^ 2 * e) + L W.n ^ a' * e ≤ L W.n ^ a' * K + κ * κ * g ^ 2 * e := n3
  refine ⟨fun i x f => ?_, (calc_path ok (Nat.zero_le _) h1 h2 h3).near, ?_, False.elim, False.elim⟩
  · rw [sh] at f
    have f := Curve.feas_full.1 f
    exact input_read hμ.1 rd (by omega) (by omega)
  · rw [sh]
    have G : (lazyS (inp W.n I.d I.e μ v.diff e)).Good _ _ (L W.n ^ a') (L W.n ^ a' * e) (L W.n ^ a' * (K * (1 + e + K * g * e) + K * K * g ^ 2 * e) + L W.n ^ a' * e) := lazy_good q c
    refine ⟨fun l a o => ?_, fun l a o => ?_⟩
    · obtain ⟨x, y⟩ := G.points l a o
      refine ⟨x, y.trans ?_⟩
      have := n1 l.length
      omega
    · obtain ⟨x, y, z⟩ := G.test l a o
      refine ⟨x, y.trans n2, z.trans ?_⟩
      have := n1 l.length
      omega

end RangeLIS.Short.LowT
