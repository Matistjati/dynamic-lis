import RangeLIS.Curve.OGroup

/-!
# O3: one group (`GroupGood`)

**Paper:** `lem:opening`.

Install the terms, all rises of the first name, the first output profile, then the drop names.  The price is `(t + 1)` times a power of the logarithm for every pivot, every term and every number of the two families.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Vec Table Table.Is tableGood vecGood)
open RangeLIS.Curve.High (mx)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σ : Type}

/-- Different drop names are not many. -/
theorem sorted_length : ∀ (L : List (ℤ × ℤ)) (q n₁ : ℤ), q ≤ n₁ → L.Pairwise (fun p p' => p.1 < p'.1) → (∀ p ∈ L, q < p.1 ∧ p.1 ≤ n₁) → (L.length : ℤ) ≤ n₁ - q
  | [], q, n₁, h, _, _ => by simpa using h
  | p :: L, q, n₁, _, h1, h2 => by
    obtain ⟨l1, l2⟩ := List.pairwise_cons.1 h1
    obtain ⟨p1, p2⟩ := h2 p List.mem_cons_self
    have := sorted_length L p.1 n₁ p2 l2 fun p' hp' => ⟨l1 p' hp', (h2 p' (List.mem_cons_of_mem _ hp')).2⟩
    rw [List.length_cons]; push_cast; omega

/-- **The sum of all prices of a group**: `w` its weight, `x`, `q` the rises and drops at the entrance, `y`, `q'` those at the exit. -/
theorem group_price {κ τ v l t w x q y q' c c' t₀ t₁ t₂ o ρ v₀ a₀ a₁ δ K : ℕ} (h0 : t₀ ≤ τ) (h1 : t₁ ≤ (κ + τ + 1) * w + 1) (h2 : t₂ ≤ x * (1 + (t + 1) * c) + 1) (h3 : o ≤ (t + 1) * c) (h4 : ρ ≤ (y + 1) * (l * ((t + 1) * c + 1) + 3))
    (h5 : v₀ ≤ v) (h6 : a₀ ≤ τ) (h7 : a₁ ≤ τ) (h8 : δ ≤ q * ((t + 1) * c') + 1) (hK : (κ + τ + 1) + (1 + c) + c + (l * (c + 1) + 3) + c' + 6 + v + 3 * τ ≤ K) :
    t₀ + (t₁ + (t₂ + (o + (ρ + (q + 1 + (v₀ + (a₀ + (a₁ + (δ + 0))))))))) ≤ K * (t + 1) * (w + (x + q) + (y + q') + 1) := by
  set Z := w + (x + q) + (y + q') + 1 with eZ
  have zp : 1 ≤ Z := by omega
  set Y := (t + 1) * Z with eY
  have y0 : Z ≤ Y := Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
  have y1 : t₁ ≤ (κ + τ + 1) * Y + Y := by
    have := Nat.mul_le_mul_left (κ + τ + 1) (show w ≤ Y by omega)
    omega
  have y2 : t₂ ≤ (1 + c) * Y + Y := by
    have : x * (1 + (t + 1) * c) ≤ Z * ((t + 1) * (1 + c)) := Nat.mul_le_mul (by omega) (by nlinarith)
    have e1 : Z * ((t + 1) * (1 + c)) = (1 + c) * Y := by rw [eY]; ring
    omega
  have y3 : o ≤ c * Y := by
    refine h3.trans ?_
    calc (t + 1) * c ≤ (t + 1) * c * Z := Nat.le_mul_of_pos_right _ zp
      _ = _ := by rw [eY]; ring
  have y4 : ρ ≤ (l * (c + 1) + 3) * Y := by
    refine h4.trans ?_
    calc _ ≤ Z * ((t + 1) * (l * (c + 1) + 3)) := by
          refine Nat.mul_le_mul (by omega) ?_
          have : l * ((t + 1) * c + 1) ≤ l * ((t + 1) * (c + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
          have e1 : l * ((t + 1) * (c + 1)) = (t + 1) * (l * (c + 1)) := by ring
          have e2 : (t + 1) * (l * (c + 1) + 3) = (t + 1) * (l * (c + 1)) + 3 * (t + 1) := by ring
          rw [e2]; omega
      _ = _ := by rw [eY]; ring
  have y5 : δ ≤ c' * Y + Y := by
    have : q * ((t + 1) * c') ≤ Z * ((t + 1) * c') := Nat.mul_le_mul_right _ (by omega)
    have e1 : Z * ((t + 1) * c') = c' * Y := by rw [eY]; ring
    omega
  have y6 : ∀ z, z ≤ z * Y := fun z => Nat.le_mul_of_pos_right _ (zp.trans y0)
  have y7 := y6 v
  have y8 := y6 τ
  calc _ ≤ (κ + τ + 1) * Y + (1 + c) * Y + c * Y + (l * (c + 1) + 3) * Y + c' * Y + 6 * Y + v * Y + 3 * (τ * Y) := by omega
    _ = ((κ + τ + 1) + (1 + c) + c + (l * (c + 1) + 3) + c' + 6 + v + 3 * τ) * Y := by ring
    _ ≤ K * Y := Nat.mul_le_mul_right _ hK
    _ = _ := by rw [eY]; ring

/-- **One group of either row.** -/
noncomputable def groupGood : {P // GroupGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n κ => (κ + tableGood.1.unit n 0 + 1) + (1 + (2 + 2 * tableGood.1.unit n 0 + 2 * κ)) * 3 + (lg n * ((2 + 2 * tableGood.1.unit n 0 + 2 * κ) + 1) + 3) +
      (2 + (2 + 2 * tableGood.1.unit n 0 + 2 * κ) + lg n * (2 * (2 + 2 * tableGood.1.unit n 0 + 2 * κ) + 1) + vecGood.1.unit n 0 + tableGood.1.unit n 0) * 2 + 10 + vecGood.1.unit n 0 * 2 + tableGood.1.unit n 0 * 4 := by cheap
  refine ⟨P, fun σ n κ t a n₁ d e W dr B I cand M F F' r f S ha hn hd hn' hN hB hS hF' hnext hW hf => ?_⟩
  have h0 := hP n 0
  have hn0 := hP n κ
  beta_reduce at h0 hn0
  have s : Setting B I cand M F F' a n₁ d e W κ t n r f dr := ⟨hB, hN, ⟨ha, hn⟩, ⟨hd, hn'⟩, hnext, hF', hW, hf⟩
  have hτ : τ₀ n = tableGood.1.unit n 0 := rfl
  -- the drop names
  have dn : ∀ p ∈ S.drops, (a < p.1 ∧ p.1 ≤ n₁) ∧ (d ≤ p.2 ∧ p.2 ≤ e) ∧ dr p.1 := fun p hp => by
    have := (hS.names p.1).2 ⟨p.2, hp⟩
    exact ⟨this.1, hS.drops.2 p hp, this.2⟩
  have len : S.drops.length ≤ n := by
    have := sorted_length S.drops a n₁ ha hS.drops.1 fun p hp => (dn p hp).1
    omega
  have Fa : ∀ x, d ≤ x → x ≤ e → F a x = S.base + (S.rises.countP fun y => decide (y ≤ x) : ℕ) := fun x x1 x2 => by
    rw [hS.val a x le_rfl ha x1 x2]
    have : (S.drops.countP fun p => decide (p.1 ≤ a ∧ x ≤ p.2) : ℕ) = 0 := List.countP_eq_zero.2 fun p hp => by have := (dn p hp).1.1; simp; omega
    unfold Stair.val; rw [this]; simp
  have Fi : ∀ i x, a ≤ i → i ≤ n₁ → d ≤ x → x ≤ e → F i x = F a x - lost S.drops i x := fun i x i1 i2 x1 x2 => by rw [hS.val i x i1 i2 x1 x2, Fa x x1 x2]; rfl
  -- the first table
  have T0 := (tableGood.2 σ n 0 B.N (by omega) (by omega)).1
  obtain ⟨i1, i2⟩ := install_spec hB hN B.N 0 (Table.start 0 B.N).val _ (by omega) T0.1 fun j hj => absurd hj (Nat.not_lt_zero _)
  obtain ⟨j1, j2⟩ := rises_spec hB hN S.rises _ _ i1 hS.rises.2
  set T₀ := Table.start (α := σ) 0 B.N with eT0
  set T₁ := installT B B.N 0 T₀.val with eT1
  set T := risesT B S.rises T₁.val with eT
  have hT : TIs B I T.val (F a) := j1.congr hB fun x y x1 x2 y1 y2 => by rw [Fa x x1 x2, Fa y y1 y2]; ring
  -- the first output
  obtain ⟨b1, b2⟩ := s.output ⟨le_rfl, ha⟩ hT le_rfl hd
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := climb_spec (n := n) (g := outputT B f T.val a) (G := F' a) (c := (t + 1) * c₀ n κ) (e - d).toNat d (F' a d) hd (by omega) hn' (fun x x1 x2 => s.output ⟨le_rfl, ha⟩ hT x1 x2) hF'.steps rfl
  set R := climbT e (outputT B f T.val a) (e - d).toNat d (F' a d) with eR
  -- the drops
  have V0 := (vecGood.2 n 0 a n₁ zeroCold _ ha hn zero_reads).1
  have A0 := tableGood.2 (Table σ) n 0 S.drops.length (by omega) (by omega)
  have A1 := (A0.2 _ _ A0.1.1 0 le_rfl (by omega)).2 T.val
  set N₀ := Vec.start a n₁ with eN0
  set A₀ := Table.start (α := Table σ) 0 S.drops.length with eA0
  set A₁ := A₀.val.put 0 T.val with eA1
  have hV : Upto ⟨N₀.val, A₁.val⟩ B I a n₁ F S.drops.length 0 T.val a :=
    ⟨_, _, V0.1 False, A1.1, fun i _ _ => ⟨le_rfl, le_rfl⟩, fun i _ _ => rfl, ite_eq_left rfl, fun i h1 h2 => absurd h1 (not_le.2 h2)⟩
  obtain ⟨⟨d1, d2, d3⟩, ⟨Num, Tab, d4, d5, d6⟩, d7⟩ := drops_spec s len S.drops 0 T.val ⟨N₀.val, A₁.val⟩ a le_rfl ha (by omega) hV hT hS.drops.1 dn Fi
  rw [Nat.cast_zero] at d1 d2 d3 d4 d5 d7
  set D := dropsT B f n₁ d e S.drops 0 T.val ⟨N₀.val, A₁.val⟩ with eD
  have ev : (groupT B a n₁ d e f S).val = (⟨F' a d, R.val, D.val.1⟩, D.val.2) := by
    show ((⟨(outputT B f T.val a d).val, (climbT e (outputT B f T.val a) (e - d).toNat d (outputT B f T.val a d).val).val, D.val.1⟩ : Stair), D.val.2) = _
    rw [b1]
  have ec : (groupT B a n₁ d e f S).cost = T₀.cost + (T₁.cost + (T.cost + ((outputT B f T.val a d).cost + (R.cost + (S.drops.length + 1 + (N₀.cost + (A₀.cost + (A₁.cost + (D.cost + 0))))))))) := by
    show T₀.cost + (T₁.cost + (T.cost + ((outputT B f T.val a d).cost + ((climbT e (outputT B f T.val a) (e - d).toNat d (outputT B f T.val a d).val).cost + _)))) = _
    rw [b1]; rfl
  intro G
  rw [show G.val = _ from ev, show G.cost = _ from ec]
  have mem : ∀ i, (∃ w, (i, w) ∈ S.drops) ↔ ∃ w, (i, w) ∈ D.val.1 := fun i => by
    have q : ∀ L : List (ℤ × ℤ), (∃ w, (i, w) ∈ L) ↔ i ∈ L.map Prod.fst := fun L => by simp
    rw [q, q, d1]
  refine ⟨⟨⟨r1, r2⟩, ⟨?_, d2⟩, fun i => (hS.names i).trans (mem i), fun i x i1 i2 x1 x2 => ?_⟩, fun i i1 i2 k hk => ?_, ?_⟩
  · have := List.pairwise_map.2 hS.drops.1
    rw [← d1] at this
    exact List.pairwise_map.1 this
  · rw [d3 i x i1 i2 x1 x2, r3 x x1 x2]; rfl
  · obtain ⟨⟨m1, m2⟩, T', t1, G', g1, g2⟩ := d6 i i1 i2
    obtain ⟨s', s1, s2⟩ := g2 k hk
    have a1 := ((vecGood.2 n 0 a n₁ zeroCold _ ha hn zero_reads).2 False _ Num (fun h => h.elim) d4).1 i i1 i2
    have a2 := (A0.2 _ _ d5 (Num i) m1 m2).1
    have a3 := (table hN g1 hk).1
    have g : (D.val.2.tab.get (Num i)).val = some T' := a2.1.trans t1
    constructor
    · show (D.val.2.num.get zeroCold i).cost + ((D.val.2.tab.get (D.val.2.num.get zeroCold i).val).cost + _) ≤ _
      rw [a1.1, g]
      show _ + (_ + (T'.get k).cost) ≤ _
      have := a1.2; have := a2.2; have := a3.2
      omega
    · refine ⟨s', ?_, s2⟩
      show (match (D.val.2.tab.get (D.val.2.num.get zeroCold i).val).val with | none => (pure none : Steps (Option σ)) | some T => T.get k).val = _
      rw [a1.1, g]
      exact a3.1.trans s1
  · -- the price
    have w1 : ∑ i ∈ Finset.range B.N, (κ * (r (0 + i) + 1) + τ₀ n + 1) ≤ (κ + τ₀ n + 1) * B.weight r := by
      unfold Block.weight
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Nat.zero_add]; nlinarith [Nat.zero_le (r i * τ₀ n), Nat.zero_le (r i)]
    have q2 : T.cost ≤ S.rises.length * (1 + (t + 1) * c₀ n κ) + 1 := by
      refine j2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ 1)) 1)
      unfold c₀
      have : t * (1 + 2 * τ₀ n + κ) ≤ t * (2 + 2 * τ₀ n + 2 * κ) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul t 1, one_mul]; omega
    exact group_price T0.2 (i2.trans (Nat.add_le_add_right w1 1)) q2 b2 r4 V0.2 A0.1.2 A1.2 d7 (by
      refine le_trans ?_ hn0
      unfold c₁ c₀
      rw [hτ]; omega)

end RangeLIS.Curve.Low
