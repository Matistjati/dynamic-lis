import RangeLIS.PaperText.FTimeLowMain

/-!
# `lem:replay` with its times, for the sizes of the text
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open DynLIS.CubeOuter (lg)

/-- **"It takes `Õ(RG) = Õ(S)` time."  "So an event in the span of a low rectangle takes `Õ(S)` time on average."**
The sizes are those of a section of an earlier version of the text (`S = RG`, `E = RS`, `H = G²`, `R³ ≤ G`, `n' ≤ RS²`; so `2G ≤ S` and `E ≤ H`), both routes are divided as in `lem:tiling` with the source in slot `0`, `X ≤ 12n'`,
"at the start of the epoch `T(x₁,μ) < 256H`", and an epoch has at most `E` events.  `u = Õ(1)`.  The start takes `Õ(m + GS)` steps, and `GS = HR` is one `Save`.  Difference: none besides those of
`lem_replay_time`. -/
theorem lem_replay_time_sizes : ∃ c e : ℕ, ∀ (Q : ℕ) (χ : Fin Q → ℕ) (D : LowData) (n n' R E H : ℕ) (P : Finset Pt), Sizes n' R D.G D.S E H → D.X ≤ 12 * n' →
    D.pathF = divide R D.S D.X {0} 0 → D.pathB = divide R D.S D.X {0} 0 → LowGiven D n P → tr P 0 D.X D.x₁ D.μ < 256 * H →
    let u := polylog c e n Q 0; let b := startReal n χ D (D.fwd.points P);
    ∀ es : List Ev, es.length ≤ E → OkRun P es → D.AllGood χ (D.start χ P) es → (∀ e ∈ es, 0 < e.c.1 ∧ e.c.1 ≤ D.X) →
      let q := runL (kitT n D.S χ) D b.val es;
      b.cost ≤ 3400 * u * ((D.fwd.points P).length + D.G * D.S) ∧
      q.cost ≤ 1 + (es.map fun e => if D.fwd.inRange e then 3400 * u * D.S else 1).sum ∧
      ∀ x z, D.x₁ ≤ x → x < D.μ → D.μ ≤ z → z ≤ D.z₂ → let a := queryT (kitT n D.S χ) D.x₁ q.val x z; a.val = tr (runEv P es) 0 D.X x z ∧ a.cost ≤ 13 * u * D.S := by
  obtain ⟨c, e, T⟩ := lem_replay_time
  refine ⟨c, e, ?_⟩
  intro Q χ D n n' R E H P hz hX hF hB hg h0 u b es hE ok good hs q
  obtain ⟨b1, b2, -, -, -, -, -, -, b9⟩ := hz.basic
  have hS := hg.fwd.ok.size
  change 1 ≤ D.S at hS
  have h12F : D.pathF.length ≤ 12 * R := (lem_tiling_single hz.two hS hz.hn hg.ok.slots.le hX D.fwd rfl fun i => hF).2.2.2.1
  have h12B : D.pathB.length ≤ 12 * R := (lem_tiling_single hz.two hS hz.hn hg.ok.slots.le hX D.bwd (sub_self _) fun i => by
    change D.pathB = divide R D.S D.X {0} (D.X - D.X); rw [sub_self]; exact hB).2.2.2.1
  obtain ⟨t1, t2, t3⟩ := T Q χ D n (257 * H) P hg es ok good hs (by omega)
  obtain ⟨R2, RG, eS, -, eH, -⟩ := hz
  have RR : R ≤ R ^ 3 := by nlinarith [Nat.one_le_pow 2 R (by omega), show R ^ 3 = R * R ^ 2 by ring]
  have hRG : R ≤ D.G := RR.trans RG
  have hRS : R ≤ D.S := by rw [eS]; exact Nat.le_mul_of_pos_right _ (by omega)
  have G1 : 1 ≤ D.G := by omega
  have key : (257 * H + 1) * (D.pathF.length + 1) ≤ 3354 * D.S * D.G := by
    have a1 : 257 * H + 1 ≤ 258 * D.G ^ 2 := by rw [eH]; have := Nat.one_le_pow 2 D.G G1; omega
    calc (257 * H + 1) * (D.pathF.length + 1) ≤ (258 * D.G ^ 2) * (13 * R) := Nat.mul_le_mul a1 (by omega)
      _ = 3354 * D.S * D.G := by rw [eS]; ring
  refine ⟨t1.trans ?_, t2.trans (Nat.add_le_add_left (List.sum_le_sum fun e' _ => ?_) _), fun x z x1 x2 z1 z2 => ?_⟩
  · change u * _ ≤ _
    have a1 : (D.pathF.length + D.pathB.length + 2) * D.S ≤ 26 * (D.G * D.S) := by
      calc _ ≤ (26 * D.G) * D.S := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    calc u * _ ≤ u * (3400 * ((D.fwd.points P).length + D.G * D.S)) := Nat.mul_le_mul_left _ (by
          have : 3354 * D.S * D.G = 3354 * (D.G * D.S) := by ring
          omega)
      _ = _ := by ring
  · split_ifs
    · have := Nat.div_le_of_le_mul (key.trans (le_of_eq (Nat.mul_comm _ _)))
      calc _ ≤ u * (3400 * D.S) := Nat.mul_le_mul_left u (by omega)
        _ = _ := by ring
    · exact le_rfl
  · obtain ⟨a1, a2⟩ := t3 x z x1 x2 z1 z2
    refine ⟨a1, a2.trans ?_⟩
    calc u * (D.G * (D.pathF.length + 1)) ≤ u * (D.G * (13 * R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 13 * u * D.S := by rw [eS]; ring

end RangeLIS.PaperText.Below
