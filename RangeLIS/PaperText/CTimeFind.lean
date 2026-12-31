import RangeLIS.PaperText.CTimeKey
import RangeLIS.PaperText.CTimeBand

/-! # Time, 24: `Local` finds the interval of change on the stored copies (§"Finding the interval of change")

`Gl` is the copy in the lower state, `Gu` the one in the higher state, and `Gn` the new one of both (it has the bands and the intervals `H_p`). `findI_time`: the steps are
`O((B+N) λ (Q+1) log M (λ+τ))` with at most `B` seams and bands and at most `N` rounds: "the search takes `Õ(S+M/S)` time". -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ} {c : ℕ × ℕ}

/-- The interval `J` that `Local` returns: the bands, the walk with at most `N` rounds, the tests, the two ends. -/
def findJ {σ1 σ2 : Type} (rb : σ2 → ℕ → ℕ → Steps ℤ) (prL prU : ℕ → Steps (Ans Q)) (Gl Gn : List (Array (Win Q σ1 σ2))) (S Y k N : ℕ) : Steps (Option (ℕ × ℕ)) := do
  let b ← bandsT prU S k Gn
  let w ← walkT (roundT rb prL Gl Gn S k) Y N k
  let l ← appendL b w
  endsI (testT prL prU) Y l

/-- The intervals `H_p` are found in the new copy. -/
theorem HOk.of_kept {PN : Finset (ℕ × ℕ)} (hPN : IsView (C.pts PN)) {Gn : List (Array (Win Q Sc.σ1 Sc.σ2))} (hG : IsCopy (C.pts PN) Sc ag2 K0 lam Gn) (hK : KeptN C c b1 Gn)
    (hlam : C.Y + 1 ≤ 2 ^ lam) : HOk C c (Nat.log 2 C.M + Q + 4 * lam + 8) Gn := fun v hv => by
  obtain ⟨⟨e, j, l1, l2, l3, -, a, ha, i, hi, hW, l, hB, he⟩, l5⟩ := lookL_spec (C := C.pts PN) hPN hG hv hlam
  refine ⟨⟨(e, j), l1, fun k1 k2 z z1 z2 => ?_⟩, l5⟩
  have := hK a ha i hi (by rw [hW]; exact k1) (by rw [hW]; exact k2)
  rw [hB, hW] at this
  have := (this e he).2 j l2 z (by rw [l3]; exact z1) z2
  rw [l3] at this; exact this

/-- **The interval that `Local` returns, on the stored copies**: it is `J = {z : f̂↑(z) > f̂↓(z)}`. `N` is the cap: at least `r + g + 1`. -/
theorem findJ_spec (h : IsPair C c) {PN : Finset (ℕ × ℕ)} (hPN : IsView (C.pts PN)) {Gl Gu Gn : List (Array (Win Q Sc.σ1 Sc.σ2))} (hGl : IsCopy C Sc ag K0 lam Gl)
    (hGu : IsCopy (C.add c) Sc ag1 K0 lam Gu) (hGn : IsCopy (C.pts PN) Sc ag2 K0 lam Gn) (hK : KeptN C c b1 Gn) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hl : 1 ≤ lam)
    (hlam : C.Y + 1 ≤ 2 ^ lam) {N : ℕ} (hN : cap C ≤ N) :
    let r := findJ Sc.rb (probeS Sc.rt Sc.ra Sc.rb rf Gl) (probeS Sc.rt Sc.ra Sc.rb rf Gu) Gl Gn C.S C.Y c.2 N
    (∀ a b, r.val = some (a, b) → a ≤ b ∧ b ≤ C.Y) ∧ (∀ z ≤ C.Y, InI r.val z ↔ InJ C c z) ∧
    r.cost ≤ 4500 * ((b1 + N + 1) * ((lam + 1) * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1)))) := by
  intro r
  have hC := h.dn
  have pL : PrOk C (probeS Sc.rt Sc.ra Sc.rb rf Gl) (400 * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1))) := fun z hz => probeS_spec hC hGl hrf hl hz
  have pU : PrOk (C.add c) (probeS Sc.rt Sc.ra Sc.rb rf Gu) (400 * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1))) := fun z hz =>
    probeS_spec (C := C.add c) h.up hGu (rf := rf) hrf hl hz
  have rdok : RoundOk C c _ (roundT Sc.rb (probeS Sc.rt Sc.ra Sc.rb rf Gl) Gl Gn C.S c.2) := fun q hq hk => roundT_spec h hGl (.of_kept hPN hGn hK hlam) pL hlam le_rfl hq hk
  obtain ⟨b1', b2', b3', b4'⟩ := bandsT_spec h hGn hK pU hlam
  obtain ⟨w1, w2, w3⟩ := walkT_cost rdok N c.2 le_rfl
  have test := fun z (hz : z ≤ C.Y) => testT_spec h pL pU hz
  have finds := fun z (hz : z ≤ C.Y) hJ => walkT_finds h rdok hz hJ N c.2 ((left_le_cap _).trans hN) le_rfl (InJ.ge hJ)
  have er : r = findJ Sc.rb (probeS Sc.rt Sc.ra Sc.rb rf Gl) (probeS Sc.rt Sc.ra Sc.rb rf Gu) Gl Gn C.S C.Y c.2 N := rfl
  clear_value r; subst er
  unfold findJ
  simp only [val_bind, cost_bind, val_appendL, cost_appendL]
  generalize probeS Sc.rt Sc.ra Sc.rb rf Gu = prU at *
  generalize bandsT prU C.S c.2 Gn = b at *
  generalize walkT (roundT Sc.rb (probeS Sc.rt Sc.ra Sc.rb rf Gl) Gl Gn C.S c.2) C.Y N c.2 = w at *
  generalize probeS Sc.rt Sc.ra Sc.rb rf Gl = prL at *
  obtain ⟨e1, e2, e3⟩ := endsI_spec h test hlam (l := b.val ++ w.val) (fun t ht => (List.mem_append.1 ht).elim (b2' t) (w3 t)) fun ⟨z, hz, hJ⟩ => by
    obtain ⟨t, h1, h2⟩ := finds z hz hJ
    exact ⟨t, List.mem_append.2 (h1.imp (b1' t) id), h2⟩
  refine ⟨e1, e2, ?_⟩
  rw [List.length_append] at e3
  have q1 : 1 ≤ lam + 2 * τ := by omega
  have v1 : (lam + 2 * τ) ≤ (Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1) := (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have v2 : Q + 1 ≤ (Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1) := (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have v3 : Nat.log 2 C.M + 1 ≤ (Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  generalize (Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1) = V at *
  generalize Nat.log 2 C.M = g at *
  have k1 : V ≤ (lam + 1) * V := Nat.le_mul_of_pos_left _ (by omega)
  have k2 : (lam + 1) * (400 * V + 1) ≤ 401 * ((lam + 1) * V) := by
    calc _ ≤ (lam + 1) * (401 * V) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have k3 : (lam + 1) * (τ + 400 * V + 1) ≤ 402 * ((lam + 1) * V) := by
    calc _ ≤ (lam + 1) * (402 * V) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have k4 : (lam + 1) * (2 * (400 * V) + 1) ≤ 801 * ((lam + 1) * V) := by
    calc _ ≤ (lam + 1) * (801 * V) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  generalize (lam + 1) * V = Z at *
  have m1 : b1 * ((lam + 1) * (400 * V + 1) + 5) ≤ b1 * (406 * Z) := Nat.mul_le_mul_left _ (by omega)
  have m2 : N * (400 * V + 2 * (g + Q + 4 * lam + 8) + τ + ((lam + 1) * (τ + 400 * V + 1) + 1) + 5) ≤ N * (840 * Z) := Nat.mul_le_mul_left _ (by omega)
  have m3 : (2 * (400 * V) + 1) * (b.val.length + w.val.length) ≤ (801 * Z) * (3 * b1 + 3 * N) := Nat.mul_le_mul (by omega) (by omega)
  have m4 : b1 * 1 ≤ b1 * Z := Nat.mul_le_mul_left _ (by omega)
  have n1 : b1 * (406 * Z) = 406 * (b1 * Z) := by ring
  have n2 : N * (840 * Z) = 840 * (N * Z) := by ring
  have n3 : (801 * Z) * (3 * b1 + 3 * N) = 2403 * (b1 * Z) + 2403 * (N * Z) := by ring
  have n4 : 4500 * ((b1 + N + 1) * Z) = 4500 * (b1 * Z) + 4500 * (N * Z) + 4500 * Z := by ring
  rw [n4]
  omega

end RangeLIS.PaperText.Cube
