module

public import RangeLIS.CubeOuter.CalmBuild
public import RangeLIS.CubeOuter.CalmSearch
public import RangeLIS.CubeOuter.CalmTableGood

/-!
# A block, `BlockCalm`

`blockCalm`: if the cutter, the layers, the short windows and the table meet their contracts (`KitGood`), then `blockOps` meets `BlockCalm` for the
invariant `blockInv`. The four clauses are `build_spec`, `other_points` (points outside the strip do not matter), `probe_spec` and `external_spec`;
here their steps are bounded by one price. `calmGood` is the same with the table of `CalmTable.lean`.

**Hypotheses:** `StripStmt`, `HitStmt`, `LoadStmt`, `PivotStmt` of `Cut*.lean`; `CutterGood`, `LongGood`, `PivotReads`, `ShortPartGood`. The price
depends on the prices of these contracts only. The statements of `Column*.lean` are used as theorems. The operation `event` is arbitrary.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

namespace O5

variable {β π τ : Type} {M R : ℕ} {K : Kit β π τ M R} {half : π → ℕ → ℤ → Run ℤ} {long : π → Sit → Prop} {short : τ → Sit → Prop}
  {table : β → List (Room π τ) → Prop} {PC PL PV PS PT : Price} {T c n κ age : ℕ} {l r : ℤ} {ω : Tape (Shared.Scale M) R}
  {Y X X' : Grid} {V : Finset ℤ} {D : ℤ → ℤ}

/-! ### Points outside the strip -/

/-- The list of the points of a window is determined by the set of the points of the strip. -/
theorem same_pts (hX : Sorted X) (hX' : Sorted X') (h : ∀ z, l < z.1 → z.1 ≤ r → (z ∈ X' ↔ z ∈ X)) (w : Win) : w.pts X' l r = w.pts X l r := by
  have nd : ∀ {Z : Grid}, Sorted Z → Z.Nodup := fun h => h.imp fun h e => h.ne (congrArg Prod.fst e)
  refine List.Perm.eq_of_pairwise (le := fun p q => p.1 < q.1) (fun a b _ _ h h' => absurd h h'.not_gt) (hX'.filter _) (hX.filter _) ?_
  refine (List.perm_ext_iff_of_nodup ((nd hX').filter _) ((nd hX).filter _)).2 fun z => ?_
  refine pts_iff.trans (Iff.trans ?_ pts_iff.symm)
  exact ⟨fun ⟨a, b, c⟩ => ⟨(h z b.1 b.2).1 a, b, c⟩, fun ⟨a, b, c⟩ => ⟨(h z b.1 b.2).2 a, b, c⟩⟩

theorem other_points (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) {s : β}
    (hs : blockInv table long short T c l r ω s Y V D X age) (hX' : Sorted X') (h : ∀ z, l < z.1 → z.1 ≤ r → (z ∈ X' ↔ z ∈ X)) :
    blockInv table long short T c l r ω s Y V D X' age := by
  obtain ⟨rs, ht, hr⟩ := hs
  obtain ⟨⟨hY, hX, hD, v1, v2⟩, hn, hw, hρ⟩ := rooms_iff.1 hr
  refine ⟨rs, ht, rooms_iff.2 ⟨⟨hY, hX', hD, fun z hz a b => v1 z ((h z a b).1 hz) a b, v2⟩, hn, hw, fun ρ m => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := hρ ρ m
  refine ⟨fun h0 => ?_, h2, fun q s hs => ?_⟩
  · obtain ⟨s, hs, a, ha, g⟩ := h1 h0
    exact ⟨s, hs, a, ha, ((hK.shortOk hT).2 s _ 0 g).1 X' hX' (same_pts hX hX' h ρ.win)⟩
  · obtain ⟨ps, hl, a, ha, g⟩ := h3 q s hs
    exact ⟨ps, hl, a, ha, ((hK.longOk.1 hT).2 s _ 0 g).1 X' hX' (same_pts hX hX' h ρ.win)⟩

/-! ### Steps -/

/-- A probe, without the factor for the repetitions. -/
def probeUnit (PL PV PS PT : Price) (n κ : ℕ) : ℕ := κ + PT.unit n 0 + (PS.unit n κ + PL.unit n κ + PV.unit n 0 + 4) * (3 * lg n) + 1

/-- A change of the profile, without that factor. -/
def shiftUnit (PL PS PT : Price) (n κ : ℕ) : ℕ := 2 * (PT.unit n 0 + (PL.unit n κ + PS.unit n κ + PT.unit n 0 + 3) * (3 * lg n) + 1)

theorem probeCost_le (hMn : M ≤ n) : probeCost PL PV PS PT M R n κ ≤ probeUnit PL PV PS PT n κ * (R + 1) := by
  have h1 := K3.unit_mono_left PT 0 hMn
  have h2 := K3.lg_mono hMn
  unfold probeCost probeUnit
  generalize PS.unit n κ = a
  generalize PL.unit n κ = b
  generalize PV.unit n 0 = e
  generalize PT.unit n 0 = t at *
  calc κ + PT.unit M 0 + 3 * lg M * (a + R * (b + e + 1) + 3) + 1 ≤ κ + t + 3 * lg n * (a + R * (b + e + 1) + 3) + 1 := by gcongr
    _ ≤ κ + t + 3 * lg n * ((a + b + e + 4) * (R + 1)) + 1 := by gcongr; nlinarith [Nat.zero_le (R * a), Nat.zero_le R]
    _ ≤ _ := by nlinarith [Nat.zero_le (R * κ), Nat.zero_le (R * t)]

theorem shiftCost_le (hMn : M ≤ n) : shiftCost PL PS PT M R n κ ≤ shiftUnit PL PS PT n κ * (R + 1) := by
  have h1 := K3.unit_mono_left PT 0 hMn
  have h2 := K3.lg_mono hMn
  unfold shiftCost shiftUnit
  generalize PS.unit n κ = a
  generalize PL.unit n κ = b
  generalize PT.unit n 0 = t at *
  calc 2 * (PT.unit M 0 + 3 * lg M * ((b + 1) * R + 1 + a + PT.unit M 0 + 1) + 1)
      ≤ 2 * (t + 3 * lg n * ((b + 1) * R + 1 + a + t + 1) + 1) := by gcongr
    _ ≤ 2 * (t + 3 * lg n * ((b + a + t + 3) * (R + 1)) + 1) := by gcongr; nlinarith [Nat.zero_le (R * a), Nat.zero_le (R * t)]
    _ ≤ _ := by nlinarith [Nat.zero_le (R * t)]

theorem externalCost_le (hMn : M ≤ n) : externalCost PL PV PS PT M R n κ ≤
    (3 + shiftUnit PL PS PT n κ + 2 * (probeUnit PL PV PS PT n κ + 1)) * (κ + 1) * (R + 1) := by
  have h1 := probeCost_le (PL := PL) (PV := PV) (PS := PS) (PT := PT) (R := R) (κ := κ) hMn
  have h2 := shiftCost_le (PL := PL) (PS := PS) (PT := PT) (R := R) (κ := κ) hMn
  unfold externalCost searchCost
  generalize probeUnit PL PV PS PT n κ = p at *
  generalize shiftUnit PL PS PT n κ = s at *
  calc 1 + 2 * κ + shiftCost PL PS PT M R n κ + 2 * (κ * (probeCost PL PV PS PT M R n κ + 1))
      ≤ 1 + 2 * κ + s * (R + 1) + 2 * (κ * (p * (R + 1) + 1)) := by gcongr
    _ ≤ (1 + 2 * κ) * (R + 1) + s * (R + 1) + 2 * (κ * (p * (R + 1) + 1 * (R + 1))) := by gcongr <;> nlinarith [Nat.zero_le (R * κ), Nat.zero_le R]
    _ = (1 + 2 * κ + s + 2 * (p + 1) * κ) * (R + 1) := by ring
    _ ≤ _ := by gcongr; nlinarith [Nat.zero_le (s * κ), Nat.zero_le p]

/-- One price for the three programs. -/
def calm_price (PC PL PV PS PT : Price) : {P : Price // ∀ n κ, buildCost PC PL PS PT n κ ≤ P.unit n κ ∧ probeUnit PL PV PS PT n κ ≤ P.unit n κ ∧
    3 + shiftUnit PL PS PT n κ + 2 * (probeUnit PL PV PS PT n κ + 1) ≤ P.unit n κ} := by
  have h1 : K3.Cheap (buildCost PC PL PS PT) := by unfold buildCost roomCost; cheap
  have h2 : K3.Cheap (probeUnit PL PV PS PT) := by unfold probeUnit; cheap
  have h3 : K3.Cheap (shiftUnit PL PS PT) := by unfold shiftUnit; cheap
  obtain ⟨P, hP⟩ := (h1.add h2).add (((K3.Cheap.const 3).add h3).add ((K3.Cheap.const 2).mul' (h2.add (K3.Cheap.const 1))))
  refine ⟨P, fun n κ => ?_⟩
  have := hP n κ
  beta_reduce at this
  omega

end O5

open O5

/-- **A block, for every table.** -/
def blockCalm (strip : StripStmt) (load : LoadStmt) (piv : PivotStmt) (PC PL PV PS PT : Price) :
    {P : Price // ∀ {β π τ : Type} {M R : ℕ} (K : Kit β π τ M R) (half : π → ℕ → ℤ → Run ℤ) (long : π → Sit → Prop) (short : τ → Sit → Prop)
      (table : β → List (Room π τ) → Prop) (event : β → Finder → (ℤ → Run ℤ) → Point → Bool → Run (β × Option Jump)) (T c n : ℕ) (l r : ℤ),
      KitGood K half long short table PC PL PV PS PT T n l r → BlockCalm (blockOps K T c event) (blockInv table long short T c l r) P T c n l r} := by
  obtain ⟨P, hP⟩ := calm_price PC PL PV PS PT
  refine ⟨P, ?_⟩
  intro β π τ M R K half long short table event T c n l r hK hT hTM hMn lr hM ω κ
  obtain ⟨p1, p2, p3⟩ := hP n κ
  refine ⟨fun Y D d hY hs hD hd => ?_, fun s Y V D X age hs => ⟨fun X' hX' h => other_points hK hT hs hX' h, fun d j hd cov => ?_, ?_⟩⟩
  · obtain ⟨a, b⟩ := build_spec (c := c) (ω := ω) strip piv load hK hT hTM hMn lr hM hY hs hD hd
    exact ⟨a, b.trans (by gcongr)⟩
  · obtain ⟨a, b⟩ := probe_spec hK hT hTM lr hM hs hd j
    exact ⟨(b cov).1, (b cov).2, a.trans ((probeCost_le hMn).trans (Nat.mul_le_mul_right _ p2))⟩
  · intro D' hi I S find dhi dnew hm h1 h2 hS hf cov
    obtain ⟨a, b, e⟩ := external_spec hK hT hTM lr hM hs hm h1 h2 hS hf cov
    exact ⟨a, b.trans ((externalCost_le hMn).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ p3))), e⟩

/-- **A block, with the table of `CalmTable.lean`.** -/
def calmGood (strip : StripStmt) (hit : HitStmt) (load : LoadStmt) (piv : PivotStmt) (PC PL PV PS : Price) :
    {P : Price // ∀ {π τ : Type} {M R : ℕ} (cut : Cutter M R) (O : PartOps π (Array (Option Jump)) (Option (Found × ℕ × ℤ)))
      (pivot : π → ℕ → Run Point) (S : PartOps τ (List Band) Found) (half : π → ℕ → ℤ → Run ℤ) (long : π → Sit → Prop) (short : τ → Sit → Prop)
      (event : O5.Table π τ → Finder → (ℤ → Run ℤ) → Point → Bool → Run (O5.Table π τ × Option Jump)) (T c n : ℕ) (l r : ℤ),
      CutterGood cut PC → LongGood O half long PL T n l r → PivotReads pivot long PV n → ShortPartGood S short PS T n l r →
      BlockCalm (blockOps ⟨cut, O, pivot, S, tableOps M π τ⟩ T c event) (blockInv (tabInv M) long short T c l r) P T c n l r} := by
  obtain ⟨PT, hPT⟩ := tableGood hit load
  obtain ⟨P, hP⟩ := blockCalm strip load piv PC PL PV PS PT
  exact ⟨P, fun {π τ M R} cut O pivot S half long short event T c n l r h1 h2 h3 h4 =>
    hP _ half long short (tabInv M) event T c n l r ⟨h1, h2, h3, h4, hPT π τ T M l r⟩⟩

end DynLIS.CubeOuter
