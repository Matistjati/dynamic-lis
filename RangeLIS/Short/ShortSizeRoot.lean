import RangeLIS.Short.ShortSize
import RangeLIS.Short.ShortSizeQuery
import RangeLIS.Short.QueryMain

/-!
# Short proof, sizes 6: **the outermost program**

**Paper:** `lem:structure-time`, `lem:query`, `sec:limits`.

| here | says |
|---|---|
| `RootIn` | of a state of `rootOf A theAsker`: the period `D` and the events since the save; what the group shows (`viewIn`); the program for queries (`askerIn`), with what the group showed in the finished periods that are kept; and `Num` for these states of the group |
| `GroupRun` | a statement `Num` about the states of the outermost group, which holds in all epochs |
| **`root_sized_of`** | `RunSized` for `RootIn`, for any tower of groups with its contract, and `GroupRun`; `root_sized`: for the whole program |
| **`short_sized`** | the theorem for the whole curve with these sizes; `short_sized_root`: `Num := True`, so nothing is assumed of the insides of the group |

**Not covered with `Num := True`**: what the group stores inside and does not show (logs, clocks, height tree, calculations, helpers), and `rows` of the terms.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind (Truth rootPlace)
open RangeLIS.Curve.Above (aboveR)
open RangeLIS.Curve.Text (L)
open Query (theAsker viewIn askerIn rootT lifeOf)

/-- **What is said of the state of the outermost program.** -/
def RootIn (A : GMaker) (Num : ℕ → A.State → Prop) (N : Nums) (M : ℕ) (s : (rootOf A (theAsker A) N).State) : Prop :=
  let s : (A.State × Query.St A.State) × ℕ × ℕ := s
  (s.2.1 ≤ M ∧ s.2.2 ≤ M) ∧ (viewIn M (A.view s.1.1) ∧ Num M s.1.1) ∧ askerIn M (fun g => viewIn M (A.view g) ∧ Num M g) s.1.2

/-- A statement about the states of the groups of a tower. -/
abbrev GroupProp (T : ℕ → GMaker) := ∀ (N : Nums) (_n _M : ℕ), (T N.h).State → Prop

/-- It holds in all epochs, for each power that is large enough for the date. -/
def GroupRun (T : ℕ → GMaker) (Num : GroupProp T) : Prop := ∀ b h : ℕ, ∃ f : ℕ → ℕ, ∀ n S g : ℕ, 2 ≤ n → Sizes g h n S → ∀ W : Truth, W.Ok b → W.n = n → (∀ i, W.χ i < 2 ^ bits n) →
  ∀ e, e + S * aboveR n S ≤ W.es.length → ∀ m ≤ S * aboveR n S, ∀ y j p : ℕ, n + 2 ≤ y → e + m ≤ y ^ j → f j ≤ p → ∀ k ≤ (lifeOf S g h n e m W).cs.length, Num ⟨S, g, h⟩ n (y ^ p) ((lifeOf S g h n e m W).gplay (T h) k)

/-- Each event has at most three commands. -/
theorem rootCmds_len (es : List PaperText.Below.Ev) (D e : ℕ) : ∀ m, (rootCmds es D e m).length ≤ 3 * m
  | 0 => le_rfl
  | m + 1 => by
    have := rootCmds_len es D e m
    unfold rootCmds
    rw [List.length_append]
    split
    · unfold rootStep; split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
    · simp only [List.length_nil]; omega

section
variable {b n H K ω S g e m T : ℕ} {A : GMaker} {W : Truth}

theorem aboveR_le {n S : ℕ} (hn : 1 ≤ n) (S1 : 1 ≤ S) : aboveR n S ≤ n := by
  rw [aboveR_eq S1]
  refine Nat.div_le_of_le_mul ?_
  obtain ⟨q, hq⟩ : ∃ q, S ^ 2 = q + 1 := ⟨S ^ 2 - 1, (Nat.sub_add_cancel (Nat.pow_pos S1)).symm⟩
  have : q ≤ q * n := Nat.le_mul_of_pos_right _ hn
  rw [hq, Nat.succ_mul]; omega

/-- **What the outermost group shows.** -/
theorem group_shows (R : Query.Root b n H K ω S g e m T A W) {M : ℕ} (hM : 12 * n + 5 ≤ M) (hω : ω ≤ M) (hK : K * (2 * n + 1) ≤ M) : ∀ k ≤ (lifeOf S g H n e m W).cs.length, viewIn M (A.view ((lifeOf S g H n e m W).gplay A k)) := by
  intro k hk j τ h
  have V := R.G.view W _ R.life (fun D _ _ => R.cap D) k hk
  have en := R.en
  refine Query.term_in R.hW R.life.right.place ((V.term j).2.2 τ h) (by rw [en]; exact hM) hω ?_
  have mem : j ∈ (A.view ((lifeOf S g H n e m W).gplay A k)).all.val := (V.term j).2.1.2 (by rw [h]; simp)
  have sz := R.G.size W _ R.life (fun D _ _ => R.cap D) k hk
  have one := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun j => ((((A.view ((lifeOf S g H n e m W).gplay A k)).term j).val.map TermView.size).getD 0)) mem)
  simp only [h, Option.map_some, Option.getD_some] at one
  refine (one.trans sz).trans (le_trans (Nat.mul_le_mul_left _ ?_) hK)
  -- `n + m ≤ 2 n S`
  have S1 := R.S1
  have Sn := R.Sn
  have h1 : (lifeOf S g H n e m W).events k ≤ m := by
    unfold Life.events
    refine ((List.take_sublist _ _).countP_le).trans (le_of_eq ?_)
    exact rootCmds_events (by have := R.he; have := R.hm; omega)
  have h2 : aboveR n S ≤ n := aboveR_le (by have := R.two; omega) S1
  have h3 : ((lifeOf S g H n e m W).G.Z.length + (lifeOf S g H n e m W).events k) / S ≤ 2 * n := by
    refine Nat.div_le_of_le_mul ?_
    have a1 : (lifeOf S g H n e m W).G.Z.length ≤ n := R.len
    have a2 : m ≤ S * n := R.hm.trans (Nat.mul_le_mul_left _ h2)
    have a3 : n ≤ S * n := Nat.le_mul_of_pos_left _ S1
    calc _ ≤ S * n + S * n := by omega
      _ = _ := by ring
  have : (lifeOf S g H n e m W).G.N.S = S := rfl
  rw [this]; omega
end

/-! ### All runs -/

/-- The outermost programs over a tower of groups. -/
def towerOuter (T : ℕ → GMaker) (N : Nums) : Outer := rootOf (T N.h) (theAsker (T N.h)) N

/-- `RootIn` for them. -/
def towerLive (T : ℕ → GMaker) (Num : GroupProp T) : OuterProp (towerOuter T) := fun N n M s => RootIn (T N.h) (fun M => Num N n M) N M s

/-- The conclusion of `tower_ok` (`PlanInduct.lean`). -/
def TowerOk (T : ℕ → GMaker) : Prop := ∀ b : ℕ, ∃ a κ, ∀ n H h K, 2 ≤ n → h ≤ H → L n ^ (κ * (H + 1) + κ * (h + 1)) ≤ K → GroupClaims ⟨b, n, H⟩ (L n ^ a) K h (T h)

/-- The powers that are needed. -/
theorem powers {n y : ℕ} (hn : 2 ≤ n) (hy : n + 2 ≤ y) (i : ℕ) : 12 * n + 5 ≤ y ^ 3 ∧ 3 * (n * n) ≤ y ^ 3 ∧ L n ^ i ≤ y ^ (3 * i) ∧ L n ^ i * (2 * n + 1) ≤ y ^ (3 * i + 2) := by
  have y4 : 4 ≤ y := by omega
  have y2 : 4 * y ≤ y ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ y4
  have y3 : 4 * y ^ 2 ≤ y ^ 3 := by rw [pow_succ y 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ y4
  have n2 : n * n ≤ y ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have lb : L n ≤ y ^ 3 := by
    have h1 : L n ≤ 7 * DynLIS.CubeOuter.lg n := (L_bits n).trans_le (Curve.Rates.bits_le n)
    have h2 : DynLIS.CubeOuter.lg n ≤ n + 2 := by have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega); unfold DynLIS.CubeOuter.lg; omega
    omega
  have li : L n ^ i ≤ y ^ (3 * i) := by rw [pow_mul]; exact Nat.pow_le_pow_left lb i
  exact ⟨by omega, by omega, li, by rw [pow_add]; exact Nat.mul_le_mul li (by omega)⟩

/-- **The outermost program**: `RootIn` in all runs, for any tower of groups with its contract. -/
theorem root_sized_of {T : ℕ → GMaker} (h : TowerOk T) {Num : GroupProp T} (hNum : GroupRun T Num) : RunSized (towerOuter T) (towerLive T Num) := by
  intro b H
  obtain ⟨a, κ, tower⟩ := h b
  obtain ⟨p, under⟩ := Query.few_units a
  obtain ⟨f, hf⟩ := hNum b H
  obtain ⟨X, hX⟩ : ∃ X, X = κ * (H + 1) + κ * (H + 1) := ⟨_, rfl⟩
  refine ⟨fun j => f j + (3 * a + (3 * X + 5)), fun n S g hn z W hW en hχ k hk i hi y j e hy hd he => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = S * aboveR n S := ⟨_, rfl⟩
  rw [← hE] at hk hi hd ⊢
  rw [Nat.succ_mul] at hk
  have G := tower n H H (L n ^ X) hn le_rfl (by rw [hX])
  have R : Query.Root b n H (L n ^ X) (L n ^ a) S g (k * E) i (L n ^ p) (T H) W :=
    ⟨hn, Curve.Text.one_le_pow _ _, Curve.Text.one_le_pow _ _, G, z, hW, en, by rw [← hE]; exact hk, by rw [← hE]; exact hi, under n⟩
  have S1 := R.S1
  have Sn := R.Sn
  have y1 : 1 ≤ y := by omega
  have up : ∀ {i j : ℕ}, i ≤ j → y ^ i ≤ y ^ j := fun h => Nat.pow_le_pow_right y1 h
  have he' : f j + (3 * a + (3 * X + 5)) ≤ e := he
  obtain ⟨p1, p2, p3, -⟩ := powers hn hy a
  obtain ⟨-, -, -, p4⟩ := powers hn hy X
  obtain ⟨M, hM⟩ : ∃ M, M = y ^ e := ⟨_, rfl⟩
  have m1 : 12 * n + 5 ≤ M := by rw [hM]; exact p1.trans (up (by omega))
  have m2 : 3 * (n * n) ≤ M := by rw [hM]; exact p2.trans (up (by omega))
  have m3 : L n ^ a ≤ M := by rw [hM]; exact p3.trans (up (by omega))
  have m4 : L n ^ X * (2 * n + 1) ≤ M := by rw [hM]; exact p4.trans (up (by omega))
  have Rn := aboveR_le (n := n) (by omega) S1
  have En : E ≤ n * n := by rw [hE]; exact Nat.mul_le_mul Sn Rn
  have shows := group_shows R m1 m3 m4
  have num := hf n S g hn z W hW en hχ (k * E) (by rw [← hE]; exact hk) i (by rw [← hE]; exact hi) y j e hy hd (by omega)
  rw [← hM] at num ⊢
  have run := (run_eq (A := T H) (Q := theAsker _) (N := ⟨S, g, H⟩) (W := W) (E := E) (k := k) (m := i) (by omega) (periodOf g S n) (by rw [en]) i le_rfl).1
  have len : (lifeOf S g H n (k * E) i W).cs.length ≤ M := (rootCmds_len _ _ _ _).trans ((Nat.mul_le_mul_left 3 (hi.trans En)).trans m2)
  have root : (rootT W.n (lifeOf S g H n (k * E) i W).G.N.S).val ≤ M := by
    rw [en]
    have := (Query.rootT_ok S1 Sn).2.2.1.trans (Curve.Above.Q_le S1 Sn).2
    exact this.trans (by omega)
  have view : ∀ q ≤ (lifeOf S g H n (k * E) i W).cs.length, ∃ u D ω κ cφ cρ fin, ((T H).view ((lifeOf S g H n (k * E) i W).gplay (T H) q)).Good W (lifeOf S g H n (k * E) i W).G.I u D ω κ cφ cρ fin
      (Pairs (lifeOf S g H n (k * E) i W).G.I) (lifeOf S g H n (k * E) i W).G.src (lifeOf S g H n (k * E) i W).G.i₀ := fun q hq => ⟨_, _, _, _, _, _, _, G.view W _ R.life (fun D _ _ => R.cap D) q hq⟩
  have ask := (Query.asker_in hW R.life.right view (Num := fun s => viewIn M ((T H).view s) ∧ Num ⟨S, g, H⟩ n M s) (fun q hq => ⟨shows q hq, num q hq⟩) (by rw [en]; exact m1) root len _ le_rfl).2.2
  have D1 : periodOf g S n ≤ M := by
    have g2 : g ^ 2 ≤ S := (Nat.le_mul_of_pos_left _ (Curve.Sample.bins_pos n)).trans z.bins
    have : periodOf g S n = g ^ 2 * aboveR n S := by rw [aboveR_eq S1]; rfl
    rw [this]
    exact ((Nat.mul_le_mul (g2.trans Sn) Rn).trans (by omega)).trans m2
  have D2 : i % periodOf g S n ≤ M := (Nat.mod_le _ _).trans ((hi.trans En).trans ((by omega : n * n ≤ 3 * (n * n)).trans m2))
  show RootIn (T H) (fun M => Num ⟨S, g, H⟩ n M) ⟨S, g, H⟩ M ((rootOf (T H) (theAsker _) ⟨S, g, H⟩).run W E k i)
  rw [run]
  exact ⟨⟨D1, D2⟩, ⟨shows _ le_rfl, num _ le_rfl⟩, ask⟩

/-! ### The whole program -/

/-- `P` with the program of lem:query. -/
def Pieces.asked (P : Pieces) : Pieces := { P with query := theAsker }

theorem Pieces.Ok.asked {P : Pieces} (h : P.Ok) : P.asked.Ok := ⟨h.leaf, h.bottom, h.fixed, h.legKit, h.lowKit, h.cells, h.group, Query.query_ok⟩

/-- `RootIn` for the whole program. -/
def rootLive (P : Pieces) (Num : GroupProp P.asked.all.tower) : OuterProp P.asked.all.outer := towerLive P.asked.all.tower Num

theorem root_sized {P : Pieces} (h : P.Ok) {Num : GroupProp P.asked.all.tower} (hNum : GroupRun P.asked.all.tower Num) : RunSized P.asked.all.outer (rootLive P Num) := root_sized_of (tower_ok (Pieces.ok h.asked)) hNum

/-- **The whole curve with the sizes**, for each statement `Num` about the states of the outermost group. -/
theorem short_sized {P : Pieces} (h : P.Ok) {Num : GroupProp P.asked.all.tower} (hNum : GroupRun P.asked.all.tower Num) : CurveSized P.asked.all.outer (rootLive P Num) := short_sized_of h.asked (root_sized h hNum)

/-- Without a statement about the insides of the group. -/
theorem short_sized_root {P : Pieces} (h : P.Ok) : CurveSized P.asked.all.outer (rootLive P fun _ _ _ _ => True) := short_sized h fun _ _ => ⟨fun _ => 0, by intros; trivial⟩

end RangeLIS.Short
