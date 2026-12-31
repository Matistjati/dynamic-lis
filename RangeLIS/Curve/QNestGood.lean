import RangeLIS.Curve.QNest

/-!
# P6 with P5: `nestScreenGood`

**Paper:** `lem:row-screen`, `cor:row-long`, `lem:sources`.

(17), second row, for a layer or a starting tree of P5, from the services of its roles.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Low (scores)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open Steps

theorem _root_.RangeLIS.Curve.Net.PathGood.looser {ν : Type} {N : Net} {P : Finset PaperText.Below.Pt} {Note : Role → ℤ → ℤ → ν → Prop} {path : List (ℤ × ℤ) → Steps (List (List (Net.Visit ν) × ℤ))} {κ κ' ρ ρ' : ℕ} (h : N.PathGood P Note path κ ρ) (h1 : κ ≤ κ') (h2 : ρ ≤ ρ') : N.PathGood P Note path κ' ρ' :=
  fun L hL o => ⟨(h L hL o).1, (h L hL o).2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2)⟩

theorem _root_.RangeLIS.Curve.Net.AtGood.looser {N : Net} {f : ℤ → Steps (List Role)} {h κ κ' : ℕ} (g : N.AtGood f h κ) (h1 : κ ≤ κ') : N.AtGood f h κ' :=
  fun c => ⟨(g c).1, (g c).2.1, (g c).2.2.trans (Nat.mul_le_mul_right _ h1)⟩

/-- **(17), second row, for boxes, on the trees of P5.** -/
def nestScreenGood : {Q // NestScreenGood Q} := by
  obtain ⟨P₁, tr⟩ := traceGood
  obtain ⟨Q, hQ⟩ : Cheap fun n _ => P₁.unit n 0 + 3000 * lg n ^ 2 + 20 * lg n := by cheap
  refine ⟨Q, fun ν _ W es T Note PG PR old log raw κ φ X n b h f m F N w y lo hi hF hW hN hB hid hlh hT hS hb hh hf hold hlog hsize => ?_⟩
  intro S P R hraw a D U Y ρ
  obtain ⟨F1, m1, X1⟩ := hF
  have hW0 := Field.at_good (es := es) hW false
  -- the price
  have l1 := lg_one_le n
  obtain ⟨u, hu⟩ : ∃ u, u = Q.unit n 0 := ⟨_, rfl⟩
  have eU : U = u * (κ + 1) := by rw [hu]; show Q.unit n κ = _; unfold Price.unit; ring
  have qn : P₁.unit n 0 + 3000 * lg n ^ 2 + 20 * lg n ≤ Q.unit n 0 := hQ n 0
  rw [← hu] at qn
  have u1 : P₁.unit n 0 ≤ u := by omega
  have u2 : 3000 * lg n ^ 2 ≤ u := by omega
  have u3 : 20 * lg n ≤ u := by omega
  have uU : u ≤ U := eU ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos κ)
  have lv : 1 ≤ levels n m := levels_pos n m
  have Yφ : levels n m * (φ + 1) ≤ Y := Nat.le_mul_of_pos_right _ X1
  have Yl : levels n m ≤ Y := (Nat.le_mul_of_pos_right _ (Nat.succ_pos φ)).trans Yφ
  have YX : X ≤ Y := Nat.le_mul_of_pos_left _ (Nat.mul_pos lv (Nat.succ_pos φ))
  -- the flat view
  have flat : S.Good m (N.width + m * F) := netGood W m F N w y lo hi hW0 hN hB hid
  have sl := hN.slots
  have aD : a ≤ D := by
    show log.val.length ≤ (W.es ++ es).countP _
    rw [hlog.1, slots_length, List.countP_append]; exact Nat.le_add_left _ _
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = κ + 4 * (lg n + 2) := ⟨_, rfl⟩
  have hκU : κ' + 1 ≤ U := by
    rw [eU, hκ']
    calc κ + 4 * (lg n + 2) + 1 ≤ 20 * lg n * (κ + 1) := by
          have : κ ≤ lg n * κ := Nat.le_mul_of_pos_left _ l1
          have : 20 * lg n * (κ + 1) = 20 * (lg n * κ) + 20 * lg n := by ring
          omega
      _ ≤ _ := Nat.mul_le_mul_right _ u3
  obtain ⟨B, hBd⟩ : ∃ B, B = 1 + N.width + m * F := ⟨_, rfl⟩
  obtain ⟨κp, hκp⟩ : ∃ κp, κp = P₁.unit n 0 * levels n m * ((κ + 1) * (φ + 1) * B) := ⟨_, rfl⟩
  obtain ⟨ρp, hρp⟩ : ∃ ρp, ρp = P₁.unit n 0 * levels n m * ((κ + 1) * (φ + 1) * (B * (D + 1)) + N.allow PG) := ⟨_, rfl⟩
  have path : ∀ s, S.PathGood (P s) (Note s) (N.tracesT (T s) old b h) κp ρp := fun s => by
    have := tr ν (W.at_ es s) (T s) (Note s) PG old κ φ n b h m F N w y lo hi F1 (Field.at_good hW s) (ok_same (W.at_same es s).1 hN) hB ((hT s).at_ s) (hS s) (by cases s <;> exact hb.1) hb.2 (by cases s <;> exact hh.1) hh.2 (by cases s <;> exact hold)
    have e : N.net (W.at_ es s) y lo hi = S := by cases s <;> rfl
    rw [e] at this
    refine this.looser (by rw [hκp, hBd]) ?_
    rw [hρp, hBd]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Field.count_at s w y)))) _)
  have masks := Net.netMasks S m (N.width + m * F) W.now es flat (hW0.run.one hW0.one) (okRun_append.1 (show OkRun W.P (W.es ++ es) from hW.run)).2
  obtain ⟨K, hK⟩ : ∃ K, K = es.countP fun e => decide (Ev.InBox (S.v S.n₁).1 S.z S.d S.e e) := ⟨_, rfl⟩
  rw [← hK] at masks
  have now : (fun s : Bool => S.last (if s then runEv W.now es else W.now)) = fun s => S.last (P s) := by
    funext s; cases s
    · rfl
    · show S.last (runEv W.now es) = S.last (W.later es).now
      rw [Field.now_later]
  rw [now] at masks
  have Ka : K ≤ a := by
    show K ≤ log.val.length
    rw [hlog.1, slots_length, hK]
    refine List.countP_mono_left fun e _ q => ?_
    rw [decide_eq_true_eq] at q ⊢
    exact ⟨lt_of_le_of_lt (sl hi hlh le_rfl).1 q.1, q.2⟩
  have big : (2 : ℤ) ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have lab := hW0.labels hi hlh le_rfl
  have le' : W.d ≤ W.e := lab.1.trans lab.2
  have setting : Net.NetSetting S P Note (nestTools T old log raw b h f N) m (N.width + m * F) κ' κp ((κ + 1) * X) ρp K n h (h + 1) (fun r => X * W.own es r) fun r => (κ + 1) * (X * (W.own es r + 1) + PR r) :=
    { net := flat
      one := fun s => (Field.at_good hW s).run.one (Field.at_good hW s).one
      path := path
      low := fun i h1 h2 => ⟨((hT false).low i h1 h2).1, ((hT false).low i h1 h2).2.trans (by omega)⟩
      at_ := (atGood W m f N w y lo hi n F hW0 hN hB hid hf.1 hf.2.1 hf.2.2).looser (by omega)
      log := ⟨hlog.2.trans (Nat.mul_le_mul_right _ (by omega)), fun c z h1 h2 h3 h4 hn => slots_quiet (w := w) (y := y) (lt_of_le_of_lt (sl hi hlh le_rfl).1 h1) h2 h3 h4 (hlog.1 ▸ hn)⟩
      raw := hraw
      masks := masks
      size := hsize
      names := ⟨by have := hh.1; show hi - lo + 1 ≤ (2 : ℤ) ^ h; omega, by have := hh.2; omega⟩
      axes := ⟨by have := hh.1; show 2 * (hi - lo) + 2 * (W.e - W.d) + 1 ≤ (2 : ℤ) ^ (h + 1); omega, by have := hh.2; omega⟩ }
  have G := Net.net_screen_good ν S P Note _ m (N.width + m * F) κ' κp ((κ + 1) * X) ρp K n h (h + 1) _ _ hlh setting
  -- the numbers
  have rx : ∀ r ∈ R, w ≤ r.x ∧ r.y ≤ y := fun r hr => ⟨(hN.role r (Net.mem_touched.1 hr).1).1.1, (hN.role r (Net.mem_touched.1 hr).1).1.2.2⟩
  have cnt := Net.touchedCount S m _ log.val flat
  have own : (R.map fun r => W.own es r) = R.map fun r => log.val.countP fun c => decide (r.Holds c) :=
    List.map_congr_left fun r hr => by rw [hlog.1]; exact (slots_own (rx r hr).1 (rx r hr).2).symm
  have price := Net.netPrice U Y m B D a K (N.width + m * F) κ' κp ((κ + 1) * X) ρp (Y * N.allow PG) R (fun r => X * W.own es r) (fun r => (κ + 1) * (X * (W.own es r + 1) + PR r)) (fun r => W.own es r) PR
    (by omega) (by omega) m1 aD Ka (by omega) hκU
    (by
      calc (κ + 1) * X + 1 ≤ 20 * lg n * ((κ + 1) * X) := by
            have : 1 ≤ (κ + 1) * X := Nat.mul_pos (Nat.succ_pos κ) X1
            have : (κ + 1) * X ≤ lg n * ((κ + 1) * X) := Nat.le_mul_of_pos_left _ l1
            have : 20 * lg n * ((κ + 1) * X) = 20 * (lg n * ((κ + 1) * X)) := by ring
            omega
        _ ≤ u * ((κ + 1) * Y) := Nat.mul_le_mul u3 (Nat.mul_le_mul_left _ YX)
        _ = U * Y := by rw [eU]; ring)
    (by
      calc κp = P₁.unit n 0 * (κ + 1) * (levels n m * (φ + 1) * B) := by rw [hκp]; ring
        _ ≤ U * (Y * B) := by rw [eU]; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ u1) (Nat.mul_le_mul_right _ Yφ))
    (by
      calc ρp = P₁.unit n 0 * (κ + 1) * (levels n m * (φ + 1) * (B * (D + 1))) + P₁.unit n 0 * (levels n m * N.allow PG) := by rw [hρp]; ring
        _ ≤ U * (Y * (B * (D + 1))) + U * (Y * N.allow PG) := Nat.add_le_add (by rw [eU]; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ u1) (Nat.mul_le_mul_right _ Yφ)) (Nat.mul_le_mul (u1.trans uU) (Nat.mul_le_mul_right _ Yl))
        _ = _ := by ring)
    cnt.1 (by rw [own]; exact cnt.2)
    fun r _ => ⟨Nat.mul_le_mul_right _ YX, Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (by omega)).trans eU.ge) (Nat.add_le_add_right (Nat.mul_le_mul_right _ YX) _)⟩
  have unit : (⟨3000, 2⟩ : Price).unit n 0 = 3000 * lg n ^ 2 := by unfold Price.unit; ring
  have vU : (⟨3000, 2⟩ : Price).unit n 0 ≤ U := by rw [unit]; exact u2.trans uU
  obtain ⟨p1, p2⟩ := price
  rw [hBd] at p2
  exact ⟨aD, G.1.looser vU p1 ((Nat.mul_le_mul_right _ vU).trans p2), G.2.looser vU p1 ((Nat.mul_le_mul_right _ vU).trans p2)⟩

end RangeLIS.Curve.Pass
