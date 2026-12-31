import RangeLIS.Curve.QNetBox
import RangeLIS.Curve.SRawGood
import RangeLIS.Curve.TLists

/-!
# P6, physical sources: the lists of the program

**Paper:** `lem:row-screen`, `cor:row-long`.

`touched_spec`: the touched roles, sorted by identifier.  `splits_spec`: at most two boxes for each role.  `pass_spec`: marks.  `seek_spec`: the number of a role.  `keep_spec`: the touched part of a path.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open Steps
open DynLIS.CubeOuter (Price lg)

variable {ν : Type}

/-! ### The touched roles -/

theorem touchedCount : TouchedCount := by
  intro N h m log hN
  have key : ((N.touched log).map fun r => log.countP fun c => decide (r.Holds c)).sum ≤ h * log.length := by
    have swap : ∀ L : List ℤ, ((N.touched log).map fun r => L.countP fun c => decide (r.Holds c)).sum = (L.map fun c => (N.touched log).countP fun r => decide (r.Holds c)).sum := by
      intro L
      generalize N.touched log = T
      induction T with
      | nil => simp
      | cons r T ih =>
        rw [List.map_cons, List.sum_cons, ih]
        clear ih
        induction L with
        | nil => rfl
        | cons c L ih => simp only [List.countP_cons, List.map_cons, List.sum_cons] at ih ⊢; omega
    rw [swap, Nat.mul_comm]
    refine (List.sum_le_card_nsmul _ h fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact (List.Sublist.countP_le List.filter_sublist).trans (hN.few c)
  refine ⟨le_trans ?_ key, key⟩
  have : ∀ T : List Role, (∀ r ∈ T, r ∈ N.touched log) → T.length ≤ (T.map fun r => log.countP fun c => decide (r.Holds c)).sum := by
    intro T
    induction T with
    | nil => intro _; exact le_rfl
    | cons r T ih =>
      intro hT
      have h1 := ih fun r' h' => hT r' (List.mem_cons_of_mem _ h')
      obtain ⟨-, c, hc, ho⟩ := mem_touched.1 (hT r List.mem_cons_self)
      have : 0 < log.countP fun c => decide (r.Holds c) := List.countP_pos_iff.2 ⟨c, hc, by simpa using ho⟩
      rw [List.map_cons, List.sum_cons, List.length_cons]; omega
  exact this _ fun _ h => h

theorem uniq_sorted {α : Type} (key : α → ℕ) (L : List α) : (uniqT key L).val.Pairwise fun a b => key a < key b := by
  set le : α → α → Bool := fun a b => decide (key a ≤ key b) with hle
  have hv : (uniqT key L).val = (onceT key (msort le L.length L).1).val := by simp [uniqT, hle]
  have hs : (msort le L.length L).1.Pairwise (fun a b => key a ≤ key b) := by
    have := KP.msort_pairwise le (fun a b c => by simp only [hle, decide_eq_true_eq]; omega) (fun a b => by simp only [hle, Bool.or_eq_true, decide_eq_true_eq]; omega) L.length L le_rfl
    simpa [hle] using this
  rw [hv]; exact (onceT_spec key _ hs).2.2.1

variable {N : Net} {h m κ n : ℕ} {W : Tools ν}

theorem role_eq (hN : N.Good h m) {r r' : Role} (h1 : r ∈ N.roles) (h2 : r' ∈ N.roles) (e : r.id = r'.id) : r = r' :=
  List.inj_on_of_nodup_map hN.ids h1 h2 e

theorem touched_spec (hN : N.Good h m) (hA : N.AtGood W.at_ h κ) (hL : W.log.cost ≤ κ * (W.log.val.length + 1)) (hn : h * W.log.val.length ≤ n) :
    ((touchedT W).val.Perm (N.touched W.log.val) ∧ (touchedT W).val.Pairwise fun r r' => r.id < r'.id) ∧ (touchedT W).cost ≤ 20 * lg n * ((κ + 1) * ((h + 1) * (W.log.val.length + 1))) := by
  generalize hl : W.log.val = L at *
  have lenA : ∀ c, (W.at_ c).val.length ≤ h := fun c => by
    obtain ⟨a1, a2, -⟩ := hA c
    refine le_trans ?_ (hN.few c)
    rw [List.countP_eq_length_filter]
    exact (a1.subperm fun r hr => List.mem_filter.2 ⟨((a2 r).1 hr).1, by simpa using ((a2 r).1 hr).2⟩).length_le
  obtain ⟨A, hAe⟩ : ∃ A, A = L.flatMap fun c => (W.at_ c).val := ⟨_, rfl⟩
  have lA : A.length ≤ h * L.length := by
    rw [hAe, List.length_flatMap, Nat.mul_comm]
    refine (List.sum_le_card_nsmul _ h fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact lenA c
  have ev : (touchedT W).val = (uniqT Role.id A).val := by simp [touchedT, bindT_val, hl, hAe]
  have ec : (touchedT W).cost = W.log.cost + ((bindT W.at_ L).cost + (uniqT Role.id A).cost) := by simp [touchedT, bindT_val, hl, hAe]
  obtain ⟨u1, u2, u3, u4, u5⟩ := uniqT_spec Role.id A (n := n) (lA.trans hn)
  have mA : ∀ r, r ∈ A ↔ r ∈ N.touched L := fun r => by
    rw [hAe, List.mem_flatMap, mem_touched]
    constructor
    · rintro ⟨c, hc, hr⟩; have := ((hA c).2.1 r).1 hr; exact ⟨this.1, c, hc, this.2⟩
    · rintro ⟨h1, c, hc, h2⟩; exact ⟨c, hc, ((hA c).2.1 r).2 ⟨h1, h2⟩⟩
  have nd : (N.touched L).Nodup := (List.Nodup.of_map _ hN.ids).filter _
  refine ⟨⟨?_, ev ▸ uniq_sorted Role.id A⟩, ?_⟩
  · rw [ev]
    refine (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ u3) nd).2 fun r => ⟨fun hr => (mA r).1 (u1 r hr), fun hr => ?_⟩
    obtain ⟨r', h1, h2⟩ := u2 r ((mA r).2 hr)
    rwa [← role_eq hN (mem_touched.1 ((mA r').1 (u1 r' h1))).1 (mem_touched.1 hr).1 h2]
  · have hz := lg_one_le n
    have c1 : (bindT W.at_ L).cost ≤ L.length * (κ * (h + 1) + h + 2) + 1 := by
      rw [bindT_cost]
      refine Nat.add_le_add_right ((List.sum_le_card_nsmul _ (κ * (h + 1) + h + 2) fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])) 1
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      have := (hA c).2.2; have := lenA c; omega
    obtain ⟨X, hX⟩ : ∃ X, X = (κ + 1) * ((h + 1) * (L.length + 1)) := ⟨_, rfl⟩
    have b1 : κ * (L.length + 1) ≤ X := hX ▸ Nat.mul_le_mul (Nat.le_succ κ) (Nat.le_mul_of_pos_left _ (Nat.succ_pos h))
    have b2 : L.length * (κ * (h + 1) + h + 2) + 1 ≤ 2 * X := by rw [hX]; nlinarith [Nat.zero_le (κ * h * L.length), Nat.zero_le (κ * h), Nat.zero_le (κ * L.length), Nat.zero_le (h * L.length)]
    have b3 : A.length + 1 ≤ X := by
      have : (h + 1) * (L.length + 1) ≤ X := hX ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos κ)
      have : (h + 1) * (L.length + 1) = h * L.length + h + L.length + 1 := by ring
      omega
    have b4 : 16 * lg n * (A.length + 1) ≤ 16 * (lg n * X) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b3)
    have b5 : X ≤ lg n * X := Nat.le_mul_of_pos_left _ hz
    rw [ec, ← hX, Nat.mul_assoc]
    omega

/-! ### The boxes that a role cuts -/

/-- The names of two neighbouring boxes are ordered, and every box has a name. -/
structure Rows (L : List Box) : Prop where
  real : ∀ b ∈ L, b.r₁ ≤ b.r₂
  next : L.Pairwise fun b b' => b.r₂ ≤ b'.r₁

theorem cut_spec {L : List Box} (hL : Rows L) (y : ℤ) :
    (cutT L.toArray y).val.length ≤ 1 ∧ (∀ (i : ℕ) (hi : i < L.length), i ∉ (cutT L.toArray y).val → ¬ (L[i].r₁ < y ∧ y ≤ L[i].r₂)) ∧ (cutT L.toArray y).cost ≤ 2 * Nat.log 2 (L.length + 1) + 5 := by
  obtain ⟨a1, a2, a3⟩ := firstA_spec (L := L) (p := fun b => decide (y ≤ b.r₂)) (hL.next.imp_of_mem fun {b b'} _ hb' h => by
    have := hL.real b' hb'; simp only [decide_eq_true_eq]; omega)
  have ev : (cutT L.toArray y).val = if (L[(firstA L.toArray fun b => decide (y ≤ b.r₂)).val]?).any fun b => decide (b.r₁ < y) then [(firstA L.toArray fun b => decide (y ≤ b.r₂)).val] else [] := by
    simp [cutT]
  have ec : (cutT L.toArray y).cost = (firstA L.toArray fun b => decide (y ≤ b.r₂)).cost + 1 := by simp [cutT]
  generalize firstA L.toArray (fun b => decide (y ≤ b.r₂)) = F at *
  refine ⟨by rw [ev]; split_ifs <;> simp, fun i hi hn ⟨h1, h2⟩ => hn ?_, by rw [ec]; omega⟩
  have g1 := (a2 i hi).1 (by simpa using h2)
  have e : F.val = i := by
    rcases g1.eq_or_lt with e | q
    · exact e
    · exfalso
      have hF : F.val < L.length := by omega
      have g2 := (a2 F.val hF).2 le_rfl
      have := List.pairwise_iff_getElem.1 hL.next F.val i hF hi q
      simp only [decide_eq_true_eq] at g2
      omega
  rw [ev, e, List.getElem?_eq_getElem hi]
  simp [h1]

/-- "This costs at most two boxes per role by contiguity." -/
theorem splits_spec {L : List Box} (hL : Rows L) (r : Role) :
    (splitsT L.toArray r).val.length ≤ 2 ∧ (∀ (k : ℕ) (hk : k < L.length), k ∉ (splitsT L.toArray r).val → ∀ i, L[k].r₁ ≤ i → i ≤ L[k].r₂ → ((r.p ≤ i ∧ i ≤ r.q) ↔ (r.p ≤ L[k].r₁ ∧ L[k].r₁ ≤ r.q))) ∧
      (splitsT L.toArray r).cost ≤ 4 * Nat.log 2 (L.length + 1) + 12 := by
  obtain ⟨a1, a2, a3⟩ := cut_spec hL r.p
  obtain ⟨b1, b2, b3⟩ := cut_spec hL (r.q + 1)
  simp only [splitsT, val_bind, cost_bind, val_appendL, cost_appendL, List.length_append, List.mem_append, not_or]
  refine ⟨by omega, fun k hk hn i h1 h2 => ?_, by omega⟩
  have := a2 k hk hn.1
  have := b2 k hk hn.2
  constructor <;> intro g <;> constructor <;> omega

/-! ### Marks -/

theorem pass_spec {α : Type} (F : List ℕ) (L : List α) : (passT F L).val = (List.range' 0 L.length).map (fun i => if i ∈ F then false else true) ∧ (passT F L).cost = F.length + 4 * L.length + 5 := by
  simp only [passT, val_bind, val_toArrayL, val_mapL, cost_bind, cost_toArrayL, cost_mapL, List.length_map, val_lenL, cost_lenL]
  obtain ⟨-, b, c⟩ := markT_spec F (L.map fun _ => true).toArray
  obtain ⟨d, h⟩ := listT_spec (markT F (L.map fun _ => true).toArray).val L.length 0
  rw [d, h, c]
  refine ⟨List.map_congr_left fun i hi => ?_, by omega⟩
  have hi' : i < L.length := by have := List.mem_range'_1.1 hi; omega
  rw [b i (by simpa using hi')]
  have : (L.map fun _ => true).toArray.getD i true = true := by
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
  rw [this]

/-! ### The number of a role -/

theorem seek_spec {T : List Role} (hT : T.Pairwise fun r r' => r.id < r'.id) (k : ℕ) :
    (∀ i, (seekT T.toArray k).val = some i ↔ ∃ h : i < T.length, T[i].id = k) ∧ (seekT T.toArray k).cost ≤ 2 * Nat.log 2 (T.length + 1) + 5 := by
  obtain ⟨a1, a2, a3⟩ := firstA_spec (L := T) (p := fun r => decide (k ≤ r.id)) (hT.imp fun h => by simp only [decide_eq_true_eq]; omega)
  have ev : (seekT T.toArray k).val = if (T[(firstA T.toArray fun r => decide (k ≤ r.id)).val]?).any fun r => decide (r.id = k) then some (firstA T.toArray fun r => decide (k ≤ r.id)).val else none := by
    simp [seekT]
  have ec : (seekT T.toArray k).cost = (firstA T.toArray fun r => decide (k ≤ r.id)).cost + 1 := by simp [seekT]
  generalize firstA T.toArray (fun r => decide (k ≤ r.id)) = F at *
  refine ⟨fun i => ?_, by rw [ec]; omega⟩
  rw [ev]
  constructor
  · intro h
    split_ifs at h with q
    obtain rfl : F.val = i := by simpa using h
    obtain ⟨r, h1, h2⟩ := (Option.any_eq_true _ _).1 q
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
    exact ⟨h3, by rw [h4]; simpa using h2⟩
  · rintro ⟨hi, e⟩
    have g1 := (a2 i hi).1 (by simp [e])
    have e' : F.val = i := by
      rcases g1.eq_or_lt with e | q
      · exact e
      · exfalso
        have hF : F.val < T.length := by omega
        have g2 := (a2 F.val hF).2 le_rfl
        have := List.pairwise_iff_getElem.1 hT F.val i hF hi q
        simp only [decide_eq_true_eq] at g2
        omega
    rw [e', List.getElem?_eq_getElem hi]
    simp [e]

end RangeLIS.Curve.Net
