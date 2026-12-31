import RangeLIS.Curve.KGrabDates
import RangeLIS.Curve.KBirthProf
import RangeLIS.Curve.QHScreen

/-!
# The capture of one leg: `Flank.catchT`, `Flank.grabT`

**Paper:** `lem:high-step`.

"R4 with S2": the scores at the date `t` are those of the preceding adoption with the runs of the change, which one passage (P5, on the way of each source) finds.

| program | value | cost |
|---|---|---|
| `endT` | `endT_spec`: the runs at the last cut | length `+ 1` |
| `catchT` | `catchT_spec`: for each name the change since the adoption, as a stripe | for each name its passage and the installation of its runs |
| `grabT` | `Good.grab`: a reader of the leg at the date `t` | |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.BelowHalf.Store (Table tableGood vecGood)
open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role)
open DynLIS.CubeOuter (lg)
open Steps

variable {A : Maker}

theorem endT_spec : ∀ (L : List (List Piece)) (P : List Piece), (endT P L).val = (P :: L).getD L.length [] ∧ (endT P L).cost = L.length + 1
  | [], P => ⟨rfl, rfl⟩
  | Q :: L, P => by
    obtain ⟨a, b⟩ := endT_spec L Q
    simp only [endT, val_bind, cost_bind, cost_tick, a, b, List.length_cons, List.getD_cons_succ]
    exact ⟨trivial, by omega⟩

/-- **The changes of all names.**  `c i`: the price of the passage of the name `i`; `H`: events; `ℓ`: cuts of a way. -/
theorem Flank.catchT_spec {F : Flank A} {b π t n H ℓ : ℕ} {g : ℤ → ℤ → ℤ} {c : ℤ → ℕ} (hJ : F.J.d ≤ F.J.e) (hn : F.J.e - F.J.d ≤ n) (h₀ : F.n₀ ≤ F.n₁) (h₁ : F.n₁ - F.n₀ ≤ n) :
    ∀ (L : List ℤ) (T : Table Stripe) (G : ℤ → Option Stripe), L.Nodup →
    (∀ i ∈ L, (F.n₀ ≤ i ∧ i ≤ F.n₁) ∧ let r := F.passT b π t i
      (1 ≤ r.val.length ∧ r.val.length ≤ ℓ) ∧ Runs (g i) (F.at_ i).2 F.J.e (r.val.getD (r.val.length - 1) []) ∧ (r.val.getD (r.val.length - 1) []).length ≤ 2 * H + 1 ∧ r.cost ≤ c i) →
    Table.Is F.n₀ F.n₁ T G → let r := F.catchT b π t L T
    (∃ G', Table.Is F.n₀ F.n₁ r.val G' ∧ (∀ i, i ∉ L → G' i = G i) ∧ ∀ i ∈ L, ∃ X w, G' i = some X ∧ X.IsFor F.J.d F.J.e w ∧ ∀ x, (F.at_ i).2 ≤ x → x ≤ F.J.e → w x = g i x) ∧
      r.cost ≤ (L.map c).sum + L.length * (ℓ + 2 * vecGood.1.unit n 0 + (2 * vecGood.1.unit n 0 + 1) * (2 * H + 1) + tableGood.1.unit n 0 + 3) + 1
  | [], T, G, _, _, hT => ⟨⟨G, hT, fun _ _ => rfl, fun i hi => absurd hi List.not_mem_nil⟩, by simp only [Flank.catchT, cost_bind, cost_tick, cost_pure]; omega⟩
  | i :: L, T, G, nd, hL, hT => by
    obtain ⟨⟨i1, i2⟩, ⟨r1, r2⟩, r3, r4, r5⟩ := hL i List.mem_cons_self
    obtain ⟨nd1, nd2⟩ := List.nodup_cons.1 nd
    generalize hR : F.passT b π t i = R at r1 r2 r3 r4 r5
    obtain ⟨e1, e2⟩ := endT_spec R.val []
    have e3 : (endT [] R.val).val = R.val.getD (R.val.length - 1) [] := by
      rw [e1]
      obtain ⟨j, hj⟩ : ∃ j, R.val.length = j + 1 := ⟨R.val.length - 1, by omega⟩
      rw [hj, List.getD_cons_succ]; rfl
    set Q := R.val.getD (R.val.length - 1) [] with hQ
    obtain ⟨z1, z2⟩ := zeroT_spec (n := n) vecGood.2 hJ hn
    obtain ⟨a1, a2⟩ := addAll_spec (n := n) vecGood.2 hJ hn 1 Q _ _ z1
    set X := ((Stripe.zeroT F.J.d F.J.e).val.addAllT 1 Q).val with hX
    obtain ⟨p1, p2⟩ := ((tableGood.2 Stripe n F.n₀ F.n₁ h₀ h₁).2 T G hT i i1 i2).2 X
    obtain ⟨⟨G', g1, g2, g3⟩, g4⟩ := Flank.catchT_spec hJ hn h₀ h₁ L _ _ nd2 (fun j hj => hL j (List.mem_cons_of_mem _ hj)) p1
    have ev : (F.catchT b π t (i :: L) T).val = (F.catchT b π t L (T.put i X).val).val := by
      simp only [Flank.catchT, val_bind, hR, e3]; rfl
    have ec : (F.catchT b π t (i :: L) T).cost = 1 + (R.cost + ((endT [] R.val).cost + ((Stripe.zeroT F.J.d F.J.e).cost + (((Stripe.zeroT F.J.d F.J.e).val.addAllT 1 Q).cost + ((T.put i X).cost + (F.catchT b π t L (T.put i X).val).cost))))) := by
      simp only [Flank.catchT, cost_bind, cost_tick, val_bind, hR, e3]; rfl
    refine ⟨⟨G', by rw [ev]; exact g1, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
    · rw [g2 j fun x => hj (List.mem_cons_of_mem _ x), if_neg (show ¬ j = i from fun x => hj (by rw [x]; exact List.mem_cons_self))]
    · rcases List.mem_cons.1 hj with rfl | hj
      · refine ⟨X, _, by rw [g2 j nd1, if_pos rfl], a1, fun x x1 x2 => ?_⟩
        rw [(sumOf_splits 1 r3.1).1 x x1 x2]; ring
      · exact g3 j hj
    · rw [ec, e2, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := Nat.mul_le_mul_left (2 * vecGood.1.unit n 0 + 1) r4
      omega

/-- What a read of the captured leg costs. -/
def grabC (n κ₀ : ℕ) : ℕ := κ₀ + tableGood.1.unit n 0 + vecGood.1.unit n 0

variable {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D K κg : ℕ} {F : Flank A} {tms : ℕ → ℕ} {N : Num} {scr : Role → Script A}

/-- **One leg at the date `t`.** -/
theorem Flank.Good.grab {n : ℕ} (h : F.Good Z W p k κ₀ B fan tms D) (hW : W.Ok B) (hT : F.Team N K Z W p k κ₀ κg tms D scr) {b : ℕ} (hb : F.J.e - F.J.d < 2 ^ b ∧ b ≤ lg n + 1)
    (hw : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → (F.way i).roles = F.net.route i) {m t : ℕ} (ht : F.Within tms D m t) (hs : (F.sinceT t).val = tms m) :
    let H := (F.J.own W (tms m) t).length
    let V := vecGood.1.unit W.n 0
    let ℓ := F.net.width + F.m * fan
    let R := F.grabT b t
    (∀ i x, F.n₀ ≤ i → i ≤ F.n₁ → (F.at_ i).2 ≤ x → x ≤ F.J.e → (R.val i x).val = F.kept W t F.J.b i x ∧ (R.val i x).cost ≤ grabC W.n κ₀) ∧
      R.cost ≤ (F.sinceT t).cost + (tableGood.1.unit W.n 0 + 2 * (F.n₁ + 1 - F.n₀).toNat + 2) +
        (((List.range (F.n₁ + 1 - F.n₀).toNat).map fun j : ℕ => Pass.legGood.1.unit n 0 * ((F.net.route (F.n₀ + j)).map (F.fare Z W scr K (K + κg + κ₀) H (tms m) t)).sum + ℓ + 3).sum +
          (F.n₁ + 1 - F.n₀).toNat * (ℓ + 1 + 2 * V + (2 * V + 1) * (2 * H + 1) + tableGood.1.unit W.n 0 + 3) + 1) := by
  intro H V ℓ R
  have lab := h.place.1.labels
  have hJ : F.J.d ≤ F.J.e := lab.2.1
  have hn : F.J.e - F.J.d ≤ W.n := by omega
  obtain ⟨n1, n2⟩ := h.names
  have net := h.net hW ht.since
  have names : F.namesT.val = (List.range (F.n₁ + 1 - F.n₀).toNat).map fun j : ℕ => F.n₀ + j := countT_val _ _
  have mem : ∀ i, i ∈ F.namesT.val ↔ F.n₀ ≤ i ∧ i ≤ F.n₁ := fun i => by
    rw [names, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩; have := List.mem_range.1 hj; omega
    · intro ⟨a, c⟩; exact ⟨(i - F.n₀).toNat, List.mem_range.2 (by omega), by omega⟩
  have nd : F.namesT.val.Nodup := by
    rw [names]; exact (List.nodup_range).map fun a c e => by have : F.n₀ + (a : ℤ) = F.n₀ + (c : ℤ) := e; omega
  have cn : ∀ (m : ℕ) (k : ℤ), (countT m k).cost ≤ 2 * m + 1 := fun m => by
    induction m with
    | zero => intro k; simp [countT]
    | succ m ih => intro k; have := ih (k + 1); simp only [countT, cost_bind, cost_tick, cost_pure]; omega
  have tab := tableGood.2 Stripe W.n F.n₀ F.n₁ n1 n2
  obtain ⟨⟨G', g1, -, g3⟩, g4⟩ := Flank.catchT_spec (F := F) (b := b) (π := tms m) (t := t) (n := W.n) (H := H) (ℓ := ℓ + 1) (g := fun i x => F.kept W t F.J.b i x - F.kept W (tms m) F.J.b i x)
    (c := fun i => Pass.legGood.1.unit n 0 * ((F.net.route i).map (F.fare Z W scr K (K + κg + κ₀) H (tms m) t)).sum + ℓ + 3) hJ hn n1 n2 F.namesT.val _ _ nd (fun i hi => by
      have hi := (mem i).1 hi
      obtain ⟨s1, s2, s3⟩ := Flank.pass_spec h hW hT ht hb hi (hw i hi.1 hi.2)
      have s4 : (F.passT b (tms m) t i).cost ≤ Pass.legGood.1.unit n 0 * ((F.net.route i).map (F.fare Z W scr K (K + κg + κ₀) H (tms m) t)).sum + (F.net.route i).length + 3 := s3
      have ln := Pass.Nest.route_length F.net h.below.1 i
      have cut : ((F.at_ i).1 :: (F.net.route i).map Role.y).getD (F.net.route i).length 0 = F.J.b := (linked_cut (net.route i hi.1 hi.2)).2
      have cl : ((F.at_ i).1 :: (F.net.route i).map Role.y).length = (F.net.route i).length + 1 := by rw [List.length_cons, List.length_map]
      rw [cl] at s1 s2
      refine ⟨hi, ⟨by omega, by omega⟩, ?_⟩
      obtain ⟨u1, u2, -⟩ := s2 (F.net.route i).length (Nat.lt_succ_self _)
      rw [cut] at u1
      rw [s1, Nat.add_sub_cancel]
      exact ⟨u1, u2, by omega⟩) tab.1.1
  have ev : R.val = fun i x => (do
      let u ← F.scoreT (tms m) F.J.b i x
      let X ← (F.catchT b (tms m) t F.namesT.val (Table.start F.n₀ F.n₁).val).val.get i
      match X with
      | none => return u
      | some X => do
        let w ← X.getT x
        return u + w) := by
    show (F.grabT b t).val = _
    simp only [Flank.grabT, val_bind, val_pure, hs]
    rfl
  have ec : R.cost = (F.sinceT t).cost + (F.namesT.cost + ((Table.start (α := Stripe) F.n₀ F.n₁).cost + (F.catchT b (tms m) t F.namesT.val (Table.start F.n₀ F.n₁).val).cost)) := by
    show (F.grabT b t).cost = _
    simp only [Flank.grabT, cost_bind, cost_pure, hs]; rfl
  refine ⟨fun i x i1 i2 x1 x2 => ?_, ?_⟩
  · obtain ⟨X, w, k1, k2, k3⟩ := g3 i ((mem i).2 ⟨i1, i2⟩)
    obtain ⟨s1, s2⟩ := h.score m ht.le i i1 i2 F.J.b (linked_last (net.route i i1 i2)) x x1 x2
    obtain ⟨t1, t2⟩ := ((tab.2 _ _ g1 i i1 i2)).1
    have hx : F.J.d ≤ x := (h.labels i i1 i2).2.1.trans x1
    obtain ⟨w1, w2⟩ := getT_spec (n := W.n) vecGood.2 hn k2 hx x2
    rw [ev]
    simp only [val_bind, cost_bind, t1, k1, val_pure, cost_pure, s1, w1, k3 x x1 x2]
    exact ⟨by ring, by unfold grabC; omega⟩
  · rw [ec]
    have c1 : F.namesT.cost ≤ 2 * (F.n₁ + 1 - F.n₀).toNat + 1 := cn _ _
    have c2 := tab.1.2
    have e : (F.namesT.val.map fun i => Pass.legGood.1.unit n 0 * ((F.net.route i).map (F.fare Z W scr K (K + κg + κ₀) H (tms m) t)).sum + ℓ + 3) =
        (List.range (F.n₁ + 1 - F.n₀).toNat).map fun j : ℕ => Pass.legGood.1.unit n 0 * ((F.net.route (F.n₀ + j)).map (F.fare Z W scr K (K + κg + κ₀) H (tms m) t)).sum + ℓ + 3 := by
      rw [names, List.map_map]; rfl
    have l : F.namesT.val.length = (F.n₁ + 1 - F.n₀).toNat := by rw [names, List.length_map, List.length_range]
    have hV : vecGood.1.unit W.n 0 = V := rfl
    rw [e, l, hV] at g4
    omega

end RangeLIS.Curve.Ind.Tall
