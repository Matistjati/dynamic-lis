import RangeLIS.Curve.QNetOk

/-!
# P6, second row of (17): the screen for physical sources

**Paper:** `lem:row-screen`, `cor:row-long`.

`boxes_good`, `values_good`: the program before the compression.  **`net_screen_good`**: after it, with the price of a path and of its places on the compressed list only.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)

variable {ν : Type} [Inhabited ν]

theorem clip_low {S : Shape} {low : ℤ → Steps ℤ} {κ e : ℕ} {c₀ : ℤ} (gS : S.Good) (hl : ∀ x, S.Row x → (low x).val = S.adm x ∧ (low x).cost ≤ κ) (he : S.hi - S.lo ≤ 2 ^ e) {b : Box} (hb : b.In (rect S c₀)) :
    Clipped S b (clipOneT low e b).val ∧ (clipOneT low e b).cost ≤ 3 * κ + e * (κ + 1) + 2 := by
  have r₁ := (rect_feas.1 (hb.2 b.r₁ b.c₁ ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩)).1
  have r₂ := (rect_feas.1 (hb.2 b.r₂ b.c₁ ⟨⟨hb.1.1, le_rfl⟩, le_rfl, hb.1.2⟩)).1
  obtain ⟨u1, u2⟩ := hl _ r₁
  obtain ⟨v1, v2⟩ := hl _ r₂
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := lastRow_spec gS.mono hl e b.r₁ b.r₂ r₁ r₂ hb.1.1 (by have := r₁.1; have := r₂.2; omega) (le_max_right b.c₂ (S.adm b.r₁))
  obtain ⟨w1, w2⟩ := hl _ (show S.Row (lastRowT low (max b.c₂ (S.adm b.r₁)) e b.r₁ b.r₂).val from ⟨r₁.1.trans a1.1, a1.2.trans_lt r₂.2⟩)
  constructor
  · simp only [clipOneT, val_bind, val_pure, u1, v1, w1]
    exact ⟨rfl, a1, rfl, rfl, ⟨a2, a3⟩, rfl, rfl, rfl⟩
  · simp only [clipOneT, cost_bind, cost_pure, cost_tick, u1]
    omega

variable {N : Net} {P : Bool → Finset Dot} {Note : Bool → Role → ℤ → ℤ → ν → Prop} {W : Tools ν} {h m κ κp κt ρp K n e e' : ℕ} {NR τ : Role → ℕ}

/-- "Use P4–P5 at both dates": the paths of one list of corners. -/
theorem duos_spec {α : Type} (hS : NetSetting N P Note W h m κ κp κt ρp K n e e' NR τ) (L : List α) (u : α → ℤ × ℤ) (hu : ∀ a ∈ L, N.shape.Feas (u a).1 (u a).2) (ho : L.Pairwise fun a b => (u a).1 ≤ (u b).1 ∧ (u a).2 ≤ (u b).2) :
    List.Forall₂ (fun a p => (∀ s, ∃ g, N.Answers (P s) (Note s) (u a).1 (u a).2 (p.way s, g)) ∧ p.gain = gap (fun s => N.last (P s)) (u a).1 (u a).2) L (duosT W (L.map u)).val ∧
      (duosT W (L.map u)).cost ≤ 2 * (κp * (L.length + 1) + ρp) + (L.length + 1) := by
  have h := fun d => hS.path d (L.map u) (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hu a ha) (List.pairwise_map.2 ho)
  obtain ⟨a1, a2⟩ := h false
  obtain ⟨b1, b2⟩ := h true
  replace a1 := forall₂_maps a1
  replace b1 := forall₂_maps b1
  rw [List.length_map] at a2 b2
  have al := a1.length_eq
  simp only [duosT, val_bind, cost_bind]
  obtain ⟨z1, z2⟩ := zipT_spec (duoOf (ν := ν)) (W.path false (L.map u)).val (W.path true (L.map u)).val
  refine ⟨?_, by omega⟩
  rw [z1]
  clear z1 z2 al a2 b2 h
  generalize (W.path false (L.map u)).val = A at a1
  generalize (W.path true (L.map u)).val = B at b1
  clear hu ho
  induction a1 generalizing B with
  | nil => exact List.Forall₂.nil
  | @cons a x L A h _ ih =>
    cases b1 with
    | @cons _ y _ B g1 g2 =>
      refine List.Forall₂.cons ⟨fun d => ?_, ?_⟩ (ih B g2)
      · cases d
        · exact ⟨x.2, h⟩
        · exact ⟨y.2, g1⟩
      · change y.2 - x.2 = _; rw [h.value, g1.value]; rfl

theorem verdict_spec (C : List Clip) (A B U V : List (Duo ν)) (ok : List Bool) {l : ℕ} (h1 : C.length = l) (h2 : A.length = l) (h3 : U.length = l) :
    (verdictT C A B U V ok).val = List.zipWith (fun h t => answer h.1 h.2 t) (List.zipWith (fun x y => (x, y)) C (List.zipWith (fun x y => (x, y)) (List.zipWith (fun p q => (p.gain, q.gain)) A B) (List.zipWith (fun u v => (u.gain, v.gain)) U V))) ok ∧
      (verdictT C A B U V ok).cost ≤ 5 * (l + 1) := by
  constructor
  · simp only [verdictT, val_bind, (zipT_spec _ _ _).1]
  · have a1 := (zipT_spec (fun (p q : Duo ν) => (p.gain, q.gain)) A B).2
    have a2 := zipT_len (fun (p q : Duo ν) => (p.gain, q.gain)) A B
    have b1 := (zipT_spec (fun (p q : Duo ν) => (p.gain, q.gain)) U V).2
    simp only [verdictT, cost_bind]
    generalize zipT (fun (p q : Duo ν) => (p.gain, q.gain)) A B = a at a1 a2 ⊢
    generalize zipT (fun (p q : Duo ν) => (p.gain, q.gain)) U V = b at b1 ⊢
    have c1 := (zipT_spec (fun (x y : ℤ × ℤ) => (x, y)) a.val b.val).2
    generalize zipT (fun (x y : ℤ × ℤ) => (x, y)) a.val b.val = c at c1 ⊢
    have g1 := (zipT_spec (fun (x : Clip) (y : (ℤ × ℤ) × ℤ × ℤ) => (x, y)) C c.val).2
    have g2 := zipT_len (fun (x : Clip) (y : (ℤ × ℤ) × ℤ × ℤ) => (x, y)) C c.val
    generalize zipT (fun (x : Clip) (y : (ℤ × ℤ) × ℤ × ℤ) => (x, y)) C c.val = g at g1 g2 ⊢
    have h1 := (zipT_spec (fun (h : Clip × (ℤ × ℤ) × ℤ × ℤ) (t : Bool) => answer h.1 h.2 t) g.val ok).2
    omega

/-- The price of a box before the compression. -/
def netκ (m κ κp κt n e : ℕ) : ℕ := (κt + 8 * lg n + 38) * (m + 1) + 8 * κp + 3 * κ + e * (κ + 1) + 30

/-- The price of a call before the compression: `k` touched roles, `nr` and `t` the sums of their flags and allowances, `a` events. -/
def netρ (h κ κt ρp n k nr t a : ℕ) : ℕ := 8 * ρp + 20 * lg n * ((κ + 1) * ((h + 1) * (a + 1))) + (4 * lg n + κt + 30) * k + nr + t

theorem low_row (hS : NetSetting N P Note W h m κ κp κt ρp K n e e' NR τ) : ∀ x, N.shape.Row x → (W.low x).val = N.shape.adm x ∧ (W.low x).cost ≤ κ := fun x hx => hS.low x hx.1 (Int.lt_add_one_iff.1 hx.2)

theorem adm_low (hN : N.Good h m) : ∀ x, N.shape.Row x → N.d ≤ N.shape.adm x := fun x hx => (hN.labels x hx.1 (Int.lt_add_one_iff.1 hx.2)).1

theorem boxes_good (hS : NetSetting N P Note W h m κ κp κt ρp K n e e' NR τ) {L : List Box} (hL : ∀ b ∈ L, b.In (rect N.shape N.d)) (o : Ordered L) :
    List.Forall₂ (fun b o => ∀ c ∈ o, ∀ p j, b.Has p j → wide N.shape (gap fun s => N.last (P s)) p j = c) L (netBoxesT W e L).val ∧
      (netBoxesT W e L).val.countP Option.isNone ≤ ((N.touched W.log.val).map NR).sum + 2 * (N.touched W.log.val).length + 2 * K ∧
      (netBoxesT W e L).cost ≤ netκ m κ κp κt n e * (L.length + 1) + netρ h κ κt ρp n (N.touched W.log.val).length ((N.touched W.log.val).map NR).sum ((N.touched W.log.val).map τ).sum W.log.val.length := by
  classical
  have hN := hS.net
  have gS := shape_good hN
  obtain ⟨⟨T1, T2⟩, T3⟩ := touched_spec hN hS.at_ hS.log.1 hS.size
  obtain ⟨T, hT⟩ : ∃ T, T = (touchedT W).val := ⟨_, rfl⟩
  rw [← hT] at T1 T2
  have mT : ∀ r, r ∈ T ↔ r ∈ N.touched W.log.val := fun r => T1.mem_iff
  have eT : T.length = (N.touched W.log.val).length ∧ (T.map NR).sum = ((N.touched W.log.val).map NR).sum ∧ (T.map τ).sum = ((N.touched W.log.val).map τ).sum := ⟨T1.length_eq, (T1.map NR).sum_eq, (T1.map τ).sum_eq⟩
  have few : T.length ≤ 2 ^ lg n := le_two_pow_lg (eT.1.le.trans ((touchedCount N h m _ hN).1.trans hS.size))
  -- the clips
  have he : N.shape.hi - N.shape.lo ≤ 2 ^ e := by have := hS.names.1; show N.n₁ + 1 - N.a ≤ _; omega
  obtain ⟨cl, hcl⟩ : ∃ cl : Box → Clip, cl = fun b => (clipOneT W.low e b).val := ⟨_, rfl⟩
  have ok : ∀ b ∈ L, Clipped N.shape b (cl b) := fun b hb => hcl ▸ (clip_low gS (low_row hS) he (hL b hb)).1
  have feas := fun b hb => clip_feas gS (hL b hb) (ok b hb)
  have ordm : ∀ {R : Box → Box → Prop}, (∀ a ∈ L, ∀ b ∈ L, (cl a).box.r₂ ≤ (cl b).box.r₁ → (cl a).box.c₂ ≤ (cl b).box.c₁ → R a b) → L.Pairwise R := fun {R} h =>
    o.imp_of_mem fun ha hb g => h _ ha _ hb (clip_order gS (hL _ ha) (hL _ hb) g (ok _ ha) (ok _ hb)).1 (clip_order gS (hL _ ha) (hL _ hb) g (ok _ ha) (ok _ hb)).2
  obtain ⟨C1, C2⟩ := each_spec (clipOneT W.low e) L fun b hb => (clip_low gS (low_row hS) he (hL b hb)).2
  rw [← hcl] at C1
  obtain ⟨P1, P2⟩ := duos_spec hS L (fun b => (cl b).lo) (fun b hb => (feas b hb).1.1) (ordm fun a ha b hb h1 h2 => ⟨(feas a ha).2.1.1.trans h1, (feas a ha).2.1.2.trans h2⟩)
  obtain ⟨Q1, Q2⟩ := duos_spec hS L (fun b => (cl b).hi) (fun b hb => (feas b hb).1.2.1) (ordm fun a ha b hb h1 h2 => ⟨h1.trans (feas b hb).2.1.1, h2.trans (feas b hb).2.1.2⟩)
  obtain ⟨U1, U2⟩ := duos_spec hS L (fun b => (cl b).up) (fun b hb => (feas b hb).1.2.2.1) (ordm fun a ha b hb h1 h2 => ⟨(feas a ha).2.1.1.trans h1, h2.trans (feas b hb).2.1.2⟩)
  obtain ⟨V1, V2⟩ := duos_spec hS L (fun b => (cl b).down) (fun b hb => (feas b hb).1.2.2.2) (ordm fun a ha b hb h1 h2 => ⟨h1.trans (feas b hb).2.1.1, (feas a ha).2.2.2.trans (h2.trans (feas b hb).2.2.1)⟩)
  -- the tests
  obtain ⟨F1, F2, F3⟩ := net_ok (W := W) (NR := NR) (τ := τ) (κt := κt) (cl := cl) hN hS.one T2 (fun r hr => (mem_touched.1 ((mT r).1 hr)).1) (fun r hr => hS.raw r ((mT r).1 hr)) hL o ok (P1.imp fun _ _ h => h.1) (Q1.imp fun _ _ h => h.1)
  have g1 := zip_const (g := fun (p q : Duo ν) => (p.gain, q.gain)) (w := fun b => (gap (fun s => N.last (P s)) (cl b).lo.1 (cl b).lo.2, gap (fun s => N.last (P s)) (cl b).hi.1 (cl b).hi.2)) P1 Q1 fun a b c h1 h2 => by rw [h1.2, h2.2]
  have g2 := zip_const (g := fun (p q : Duo ν) => (p.gain, q.gain)) (w := fun b => (gap (fun s => N.last (P s)) (cl b).up.1 (cl b).up.2, gap (fun s => N.last (P s)) (cl b).down.1 (cl b).down.2)) U1 V1 fun a b c h1 h2 => by rw [h1.2, h2.2]
  obtain ⟨J1, J2⟩ := verdict_spec (L.map cl) (duosT W (L.map fun b => (cl b).lo)).val (duosT W (L.map fun b => (cl b).hi)).val (duosT W (L.map fun b => (cl b).up)).val (duosT W (L.map fun b => (cl b).down)).val
    (netOkT W T L (duosT W (L.map fun b => (cl b).lo)).val (duosT W (L.map fun b => (cl b).hi)).val).val (List.length_map _) P1.length_eq.symm U1.length_eq.symm
  have val : (netBoxesT W e L).val = List.zipWith (fun b t => answer (cl b) (cornerGains (gap fun s => N.last (P s)) (cl b)) t) L (netOkT W T L (duosT W (L.map fun b => (cl b).lo)).val (duosT W (L.map fun b => (cl b).hi)).val).val := by
    simp only [netBoxesT, val_bind, C1, val_mapL, List.map_map, Function.comp_def, ← hT, J1, g1, g2, zip_maps]
    exact zip_left _ _ _ _
  rw [val]
  refine ⟨?_, ?_, ?_⟩
  · refine zip_all F1 fun b hb t ht => ?_
    cases t with
    | false => exact answer_false (ok b hb) gS (hL b hb)
    | true => exact box_right hN hS.one hS.log.2 (hL b hb) (ok b hb) (fun r hr => (ht rfl).1 r ((mT r).2 hr)) (fun r hr => (ht rfl).2 r ((mT r).2 hr)) true
  · have g1 := count_zip (g := fun b t => answer (cl b) (cornerGains (gap fun s => N.last (P s)) (cl b)) t) (p := Option.isNone) (q := fun b => decide (¬ FlatOn (rect N.shape N.d).Feas (wide N.shape (gap fun s => N.last (P s))) b)) (r := fun t => !t) F1
      fun b hb t _ hn => (answer_flag gS (hL b hb) (ok b hb) hn).imp decide_eq_true fun h => by rw [h]; rfl
    have g2 := nonflat_two (masks_wide (adm_low hN) hS.masks) (B := fun i : Fin L.length => L.get i) fun i i' hi => List.pairwise_iff_getElem.1 o i i' i.2 i'.2 hi
    rw [places_get L fun b => ¬ FlatOn (rect N.shape N.d).Feas (wide N.shape (gap fun s => N.last (P s))) b] at g2
    rw [eT.1, eT.2.1] at F2
    omega
  · have ec : (netBoxesT W e L).cost = (touchedT W).cost + ((traverseL (clipOneT W.low e) L).cost + ((L.length + 1) + ((L.length + 1) + ((L.length + 1) + ((L.length + 1) + ((duosT W (L.map fun b => (cl b).lo)).cost + ((duosT W (L.map fun b => (cl b).hi)).cost +
        ((duosT W (L.map fun b => (cl b).up)).cost + ((duosT W (L.map fun b => (cl b).down)).cost + ((netOkT W T L (duosT W (L.map fun b => (cl b).lo)).val (duosT W (L.map fun b => (cl b).hi)).val).cost +
          (verdictT (L.map cl) (duosT W (L.map fun b => (cl b).lo)).val (duosT W (L.map fun b => (cl b).hi)).val (duosT W (L.map fun b => (cl b).up)).val (duosT W (L.map fun b => (cl b).down)).val (netOkT W T L (duosT W (L.map fun b => (cl b).lo)).val (duosT W (L.map fun b => (cl b).hi)).val).val).cost)))))))))) := by
      simp only [netBoxesT, cost_bind, C1, val_mapL, List.map_map, Function.comp_def, cost_mapL, List.length_map, ← hT]
    rw [ec]
    rw [eT.1, eT.2.1, eT.2.2] at F3
    rw [eT.1] at few
    have lg1 : Nat.log 2 ((N.touched W.log.val).length + 1) ≤ lg n + 1 := by
      have h1 : (N.touched W.log.val).length + 1 ≤ 2 ^ (lg n + 1) := by have := Nat.one_le_two_pow (n := lg n); rw [pow_succ]; omega
      exact (Nat.log_mono_right h1).trans (Nat.log_pow (by norm_num) _).le
    have lg2 := mul_log_le (b := L.length + 1) few (Nat.succ_ne_zero _)
    have F3 := F3.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right ((m + 1) * (L.length + 1)) (show κt + 8 * Nat.log 2 ((N.touched W.log.val).length + 1) + 30 ≤ κt + 8 * lg n + 38 by omega)) _) _) _)
    generalize (N.touched W.log.val).length = k at *
    generalize Nat.log 2 (L.length + 1) = g' at *
    have e1 : netκ m κ κp κt n e * (L.length + 1) = (κt + 8 * lg n + 38) * ((m + 1) * (L.length + 1)) + 8 * (κp * (L.length + 1)) + (3 * κ + e * (κ + 1) + 2 + 1) * (L.length + 1) + 27 * (L.length + 1) := by unfold netκ; ring
    have e2 : (4 * g' + κt + 30) * k = 4 * (k * g') + (κt + 30) * k := by ring
    have e3 : (4 * lg n + κt + 30) * k = 4 * (k * lg n) + (κt + 30) * k := by ring
    rw [e2] at F3
    rw [e1, netρ, e3]
    omega

theorem values_good (hS : NetSetting N P Note W h m κ κp κt ρp K n e e' NR τ) {L : List (ℤ × ℤ)} (hL : ∀ x ∈ L, (rect N.shape N.d).Feas x.1 x.2) (o : OrderedPts L) (k nr t a : ℕ) :
    (netValuesT W L).val = L.map (fun x => wide N.shape (gap fun s => N.last (P s)) x.1 x.2) ∧ (netValuesT W L).cost ≤ netκ m κ κp κt n e * (L.length + 1) + netρ h κ κt ρp n k nr t a := by
  have gS := shape_good hS.net
  have one : ∀ x ∈ L, (liftT W.low x).val = ((x.1, max x.2 (N.shape.adm x.1)), decide (x.2 < N.shape.adm x.1)) ∧ (liftT W.low x).cost ≤ κ + 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := low_row hS _ (rect_feas.1 (hL x hx)).1
    simp only [liftT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1]
    exact ⟨trivial, by omega⟩
  obtain ⟨C1, C2⟩ := each_spec (liftT W.low) L fun x hx => (one x hx).2
  rw [List.map_congr_left fun x hx => (one x hx).1] at C1
  obtain ⟨P1, P2⟩ := duos_spec hS L (fun x => (x.1, max x.2 (N.shape.adm x.1))) (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := rect_feas.1 (hL x hx)
      exact ⟨h1, le_max_right _ _, max_lt h3 (gS.full _ h1)⟩) (o.imp_of_mem fun {x y} hx hy h => by
      have := gS.mono _ _ (rect_feas.1 (hL _ hx)).1 (rect_feas.1 (hL _ hy)).1 h.1
      have := h.2
      exact ⟨h.1, by dsimp only; omega⟩)
  simp only [netValuesT, val_bind, cost_bind, C1, val_mapL, List.map_map, Function.comp_def, cost_mapL, List.length_map, (zipT_spec _ _ _).1]
  refine ⟨?_, ?_⟩
  · have same : List.Forall₂ (fun x (c : (ℤ × ℤ) × Bool) => c = ((x.1, max x.2 (N.shape.adm x.1)), decide (x.2 < N.shape.adm x.1))) L (L.map fun x => ((x.1, max x.2 (N.shape.adm x.1)), decide (x.2 < N.shape.adm x.1))) := by
      rw [List.forall₂_map_right_iff, List.forall₂_same]; exact fun _ _ => rfl
    refine zip_const same P1 fun x c p h1 h2 => ?_
    rw [h1, h2.2]
    unfold wide
    by_cases h : N.shape.adm x.1 ≤ x.2
    · dsimp only; rw [if_pos h, if_neg (by rw [decide_eq_true_eq]; omega), max_eq_left h]
    · dsimp only; rw [if_neg h, if_pos (by rw [decide_eq_true_eq]; omega)]
  · have z := (zipT_spec (fun (c : (ℤ × ℤ) × Bool) (p : Duo ν) => if c.2 then 0 else p.gain) (L.map fun x => ((x.1, max x.2 (N.shape.adm x.1)), decide (x.2 < N.shape.adm x.1))) (duosT W (L.map fun x => (x.1, max x.2 (N.shape.adm x.1)))).val).2
    rw [List.length_map] at z
    have e1 : netκ m κ κp κt n e * (L.length + 1) = ((κt + 8 * lg n + 38) * (m + 1) + e * (κ + 1)) * (L.length + 1) + 8 * (κp * (L.length + 1)) + (κ + 1 + 1) * (L.length + 1) + 2 * (κ * (L.length + 1)) + 28 * (L.length + 1) := by unfold netκ; ring
    rw [e1, netρ]
    omega

end RangeLIS.Curve.Net
