import RangeLIS.Curve.QNetRoles

/-!
# P6, physical sources: all tests of a list of boxes

**Paper:** `lem:row-screen`, `cor:row-long`.

`net_ok`: a box that is not flagged has constant membership in every touched role, and at every touched role that it uses it has passed the raw test.  The flags: at most two boxes for each touched role, and the failures of the raw tests.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open Steps
open RangeLIS.PaperText.Below (OneEach)

variable {ν : Type}

/-- `true` exactly outside of `F`. -/
theorem marks_count (F : List ℕ) (n : ℕ) : ((List.range' 0 n).map fun i => if i ∈ F then false else true).countP (fun t => !t) ≤ F.length := by
  rw [List.countP_map, List.countP_eq_length_filter]
  refine (List.Nodup.subperm ((List.nodup_range' (step := 1)).filter _) fun i hi => ?_).length_le
  have := (List.mem_filter.1 hi).2
  simpa using this

variable {N : Net} {h m κt : ℕ} {P : Bool → Finset Dot} {Note : Bool → Role → ℤ → ℤ → ν → Prop} {T : List Role} {W : Tools ν} {NR τ : Role → ℕ}

/-- The places of all boxes. -/
theorem placed_all (hN : N.Good h m) (one : ∀ s, OneEach (P s)) (sT : T.Pairwise fun r r' => r.id < r'.id) (hr : ∀ r ∈ T, r ∈ N.roles) {L : List Box} {cl : Box → Clip} (hL : ∀ b ∈ L, b.In (rect N.shape N.d)) (hc : ∀ b ∈ L, Clipped N.shape b (cl b))
    {A B : List (Duo ν)} (hA : List.Forall₂ (fun b p => ∀ s, ∃ g, N.Answers (P s) (Note s) (cl b).lo.1 (cl b).lo.2 (p.way s, g)) L A) (hB : List.Forall₂ (fun b p => ∀ s, ∃ g, N.Answers (P s) (Note s) (cl b).hi.1 (cl b).hi.2 (p.way s, g)) L B)
    {F : List ℕ} (keep : ∀ (i : ℕ) (hi : i < L.length), i ∉ F → ∀ r ∈ T, ∀ t, L[i].r₁ ≤ t → t ≤ L[i].r₂ → ((r.p ≤ t ∧ t ≤ r.q) ↔ (r.p ≤ L[i].r₁ ∧ L[i].r₁ ≤ r.q)))
    {I : List (List (ℕ × Case ν))} (hI : I = (List.zipWith (fun z o => (z, o)) (List.zipWith (fun p q => (p, q)) A B) ((List.range' 0 L.length).map fun i => if i ∈ F then false else true)).map fun y => (itemsT T.toArray y).val) :
    (I.length = L.length ∧ ∀ (i : ℕ) (hi : i < L.length) (h' : i < I.length), (i ∈ F → I[i] = []) ∧ (i ∉ F → (∀ r ∈ T, (r.p ≤ (cl L[i]).hi.1 ∧ (cl L[i]).hi.1 ≤ r.q) ↔ (r.p ≤ (cl L[i]).lo.1 ∧ (cl L[i]).lo.1 ≤ r.q)) ∧
      List.Forall₂ (Item N P Note T (cl L[i]).lo (cl L[i]).hi) ((N.route (cl L[i]).lo.1).filter fun r => decide (r ∈ T)) I[i])) ∧
    ∀ y ∈ List.zipWith (fun z o => (z, o)) (List.zipWith (fun p q => (p, q)) A B) ((List.range' 0 L.length).map fun i => if i ∈ F then false else true), (itemsT T.toArray y).cost ≤ (8 * Nat.log 2 (T.length + 1) + 25) * m + 5 := by
  have la := hA.length_eq; have lb := hB.length_eq
  have key : ∀ (i : ℕ) (hi : i < L.length), i ∉ F → (∀ r ∈ T, (r.p ≤ (cl L[i]).hi.1 ∧ (cl L[i]).hi.1 ≤ r.q) ↔ (r.p ≤ (cl L[i]).lo.1 ∧ (cl L[i]).lo.1 ≤ r.q)) ∧
      List.Forall₂ (Item N P Note T (cl L[i]).lo (cl L[i]).hi) ((N.route (cl L[i]).lo.1).filter fun r => decide (r ∈ T)) (itemsT T.toArray ((A[i]'(la ▸ hi), B[i]'(lb ▸ hi)), true)).val ∧
        (itemsT T.toArray ((A[i]'(la ▸ hi), B[i]'(lb ▸ hi)), true)).cost ≤ (8 * Nat.log 2 (T.length + 1) + 25) * m + 5 := fun i hi hF => by
    have hb := hL _ (List.getElem_mem hi)
    have c := hc _ (List.getElem_mem hi)
    obtain ⟨⟨f1, f2, -, -⟩, -⟩ := clip_feas (shape_good hN) hb c
    have e : ∀ r ∈ T, (r.p ≤ (cl L[i]).hi.1 ∧ (cl L[i]).hi.1 ≤ r.q) ↔ (r.p ≤ (cl L[i]).lo.1 ∧ (cl L[i]).lo.1 ≤ r.q) := fun r hrT => by
      have := keep i hi hF r hrT _ c.row₂.1 c.row₂.2
      have e1 : (cl L[i]).lo.1 = L[i].r₁ := c.row₁
      rw [e1]; exact this
    obtain ⟨g1, g2⟩ := items_spec hN one sT hr f1 f2 e ((List.forall₂_iff_get.1 hA).2 i hi (la ▸ hi)) ((List.forall₂_iff_get.1 hB).2 i hi (lb ▸ hi))
    exact ⟨e, g1, g2⟩
  refine ⟨⟨by rw [hI]; simp [← la, ← lb], fun i hi h' => ?_⟩, fun y hy => ?_⟩
  · subst hI
    simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range', Nat.zero_add, Nat.one_mul]
    refine ⟨fun hF => ?_, fun hF => ?_⟩
    · rw [if_pos hF]; simp [itemsT]
    · rw [if_neg hF]; exact ⟨(key i hi hF).1, (key i hi hF).2.1⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hi' : i < L.length := by simp [← la, ← lb] at hi; exact hi
    simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range', Nat.zero_add, Nat.one_mul]
    by_cases hF : i ∈ F
    · rw [if_pos hF]; simp [itemsT]
    · rw [if_neg hF]; exact (key i hi' hF).2.2

theorem ok_price {κt m l k g g' f₀ f₁ c1 c2 c3 c4 c5 q i a nr t : ℕ} (ha : a = l) (h1 : f₀ ≤ 2 * k) (h2 : f₁ ≤ nr) (s2 : c2 ≤ (4 * g' + 16) * k + 1) (z1 : c4 ≤ a + 1) (z2 : c5 ≤ a + 1) (t2 : c1 ≤ ((8 * g + 25) * m + 5 + 1) * (l + 1)) (hq : q ≤ m * l) (hi : i = l)
    (r3 : c3 ≤ (κt + 3) * (m * l + k) + t + 2 * k + 1) :
    (l + 1) + (c2 + ((f₀ + 4 * l + 5) + ((k + 1) + (c4 + (c5 + (c1 + ((k + 1) + ((k + 1) + ((2 * q + 2 * i + 1) + (c3 + ((f₀ + 1) + (f₀ + f₁ + 4 * l + 5)))))))))))) ≤ (κt + 8 * g + 30) * ((m + 1) * (l + 1)) + (4 * g' + κt + 30) * k + nr + t := by
  have e1 : ((8 * g + 25) * m + 5 + 1) * (l + 1) = 8 * (g * (m * (l + 1))) + 25 * (m * (l + 1)) + 6 * (l + 1) := by ring
  have e2 : (κt + 3) * (m * l + k) = κt * (m * l) + 3 * (m * l) + κt * k + 3 * k := by ring
  have e3 : (κt + 8 * g + 30) * ((m + 1) * (l + 1)) = κt * (m * (l + 1)) + 8 * (g * (m * (l + 1))) + 30 * (m * (l + 1)) + κt * (l + 1) + 8 * (g * (l + 1)) + 30 * (l + 1) := by ring
  have e4 : (4 * g' + κt + 30) * k = (4 * g' + 16) * k + κt * k + 14 * k := by ring
  have e5 : κt * (m * (l + 1)) = κt * (m * l) + κt * m := by ring
  have e6 : m * (l + 1) = m * l + m := by ring
  rw [e1] at t2; rw [e2] at r3; rw [e3, e4]
  omega

theorem net_ok (hN : N.Good h m) (one : ∀ s, OneEach (P s)) (sT : T.Pairwise fun r r' => r.id < r'.id) (hr : ∀ r ∈ T, r ∈ N.roles) (raw : ∀ r ∈ T, TestGood (fun _ => N.slabOf P r) (fun _ s => Note s r) 0 (W.raw r) (NR r) κt (τ r))
    {L : List Box} {cl : Box → Clip} (hL : ∀ b ∈ L, b.In (rect N.shape N.d)) (o : Ordered L) (hc : ∀ b ∈ L, Clipped N.shape b (cl b))
    {A B : List (Duo ν)} (hA : List.Forall₂ (fun b p => ∀ s, ∃ g, N.Answers (P s) (Note s) (cl b).lo.1 (cl b).lo.2 (p.way s, g)) L A) (hB : List.Forall₂ (fun b p => ∀ s, ∃ g, N.Answers (P s) (Note s) (cl b).hi.1 (cl b).hi.2 (p.way s, g)) L B) :
    List.Forall₂ (fun b t => t = true → (∀ r ∈ T, ∀ i, b.r₁ ≤ i → i ≤ b.r₂ → ((r.p ≤ i ∧ i ≤ r.q) ↔ (r.p ≤ b.r₁ ∧ b.r₁ ≤ r.q))) ∧ ∀ r ∈ T, r.p ≤ b.r₁ → b.r₁ ≤ r.q → Test (N.slabOf P r) (N.roleBox P (cl b).lo (cl b).hi r)) L (netOkT W T L A B).val ∧
      (netOkT W T L A B).val.countP (fun t => !t) ≤ (T.map NR).sum + 2 * T.length ∧
      (netOkT W T L A B).cost ≤ (κt + 8 * Nat.log 2 (T.length + 1) + 30) * ((m + 1) * (L.length + 1)) + (4 * Nat.log 2 (L.length + 1) + κt + 30) * T.length + (T.map NR).sum + (T.map τ).sum := by
  have la := hA.length_eq; have lb := hB.length_eq
  have rows : Rows L := ⟨fun b hb => (hL b hb).1.1, o.imp fun h => h.1⟩
  -- membership
  obtain ⟨F₀, hF₀⟩ : ∃ F, F = (gatherT (splitsT L.toArray) T).val := ⟨_, rfl⟩
  have s1 : F₀.length ≤ 2 * T.length := by
    have := gather_len (g := splitsT L.toArray) (l := fun _ => 2) (Z := T) fun r _ => (splits_spec rows r).1
    rw [← hF₀] at this; simpa [Nat.mul_comm] using this
  have s2 : (gatherT (splitsT L.toArray) T).cost ≤ (4 * Nat.log 2 (L.length + 1) + 16) * T.length + 1 := by
    have := gather_cost (g := splitsT L.toArray) (c := fun _ => 4 * Nat.log 2 (L.length + 1) + 16) (Z := T) fun r _ => by have := (splits_spec rows r).1; have := (splits_spec rows r).2.2; omega
    simpa [Nat.mul_comm] using this
  have keep : ∀ (i : ℕ) (hi : i < L.length), i ∉ F₀ → ∀ r ∈ T, ∀ t, L[i].r₁ ≤ t → t ≤ L[i].r₂ → ((r.p ≤ t ∧ t ≤ r.q) ↔ (r.p ≤ L[i].r₁ ∧ L[i].r₁ ≤ r.q)) := fun i hi hn r hrT => (splits_spec rows r).2.1 i hi (gather_mem (hF₀ ▸ hn) r hrT)
  obtain ⟨p1, p2⟩ := pass_spec F₀ L
  -- the places
  obtain ⟨Y, hY⟩ : ∃ Y, Y = List.zipWith (fun z o => (z, o)) (List.zipWith (fun p q => (p, q)) A B) ((List.range' 0 L.length).map fun i => if i ∈ F₀ then false else true) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Y.map fun y => (itemsT T.toArray y).val := ⟨_, rfl⟩
  obtain ⟨⟨I1, I2⟩, I3⟩ := placed_all (m := m) hN one sT hr hL hc hA hB keep (hY ▸ hI)
  rw [← hY] at I3
  obtain ⟨t1, t2⟩ := each_spec (itemsT T.toArray) Y I3
  rw [← hI] at t1
  have lY : Y.length = L.length := by rw [hY]; simp [← la, ← lb]
  rw [lY] at t2
  obtain ⟨U, hU⟩ : ∃ U, U = L.map fun b => ((cl b).lo, (cl b).hi) := ⟨_, rfl⟩
  have pl : List.Forall₂ (Placed N P Note T) U I := by
    rw [hU, List.forall₂_map_left_iff, List.forall₂_iff_get]
    refine ⟨I1.symm, fun i h1 h2 => ?_⟩
    by_cases hF : i ∈ F₀
    · exact Or.inl ((I2 i h1 h2).1 hF)
    · exact Or.inr ((I2 i h1 h2).2 hF)
  have fU : ∀ u ∈ U, (N.shape.Feas u.1.1 u.1.2 ∧ N.shape.Feas u.2.1 u.2.2) ∧ u.1.1 ≤ u.2.1 ∧ u.1.2 ≤ u.2.2 := fun u hu => by
    rw [hU] at hu; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu
    obtain ⟨⟨f1, f2, -, -⟩, f3, -⟩ := clip_feas (shape_good hN) (hL b hb) (hc b hb)
    exact ⟨⟨f1, f2⟩, f3⟩
  have oU : U.Pairwise fun u u' => u.2.1 ≤ u'.1.1 ∧ u.2.2 ≤ u'.1.2 := by
    rw [hU, List.pairwise_map]
    exact o.imp_of_mem fun hb hb' h => clip_order (shape_good hN) (hL _ hb) (hL _ hb') h (hc _ hb) (hc _ hb')
  have sumI : (I.map List.length).sum ≤ m * L.length := by
    rw [← I1, Nat.mul_comm]
    refine (List.sum_le_card_nsmul _ m fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨u, hu, p⟩ := (forall_mem pl).1 x' hx'
    exact p.length hN (fU u hu).1.1
  -- the buckets
  obtain ⟨b1, b2, b3⟩ := fill_spec I 0 (T.map fun _ => []).toArray fun x hx y hy => by
    obtain ⟨u, -, p⟩ := (forall_mem pl).1 x hx
    simpa using p.num y hy
  have b2 : ∀ k, (fillT 0 I (T.map fun _ => []).toArray).val.getD k [] = gath 0 I k := fun k => by
    rw [b2]
    have : ((T.map fun _ => ([] : List (ℕ × Case ν))).toArray).getD k [] = [] := by
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
      cases T[k]? <;> rfl
    rw [this, List.append_nil]
  obtain ⟨r1, r2, r3⟩ := roles_spec (W := W) (B := (fillT 0 I (T.map fun _ => []).toArray).val) T 0 raw fun i hi => by
    rw [b2, Nat.zero_add]; exact buckets hN one hr pl fU oU i hi
  simp only [b2, Nat.zero_add] at r2 r3
  have tot : ((List.range' 0 T.length).map fun i => (gath 0 I i).length).sum ≤ m * L.length := by
    rw [← List.range_eq_range']; exact (gath_total T.length I 0).trans sumI
  -- the program
  obtain ⟨F₁, hF₁⟩ : ∃ F, F = rolesT W 0 T (fillT 0 I (T.map fun _ => []).toArray).val := ⟨_, rfl⟩
  rw [← hF₁] at r1 r2 r3
  obtain ⟨q1, q2⟩ := pass_spec (F₀ ++ F₁.val) L
  have z1 := zipT_spec (fun (p q : Duo ν) => (p, q)) A B
  have z2 := zipT_spec (fun (z : Duo ν × Duo ν) (o : Bool) => (z, o)) (List.zipWith (fun p q => (p, q)) A B) ((List.range' 0 L.length).map fun i => if i ∈ F₀ then false else true)
  have ev : (netOkT W T L A B).val = (List.range' 0 L.length).map fun i => if i ∈ F₀ ++ F₁.val then false else true := by
    simp only [netOkT, val_bind, val_toArrayL, ← hF₀, p1, z1.1, z2.1, ← hY, t1, val_mapL, ← hF₁, val_appendL, q1]
  rw [ev]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 ht => ?_⟩
    have hn : i ∉ F₀ ++ F₁.val := by
      intro hm
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, if_pos hm] at ht
      exact absurd ht (by simp)
    rw [List.mem_append, not_or] at hn
    refine ⟨keep i h1 hn.1, fun r hrT g1 g2 => ?_⟩
    simp only [List.get_eq_getElem] at g1 g2 ⊢
    have c := hc _ (List.getElem_mem h1)
    have e1 : (cl L[i]).lo.1 = L[i].r₁ := c.row₁
    have hb := (rect_feas.1 ((hL _ (List.getElem_mem h1)).2 L[i].r₁ L[i].c₁ ⟨⟨le_rfl, (hL _ (List.getElem_mem h1)).1.1⟩, le_rfl, (hL _ (List.getElem_mem h1)).1.2⟩)).1
    have hi' : i < I.length := I1 ▸ h1
    obtain ⟨y, hy, it⟩ := (forall_mem ((I2 i h1 hi').2 hn.1).2).2 r (List.mem_filter.2 ⟨e1 ▸ (hN.whole _ hb.1 (Int.lt_add_one_iff.1 hb.2) r).2 ⟨hr r hrT, g1, g2⟩, by simpa using hrT⟩)
    obtain ⟨hk, ek⟩ := List.getElem?_eq_some_iff.1 it.num
    have := r2 y.1 hk (i, y.2) (mem_gath.2 ⟨i, hi', (Nat.zero_add i).symm, hy⟩) hn.2
    rw [ek] at this
    have e2 : y.2.box.at_ = _ := funext it.box
    rw [← e2]; exact this
  · refine (marks_count _ _).trans ?_
    rw [List.length_append]; omega
  · have z1 := z1.2; have z2 := z2.2
    rw [List.length_zipWith] at z2
    have ec : (netOkT W T L A B).cost = (L.length + 1) + ((gatherT (splitsT L.toArray) T).cost + ((F₀.length + 4 * L.length + 5) + ((T.length + 1) + ((zipT (fun (p q : Duo ν) => (p, q)) A B).cost +
        ((zipT (fun (z : Duo ν × Duo ν) (o : Bool) => (z, o)) (List.zipWith (fun p q => (p, q)) A B) ((List.range' 0 L.length).map fun i => if i ∈ F₀ then false else true)).cost + ((traverseL (itemsT T.toArray) Y).cost + ((T.length + 1) + ((T.length + 1) +
          ((2 * (I.map List.length).sum + 2 * I.length + 1) + (F₁.cost + ((F₀.length + 1) + ((F₀ ++ F₁.val).length + 4 * L.length + 5)))))))))))) := by
      simp only [netOkT, cost_bind, val_bind, val_toArrayL, cost_toArrayL, ← hF₀, p1, p2, (zipT_spec _ _ _).1, ← hY, t1, val_mapL, cost_mapL, ← hF₁, val_appendL, cost_appendL, q2, b3, List.length_map]
    rw [ec, List.length_append]
    have m1 := min_le_left A.length B.length
    exact ok_price (by omega) s1 r1 s2 (by omega) (by omega) t2 sumI (by omega) (r3.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (κt + 3) (Nat.add_le_add_right tot T.length)) _) _) _))

end RangeLIS.Curve.Net
