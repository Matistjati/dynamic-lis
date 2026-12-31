import RangeLIS.Curve.PNet

/-!
# P6, "enumerate these group roles from event logs": the roles over a slot

**Paper:** `lem:row-screen`, `cor:row-long`.

`atGood`: one search in the cuts of a row and one child, for each level.  `price_16`: the form of (16) in the text.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Visit)
open DynLIS.CubeOuter (Price lg)
open Steps

theorem leastT_spec {cut : ℕ → ℤ} {c : ℤ} {g : ℕ} (hc : ∀ k < g, cut k ≤ cut (k + 1)) : ∀ (f l r : ℕ), l ≤ r → r ≤ g → r - l < 2 ^ f → (∀ k < l, cut k < c) → (r = g ∨ c ≤ cut r) →
    ((leastT cut c f l r).val ≤ g ∧ (∀ k < (leastT cut c f l r).val, cut k < c) ∧ ((leastT cut c f l r).val = g ∨ c ≤ cut (leastT cut c f l r).val)) ∧ (leastT cut c f l r).cost ≤ f + 1
  | 0, l, r, h1, h2, h3, h4, h5 => by
    obtain rfl : l = r := by rw [pow_zero] at h3; omega
    exact ⟨⟨h2, h4, h5⟩, le_rfl⟩
  | f + 1, l, r, h1, h2, h3, h4, h5 => by
    rw [pow_succ] at h3
    by_cases a : r ≤ l
    · obtain rfl : l = r := le_antisymm h1 a
      have ev : leastT cut c (f + 1) l l = (do tick; return l) := by simp only [leastT, ite_eq_left (le_refl l)]
      rw [ev]; exact ⟨⟨h2, h4, h5⟩, by simp⟩
    · by_cases b : c ≤ cut ((l + r) / 2)
      · have ev : leastT cut c (f + 1) l r = (do tick; leastT cut c f l ((l + r) / 2)) := by simp only [leastT, ite_eq_right a, ite_eq_left b]
        obtain ⟨i1, i2⟩ := leastT_spec hc f l ((l + r) / 2) (by omega) (by omega) (by omega) h4 (Or.inr b)
        rw [ev]; exact ⟨i1, by simp only [cost_bind, cost_tick]; omega⟩
      · have ev : leastT cut c (f + 1) l r = (do tick; leastT cut c f ((l + r) / 2 + 1) r) := by simp only [leastT, ite_eq_right a, ite_eq_right b]
        obtain ⟨i1, i2⟩ := leastT_spec hc f ((l + r) / 2 + 1) r (by omega) h2 (by omega) (fun k hk => (up_all (c := cut) hc (Nat.le_of_lt_succ hk) (by omega)).trans_lt (not_le.1 b)) h5
        rw [ev]; exact ⟨i1, by simp only [cost_bind, cost_tick]; omega⟩

theorem sublist_flatMap {α : Type} (f : ℕ → List α) : ∀ {L : List ℕ} {k : ℕ}, k ∈ L → (f k).Sublist (L.flatMap f)
  | x :: L, k, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap f h).trans (List.sublist_append_right _ _)

section

variable {cut a : ℕ → ℤ} {n₁ : ℤ} {id : ℕ → ℕ} {k : ℕ} {R : List Role}

theorem mem_withGroup {r : Role} : r ∈ withGroup cut a n₁ id k R ↔ (∃ k', k = k' + 1 ∧ r = roleOf cut a n₁ id k') ∨ r ∈ R := by
  cases k with
  | zero => exact ⟨Or.inr, fun h => h.elim (fun ⟨k', e, _⟩ => absurd e (by omega)) fun h => h⟩
  | succ k =>
    rw [withGroup, List.mem_cons]
    exact ⟨fun h => h.imp (fun h => ⟨k, rfl, h⟩) fun h => h, fun h => h.imp (fun ⟨k', e, h⟩ => by cases e; exact h) fun h => h⟩

theorem withGroup_nodup (h : R.Nodup) (h' : ∀ k', k = k' + 1 → roleOf cut a n₁ id k' ∉ R) : (withGroup cut a n₁ id k R).Nodup := by
  cases k with
  | zero => exact h
  | succ k => exact List.nodup_cons.2 ⟨h' k rfl, h⟩

end

variable {W : Field} {F : ℕ}

theorem Nest.Tight.width_pow {h f : ℕ} {N : Nest h} (hN : N.Tight F) (hF : F ≤ 2 ^ f) : N.width < 2 ^ f := by
  cases N with
  | zero => exact Nat.pos_of_ne_zero (by positivity)
  | row => exact lt_of_lt_of_le hN.1 hF

theorem at_spec {f : ℕ} (hF : F ≤ 2 ^ f) : ∀ {m : ℕ} (N : Nest m) {w y lo hi : ℤ}, N.Ok W w y lo hi → N.Below F → (N.roles.map Role.id).Nodup → N.width < 2 ^ f → ∀ c : ℤ,
    (N.atT f c).val.Nodup ∧ (∀ r, r ∈ (N.atT f c).val ↔ r ∈ N.roles ∧ r.Holds c) ∧ (N.atT f c).cost ≤ (f + 3) * m + 1
  | m, .zero, w, y, lo, hi, hN, hB, hi', hg, c => by
    have e : (Nest.zero : Nest m).atT f c = (do tick; return []) := by cases m <;> rfl
    rw [e]; exact ⟨.nil, fun r => by simp [Nest.roles], by simp⟩
  | m + 1, .row w' g cut a n₁ id kid, w, y, lo, hi, hN, hB, hi', hg, c => by
    have cs := hN.cuts
    have h4 := hN.2.2
    obtain ⟨⟨k1, k2, k3⟩, k4⟩ := leastT_spec (c := c) cs.cuts f 0 g (Nat.zero_le g) le_rfl hg (fun k hk => absurd hk (Nat.not_lt_zero k)) (Or.inl rfl)
    set k := (leastT cut c f 0 g).val with hk
    -- the roles of the other children do not contain the slot
    have other : ∀ k' ≤ g, ∀ r ∈ (kid k').roles, r.Holds c → k' = k ∧ c ≤ cut k := fun k' hk' r hr h => by
      obtain ⟨⟨b1, -, b3⟩, -⟩ := (h4 k' hk').role r hr
      have q2 : c ≤ cut k' := h.2.trans b3
      have q1 : west w cut k' < c := lt_of_le_of_lt b1 h.1
      have q3 : k ≤ k' := by by_contra z; exact absurd q2 (not_le.2 (k2 k' (by omega)))
      rcases Nat.lt_or_ge k k' with z | z
      · have q4 := cs.apart k k' z (by omega)
        rcases k3 with q | q
        · omega
        · omega
      · obtain rfl : k' = k := le_antisymm z q3
        exact ⟨rfl, q2⟩
    have group : ∀ k' < g, (roleOf cut a n₁ id k').Holds c → k' + 1 = k ∧ c ≤ cut k := fun k' hk' h => by
      have q1 : cut k' < c := h.1
      have q2 : c ≤ cut (k' + 1) := h.2
      have q3 : k ≤ k' + 1 := by by_contra z; exact absurd q2 (not_le.2 (k2 (k' + 1) (by omega)))
      rcases Nat.lt_or_ge k (k' + 1) with z | z
      · have q4 := up_all (c := cut) cs.cuts (Nat.le_of_lt_succ z) hk'.le
        rcases k3 with q | q <;> omega
      · have e : k' + 1 = k := le_antisymm z q3
        exact ⟨e, by rw [← e]; exact q2⟩
    have ev₀ : ((Nest.row w' g cut a n₁ id kid).atT f c).val = if cut k < c then [] else withGroup cut a n₁ id k ((kid k).atT f c).val := by
      rw [Nest.atT, val_bind, val_bind, ← hk, val_ite]; rfl
    have ec₀ : ((Nest.row w' g cut a n₁ id kid).atT f c).cost = 1 + ((leastT cut c f 0 g).cost + if cut k < c then 0 else ((kid k).atT f c).cost) := by
      rw [Nest.atT, cost_bind, cost_bind, ← hk]
      split_ifs <;> rfl
    by_cases b : cut k < c
    · rw [ev₀, ec₀, ite_eq_left b, ite_eq_left b]
      refine ⟨.nil, fun r => ⟨fun h => absurd h (List.not_mem_nil), fun h => ?_⟩, ?_⟩
      · rcases Nest.mem_roles_row.1 h.1 with ⟨k', hk', rfl⟩ | ⟨k', hk', hr⟩
        · exact absurd (group k' hk' h.2).2 (not_le.2 b)
        · exact absurd (other k' hk' r hr h.2).2 (not_le.2 b)
      · have : (f + 3) * (m + 1) = (f + 3) * m + (f + 3) := by ring
        omega
    · obtain ⟨i1, i2, i3⟩ := at_spec hF (kid k) (h4 k k1) (hB k k1).below (by
        have : (kid k).roles.Sublist (Nest.row w' g cut a n₁ id kid).roles := by
          rw [Nest.roles]
          exact (sublist_flatMap (fun k => (kid k).roles) (List.mem_range.2 (Nat.lt_succ_of_le k1))).trans (List.sublist_append_right _ _)
        exact hi'.sublist (this.map _)) ((hB k k1).width_pow hF) c
      have b' : c ≤ cut k := not_lt.1 b
      have kids : ∀ r, r ∈ ((kid k).atT f c).val → r ∈ (Nest.row w' g cut a n₁ id kid).roles ∧ r.Holds c := fun r h => by
        obtain ⟨h1, h2⟩ := (i2 r).1 h
        exact ⟨Nest.mem_roles_row.2 (Or.inr ⟨k, k1, h1⟩), h2⟩
      rw [ev₀, ec₀, ite_eq_right b, ite_eq_right b]
      have e9 : (f + 3) * (m + 1) = (f + 3) * m + (f + 3) := by ring
      refine ⟨withGroup_nodup i1 fun k' e h => ?_, fun r => ?_, by omega⟩
      · -- the same identifier twice
        have nd : (Nest.row w' g cut a n₁ id kid).roles.Nodup := List.Nodup.of_map _ hi'
        rw [Nest.roles, List.nodup_append'] at nd
        exact nd.2.2 (List.mem_map.2 ⟨k', List.mem_range.2 (by omega), rfl⟩) (List.mem_flatMap.2 ⟨k, List.mem_range.2 (Nat.lt_succ_of_le k1), ((i2 _).1 h).1⟩)
      · rw [mem_withGroup]
        constructor
        · rintro (⟨k', e, rfl⟩ | h)
          · exact ⟨Nest.mem_roles_row.2 (Or.inl ⟨k', by omega, rfl⟩), k2 k' (by omega), by rw [e] at b'; exact b'⟩
          · exact kids r h
        · rintro ⟨h, hc⟩
          rcases Nest.mem_roles_row.1 h with ⟨k', hk', rfl⟩ | ⟨k', hk', hr⟩
          · exact Or.inl ⟨k', (group k' hk' hc).1.symm, rfl⟩
          · have e := (other k' hk' r hr hc).1
            rw [e] at hr
            exact Or.inr ((i2 r).2 ⟨hr, hc⟩)

theorem atGood : AtGood := by
  intro W m f N w y lo hi n F hW hN hB hi' hg hF hf c
  obtain ⟨h1, h2, h3⟩ := at_spec hF N hN hB hi' hg c
  refine ⟨h1, h2, h3.trans ?_⟩
  have : (f + 3) * m ≤ 4 * (lg n + 2) * m := Nat.mul_le_mul_right _ (by omega)
  have e : 4 * (lg n + 2) * (m + 1) = 4 * (lg n + 2) * m + 4 * (lg n + 2) := by ring
  rw [e]; omega

/-- **(16) as in the text.** -/
theorem price_16 {X g m F b D S₁ S₂ : ℕ} (hF : 1 ≤ F) (hb : 1 ≤ b) :
    X * ((1 + g + m * F) * (b + D + 1)) + (S₁ + S₂) ≤ 2 * (m + 1) * (X * ((1 + g + F) * b + (1 + g + F ^ 2) * D) + S₁ + F * S₂) := by
  have h1 : F ≤ F ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : 1 + g + m * F ≤ (m + 1) * (1 + g + F) := by nlinarith [Nat.zero_le (m * g)]
  have h3 : S₂ ≤ F * S₂ := Nat.le_mul_of_pos_left _ hF
  have h4 : (1 + g + F) * (b + D + 1) ≤ 2 * ((1 + g + F) * b + (1 + g + F ^ 2) * D) := by
    calc _ ≤ (1 + g + F) * (2 * b + 2 * D) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((1 + g + F) * b + (1 + g + F) * D) := by ring
      _ ≤ _ := by gcongr
  have h5 : S₁ + S₂ ≤ 2 * (m + 1) * (S₁ + F * S₂) := (Nat.add_le_add_left h3 _).trans (Nat.le_mul_of_pos_left _ (by omega))
  calc _ ≤ X * ((m + 1) * (1 + g + F) * (b + D + 1)) + 2 * (m + 1) * (S₁ + F * S₂) := by gcongr
    _ = (m + 1) * (X * ((1 + g + F) * (b + D + 1))) + 2 * (m + 1) * (S₁ + F * S₂) := by ring
    _ ≤ (m + 1) * (X * (2 * ((1 + g + F) * b + (1 + g + F ^ 2) * D))) + 2 * (m + 1) * (S₁ + F * S₂) := by gcongr
    _ = _ := by ring

end RangeLIS.Curve.Pass
