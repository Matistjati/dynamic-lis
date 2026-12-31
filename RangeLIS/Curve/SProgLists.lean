import RangeLIS.Curve.SProgDefs

/-!
# The screen of a product: its loops

**Paper:** `thm:two-dates`.

Values and prices of `traverseL`, `zipT`, `lastRowT`, `factorsT` (`factors_spec`: the flags of all factors add up), and the count of flags in a zipped list (`count_zip`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

variable {α β γ δ ε : Type}

/-! ### Lists -/

theorem each_spec (g : α → Steps β) {C : ℕ} (L : List α) (h : ∀ a ∈ L, (g a).cost ≤ C) : (traverseL g L).val = L.map (fun a => (g a).val) ∧ (traverseL g L).cost ≤ (C + 1) * (L.length + 1) := by
  refine ⟨val_traverseL g L, ?_⟩
  have h1 : (L.map fun a => (g a).cost).sum ≤ L.length * C := by
    have := List.sum_le_card_nsmul (L.map fun a => (g a).cost) C fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha
    rwa [List.length_map, smul_eq_mul] at this
  have h2 : (C + 1) * (L.length + 1) = L.length * C + L.length + C + 1 := by ring
  rw [cost_traverseL, h2]
  omega

theorem zipT_spec (g : α → β → γ) : ∀ (L : List α) (R : List β), (zipT g L R).val = List.zipWith g L R ∧ (zipT g L R).cost ≤ L.length + 1
  | [], R => ⟨by simp [zipT], by simp [zipT]⟩
  | a :: L, [] => ⟨by simp [zipT], by simp [zipT]⟩
  | a :: L, b :: R => by
    obtain ⟨h1, h2⟩ := zipT_spec g L R
    refine ⟨by simp only [zipT, val_bind, val_pure, List.zipWith_cons_cons, h1], ?_⟩
    simp only [zipT, cost_bind, cost_tick, cost_pure, List.length_cons]
    omega

theorem zip_maps (g : α → β → γ) (u : δ → α) (v : δ → β) (L : List δ) : List.zipWith g (L.map u) (L.map v) = L.map fun x => g (u x) (v x) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

theorem zip_left (g : α → β → γ) (u : δ → α) (L : List δ) (R : List β) : List.zipWith g (L.map u) R = List.zipWith (fun x => g (u x)) L R := by
  induction L generalizing R with
  | nil => rfl
  | cons a L ih => cases R with
    | nil => rfl
    | cons b R => simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- Two lists that agree by `A` give a zipped list with a property for each member. -/
theorem zip_all {A : α → β → Prop} {B : α → γ → Prop} {g : α → β → γ} {L : List α} {R : List β} (h : List.Forall₂ A L R) (hg : ∀ a ∈ L, ∀ b, A a b → B a (g a b)) : List.Forall₂ B L (List.zipWith g L R) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons (hg _ List.mem_cons_self _ h) (ih fun a ha => hg a (List.mem_cons_of_mem _ ha))

/-- Flags of a zipped list. -/
theorem count_zip {A : α → β → Prop} {g : α → β → γ} {p : γ → Bool} {q : α → Bool} {r : β → Bool} {L : List α} {R : List β} (h : List.Forall₂ A L R) (hg : ∀ a ∈ L, ∀ b, A a b → p (g a b) = true → q a = true ∨ r b = true) :
    (List.zipWith g L R).countP p ≤ L.countP q + R.countP r := by
  induction h with
  | nil => simp
  | @cons a b L R h _ ih =>
    have := ih fun a ha => hg a (List.mem_cons_of_mem _ ha)
    have h1 := hg a List.mem_cons_self b h
    simp only [List.zipWith_cons_cons, List.countP_cons]
    by_cases hp : p (g a b) = true
    · rcases h1 hp with h2 | h2 <;> simp only [hp, h2, if_true] <;> omega
    · rw [if_neg hp]; omega

theorem forall₂_maps {A : α → β → Prop} {u : δ → α} {L : List δ} {R : List β} (h : List.Forall₂ A (L.map u) R) : List.Forall₂ (fun x => A (u x)) L R := by
  rwa [List.forall₂_map_left_iff] at h

/-! ### The last row of a clipped box -/

theorem lastRow_spec {S : Shape} (mono : ∀ s t, S.Row s → S.Row t → s ≤ t → S.adm s ≤ S.adm t) {low : ℤ → Steps ℤ} {κ : ℕ} (hl : ∀ x, S.Row x → (low x).val = S.adm x ∧ (low x).cost ≤ κ) {y : ℤ} :
    ∀ (e : ℕ) (l h : ℤ), S.Row l → S.Row h → l ≤ h → h - l < 2 ^ e → S.adm l ≤ y →
      ((l ≤ (lastRowT low y e l h).val ∧ (lastRowT low y e l h).val ≤ h) ∧ S.adm (lastRowT low y e l h).val ≤ y ∧ ∀ x, (lastRowT low y e l h).val < x → x ≤ h → y < S.adm x) ∧ (lastRowT low y e l h).cost ≤ e * (κ + 1) + 1
  | 0, l, h, _, _, h1, h2, h3 => by
    have : l = h := by norm_num at h2; omega
    subst this
    simp only [lastRowT, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨⟨⟨le_rfl, le_rfl⟩, h3, fun x h4 h5 => by omega⟩, by omega⟩
  | e + 1, l, h, rl, rh, h1, h2, h3 => by
    have ec : (e + 1) * (κ + 1) = e * (κ + 1) + (κ + 1) := by ring
    have ep : (2 : ℤ) ^ (e + 1) = 2 * 2 ^ e := by ring
    unfold lastRowT
    by_cases hh : h ≤ l
    · have : l = h := by omega
      subst this
      simp only [val_bind, val_pure, cost_bind, cost_tick, if_pos hh]
      exact ⟨⟨⟨le_rfl, le_rfl⟩, h3, fun x h4 h5 => by omega⟩, by simp only [cost_pure]; omega⟩
    · have rm : S.Row ((l + h + 1) / 2) := ⟨by have := rl.1; omega, by have := rh.2; omega⟩
      obtain ⟨g1, g2⟩ := hl _ rm
      simp only [val_bind, cost_bind, cost_tick, if_neg hh, g1]
      by_cases hy : S.adm ((l + h + 1) / 2) ≤ y
      · simp only [if_pos hy]
        obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := lastRow_spec mono hl e ((l + h + 1) / 2) h rm rh (by omega) (by omega) hy
        exact ⟨⟨⟨by omega, a2⟩, a3, a4⟩, by omega⟩
      · simp only [if_neg hy]
        have rm' : S.Row ((l + h + 1) / 2 - 1) := ⟨by have := rl.1; omega, by have := rh.2; omega⟩
        obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := lastRow_spec mono hl e l ((l + h + 1) / 2 - 1) rl rm' (by omega) (by omega) h3
        refine ⟨⟨⟨a1, by omega⟩, a3, fun x h4 h5 => ?_⟩, by omega⟩
        by_cases h6 : x ≤ (l + h + 1) / 2 - 1
        · exact a4 x h4 h6
        · have := mono ((l + h + 1) / 2) x rm ⟨by have := rm.1; omega, by have := rh.2; omega⟩ (by omega)
          omega

/-! ### All factors -/

variable {ν : Type}

/-- The place of a list at the factor `k`: paths `p`, `q` of the lower and the upper corner with their notes `s`, `t`. -/
def placeAt (p q : Bool → ℕ → ℤ) (s t : Bool → ℕ → ν) (k : ℕ) : Case ν := ⟨.of (shade p q k), .of fun d => .of fun e => if e then t d k else s d k⟩

/-- The rest of two pairs of paths, from cut `k` on, with `m` factors to go. -/
def cutsAt (p q : Bool → ℕ → ℤ) (s t : Bool → ℕ → ν) (k m : ℕ) : Cuts ν := ⟨.of fun d => (List.range' k (m + 1)).map (p d), .of fun d => (List.range' k (m + 1)).map (q d), .of fun d => (List.range' k m).map (s d), .of fun d => (List.range' k m).map (t d)⟩

theorem cuts_case [Inhabited ν] (p q : Bool → ℕ → ℤ) (s t : Bool → ℕ → ν) (k m : ℕ) : (cutsAt p q s t k (m + 1)).case = placeAt p q s t k := rfl

theorem cuts_next (p q : Bool → ℕ → ℤ) (s t : Bool → ℕ → ν) (k m : ℕ) : (cutsAt p q s t k (m + 1)).next = cutsAt p q s t (k + 1) m := rfl

variable [Inhabited ν] {W : Walker ν} {f : ℕ → Factor} {n : ℕ} {S : Shape} {D : Bool → Mat} {can : Bool → ℤ × ℤ → ℕ → ℤ} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {N : ℕ → ℕ} {κ ρ : ℕ} {τ : ℕ → ℕ}

/-- **All factors**: a box whose bit stays `true` has passed at all factors, and the failures add up. -/
theorem factors_spec (hW : ∀ k < n, TestGood f Note k (W.test k) (N k) κ (τ k)) {L : List α} (p q : α → Bool → ℕ → ℤ) (s t : α → Bool → ℕ → ν) (ok' : ∀ a ∈ L, ∀ k < n, (placeAt (p a) (q a) (s a) (t a) k).Ok f Note k)
    (ord : L.Pairwise fun a b => ∀ k ≤ n, ∀ d, q a d k ≤ p b d k) : ∀ (m k : ℕ) (ok : List Bool), k + m = n → List.Forall₂ (fun a t => t = true → ∀ i < k, Test (f i) (shade (p a) (q a) i)) L ok →
      let r := factorsT W m k (L.map fun a => cutsAt (p a) (q a) (s a) (t a) k m) ok
      List.Forall₂ (fun a t => t = true → ∀ i < n, Test (f i) (shade (p a) (q a) i)) L r.val ∧ r.val.countP (fun t => !t) ≤ ok.countP (fun t => !t) + ∑ i ∈ Finset.range m, N (k + i) ∧
        r.cost ≤ m * ((κ + 4) * (L.length + 1)) + (∑ i ∈ Finset.range m, τ (k + i)) + 1
  | 0, k, ok, hk, h => by
    simp only [factorsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, Finset.range_zero, Finset.sum_empty]
    have : k = n := by omega
    exact ⟨this ▸ h, by omega, by omega⟩
  | m + 1, k, ok, hk, h => by
    have kn : k < n := by omega
    have e1 : (L.map fun a => cutsAt (p a) (q a) (s a) (t a) k (m + 1)).map Cuts.case = L.map fun a => placeAt (p a) (q a) (s a) (t a) k := by rw [List.map_map]; rfl
    have e2 : (L.map fun a => cutsAt (p a) (q a) (s a) (t a) k (m + 1)).map Cuts.next = L.map fun a => cutsAt (p a) (q a) (s a) (t a) (k + 1) m := by rw [List.map_map]; rfl
    obtain ⟨t1, t2, t3⟩ := hW k kn (L.map fun a => placeAt (p a) (q a) (s a) (t a) k)
      (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact ok' a ha k kn)
      (List.pairwise_map.2 (ord.imp fun {a b} h d => by simp only [placeAt, StoredPair.of_at]; exact ⟨h k kn.le d, h (k + 1) kn d⟩))
    have t1 : List.Forall₂ (fun a t => t = true → Test (f k) (shade (p a) (q a) k)) L (W.test k (L.map fun a => placeAt (p a) (q a) (s a) (t a) k)).val := (forall₂_maps t1).imp fun a t h ht => by have := h ht; rwa [placeAt, StoredPair.of_fun] at this
    obtain ⟨z1, z2⟩ := zipT_spec (fun a b => a && b) ok (W.test k (L.map fun a => placeAt (p a) (q a) (s a) (t a) k)).val
    have both : ∀ {L : List α} {ok t : List Bool}, List.Forall₂ (fun a t => t = true → ∀ i < k, Test (f i) (shade (p a) (q a) i)) L ok → List.Forall₂ (fun a t => t = true → Test (f k) (shade (p a) (q a) k)) L t →
        List.Forall₂ (fun a t => t = true → ∀ i < k + 1, Test (f i) (shade (p a) (q a) i)) L (List.zipWith (fun a b => a && b) ok t) ∧ (List.zipWith (fun a b => a && b) ok t).countP (fun t => !t) ≤ ok.countP (fun t => !t) + t.countP fun t => !t := by
      intro L ok t h h'
      induction h generalizing t with
      | nil => cases h'; exact ⟨List.Forall₂.nil, by simp⟩
      | @cons a b L ok h _ ih =>
        cases h' with
        | @cons _ c _ t g1 g2 =>
          obtain ⟨i1, i2⟩ := ih g2
          refine ⟨List.Forall₂.cons (fun hb i hi => ?_) i1, ?_⟩
          · rw [Bool.and_eq_true] at hb
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
            · exact h hb.1 i hi
            · exact g1 hb.2
          · simp only [List.zipWith_cons_cons, List.countP_cons]
            cases b <;> cases c <;> simp <;> omega
    obtain ⟨b1, b2⟩ := both h t1
    obtain ⟨r1, r2, r3⟩ := factors_spec hW p q s t ok' ord m (k + 1) _ (by omega) b1
    have hl := h.length_eq
    simp only [factorsT, val_bind, val_mapL, e1, e2, z1, cost_bind, cost_tick, cost_mapL, List.length_map]
    rw [List.length_map] at t3
    have s1 : ∑ i ∈ Finset.range (m + 1), N (k + i) = N k + ∑ i ∈ Finset.range m, N (k + 1 + i) := by
      rw [Finset.sum_range_succ', add_comm, Nat.add_zero]; exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Nat.add_right_comm, Nat.add_assoc])
    have s2 : ∑ i ∈ Finset.range (m + 1), τ (k + i) = τ k + ∑ i ∈ Finset.range m, τ (k + 1 + i) := by
      rw [Finset.sum_range_succ', add_comm, Nat.add_zero]; exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Nat.add_right_comm, Nat.add_assoc])
    have s3 : (m + 1) * ((κ + 4) * (L.length + 1)) = m * ((κ + 4) * (L.length + 1)) + (κ * (L.length + 1) + 4 * (L.length + 1)) := by ring
    exact ⟨r1, by omega, by omega⟩

/-! ### The lists that a path call returns -/

/-- A list is the table of its members. -/
theorem list_tab (l : List ν) : l = (List.range' 0 l.length).map fun k => l.getD k default := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h1]

/-- Three lists that belong together, as one. -/
theorem three {A : α → β → Prop} {B : α → γ → Prop} {L : List α} {P : List β} {Q : List γ} (h : List.Forall₂ A L P) (h' : List.Forall₂ B L Q) :
    ∃ Z : List (α × β × γ), (Z.map (fun z => z.1) = L ∧ Z.map (fun z => z.2.1) = P ∧ Z.map (fun z => z.2.2) = Q) ∧ ∀ z ∈ Z, A z.1 z.2.1 ∧ B z.1 z.2.2 := by
  induction h generalizing Q with
  | nil => cases h'; exact ⟨[], ⟨rfl, rfl, rfl⟩, by simp⟩
  | @cons a b L P h _ ih =>
    cases h' with
    | @cons _ c _ Q g1 g2 =>
      obtain ⟨Z, ⟨h1, h2, h3⟩, h4⟩ := ih g2
      refine ⟨(a, b, c) :: Z, ⟨by simp [h1], by simp [h2], by simp [h3]⟩, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨h, g1⟩
      · exact h4 z hz

/-- A zipped list whose members do not depend on more than the first list. -/
theorem zip_const {A : α → β → Prop} {B : α → γ → Prop} {g : β → γ → δ} {w : α → δ} {L : List α} {P : List β} {Q : List γ} (h : List.Forall₂ A L P) (h' : List.Forall₂ B L Q) (hg : ∀ a b c, A a b → B a c → g b c = w a) : List.zipWith g P Q = L.map w := by
  induction h generalizing Q with
  | nil => rfl
  | @cons a b L P h _ ih =>
    cases h' with
    | cons g1 g2 => rw [List.zipWith_cons_cons, List.map_cons, ih g2, hg _ _ _ h g1]

end RangeLIS.Curve
