import RangeLIS.PaperText.CTimeNew

/-! # Time, 4: the three trees of a copy as tables, and what is stored for a short window and for a layer

"For each short window a switch tree for `f(x)+T(x,z)`", "for each layer a first tree …, for the values `f(x)+a_i(x)`", "a second tree …, for the values
`w_i+b_i(z)`" (§"Probes", "What is stored"). The condition (eq:crossing) comes from `CLayer.lean`. The columns of a tree with columns `z` are numbered `0, …, β`;
the text has `[α,β]`. The difference is nothing: before `α` no row is feasible. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q : ℕ} {C : View Q} {W : ℕ × ℕ} {D q : ℕ}

/-- The switch tree of a short window: rows `x ∈ [α,β)` with `x+1 ∈ K`, columns `z`. -/
def shortTab (C : View Q) (W : ℕ × ℕ) : Tab ℕ := ⟨winRows C.K W, id, id, W.2 + 1, fun x z => (C.f x : ℤ) + T C.M C.P x z⟩

/-- The second tree of a layer: rows the pivots by their keys, columns `z`. -/
noncomputable def secondTab (C : View Q) (W : ℕ × ℕ) (D q : ℕ) : Tab (ℕ × ℕ) :=
  ⟨layer C.P0 W D q, Prod.snd, Prod.snd, W.2 + 1, fun p z => sndVal C.M C.P C.K C.f W z p⟩

/-- The number of the first pivot with a key `> x`, by binary search in the array of the pivots. -/
def firstPiv (L : Array (ℕ × ℕ)) (x : ℕ) : Steps ℕ := TreeAlg.searchS (fun j => do tick; return decide (x < L[j]!.2)) 0 L.size

/-- The first tree of a layer: rows `x`, columns the numbers `j` of the pivots `L[j]`; `x` is feasible if it is less than the key of the pivot. -/
def firstTab (C : View Q) (W : ℕ × ℕ) (L : Array (ℕ × ℕ)) : Tab ℕ :=
  ⟨winRows C.K W, id, fun x => (firstPiv L x).val, L.size, fun x j => fstVal C.P C.f L[j]! x⟩

/-- `L` lists the pivots of the layer by increasing key. -/
structure Listed (S : Finset (ℕ × ℕ)) (L : Array (ℕ × ℕ)) : Prop where
  sorted : ∀ i j, i < j → j < L.size → L[i]!.2 < L[j]!.2
  set : ∀ x, x ∈ S ↔ ∃ i < L.size, L[i]! = x

theorem Listed.mem {S : Finset (ℕ × ℕ)} {L : Array (ℕ × ℕ)} (h : Listed S L) {i : ℕ} (hi : i < L.size) : L[i]! ∈ S := (h.set _).2 ⟨i, hi, rfl⟩

theorem Listed.le {S : Finset (ℕ × ℕ)} {L : Array (ℕ × ℕ)} (h : Listed S L) {i j : ℕ} (hij : i ≤ j) (hj : j < L.size) : L[i]!.2 ≤ L[j]!.2 := by
  rcases hij.eq_or_lt with e | e
  · rw [e]
  · exact (h.sorted i j e hj).le

theorem Rows.listed {A : Tab (ℕ × ℕ)} {R : Array (ℕ × ℕ)} {J : Array ℕ} (h : Rows A R J) (hκ : A.κ = Prod.snd) : Listed A.Rs R :=
  ⟨fun i j hi hj => by have := h.sorted i j hi hj; rw [hκ] at this; exact this, h.set⟩

theorem firstPiv_spec {S : Finset (ℕ × ℕ)} {L : Array (ℕ × ℕ)} (h : Listed S L) (x : ℕ) {lam : ℕ} (hs : L.size ≤ 2 ^ lam) :
    (∀ j < L.size, (firstPiv L x).val ≤ j ↔ x < L[j]!.2) ∧ (firstPiv L x).cost ≤ 2 * lam + 3 := by
  obtain ⟨s1, s2⟩ := TreeAlg.searchS_spec (fun j => do tick; return decide (x < L[j]!.2)) 0 L.size 1 L.size (fun _ _ _ => by simp) (by omega)
  have hlog : Nat.log 2 L.size ≤ lam := (Nat.log_mono_right hs).trans (Nat.log_pow (by norm_num) lam).le
  constructor
  · intro j hj
    obtain ⟨-, b2, b3, b4⟩ := bsearch_spec (fun j => (do tick; return decide (x < L[j]!.2) : Steps Bool).val) (Nat.zero_le L.size) fun a b _ hab hb h1 => by
      simp only [val_bind, val_pure, decide_eq_true_iff] at h1 ⊢; exact h1.trans_le (h.le hab hb)
    unfold firstPiv; rw [s1]
    constructor
    · intro h1
      have := b3 (by omega)
      simp only [val_bind, val_pure, decide_eq_true_iff] at this
      exact this.trans_le (h.le h1 hj)
    · intro h1; by_contra h2
      have := b4 j (Nat.zero_le _) (not_le.1 h2)
      simp only [val_bind, val_pure, decide_eq_false_iff_not] at this
      exact this h1
  · unfold firstPiv; exact s2.trans (by have := Nat.mul_le_mul_right (1 + 1) (Nat.add_le_add_right hlog 1); omega)

theorem firstPiv_mono {S : Finset (ℕ × ℕ)} {L : Array (ℕ × ℕ)} (h : Listed S L) {x y : ℕ} (hxy : x ≤ y) : (firstPiv L x).val ≤ (firstPiv L y).val := by
  have hx := (firstPiv_spec h x (lam := L.size) (Nat.lt_two_pow_self).le).1
  have hy := (firstPiv_spec h y (lam := L.size) (Nat.lt_two_pow_self).le).1
  have b2 : ∀ x, (firstPiv L x).val ≤ L.size := fun x => by
    unfold firstPiv; rw [(TreeAlg.searchS_spec _ 0 L.size 1 L.size (fun _ _ _ => by simp) (by omega)).1]
    exact (bsearch_spec _ (Nat.zero_le L.size) fun a b _ hab hb h1 => by
      simp only [val_bind, val_pure, decide_eq_true_iff] at h1 ⊢; exact h1.trans_le (h.le hab hb)).2.1
  by_contra h1
  have h2 : (firstPiv L y).val < L.size := by have := b2 x; omega
  have := (hy _ h2).1 le_rfl
  exact h1 ((hx _ h2).2 (by omega))

/-! ## (eq:crossing) -/

theorem mem_winRows {K : Finset ℕ} {x : ℕ} : x ∈ winRows K W ↔ W.1 ≤ x ∧ x < W.2 ∧ x + 1 ∈ K := by
  simp only [winRows, mem_filter, mem_Ico]; tauto

theorem shortTab_ok (hC : IsView C) (hW : W.2 ≤ C.Y) : (shortTab C W).Ok where
  inj _ _ _ _ h := h
  mono _ _ _ _ h := h
  cross x _ y _ hxy j j' hj hj' hf := by
    change x < y at hxy; change j' < W.2 + 1 at hj'; change y ≤ j at hf
    have := short_crossing hC hxy.le hj.le hf (by omega)
    change (C.f x : ℤ) + T C.M C.P x j' + ((C.f y : ℤ) + T C.M C.P y j) ≤ (C.f x : ℤ) + T C.M C.P x j + ((C.f y : ℤ) + T C.M C.P y j'); linarith

theorem firstTab_ok (hC : IsView C) (hW : W.2 ≤ C.Y) {L : Array (ℕ × ℕ)} (hL : Listed (layer C.P0 W D q) L) : (firstTab C W L).Ok where
  inj _ _ _ _ h := h
  mono _ _ _ _ h := firstPiv_mono hL h
  cross x _ y _ hxy j j' hj hj' hf := by
    change x < y at hxy; change j' < L.size at hj'
    have h1 := ((firstPiv_spec hL y (lam := L.size) (Nat.lt_two_pow_self).le).1 j (by omega)).1 hf
    have := first_crossing hC (hL.mem (show j < L.size by omega)) (hL.mem hj') (hL.le hj.le hj') hxy.le h1 hW
    change fstVal C.P C.f L[j']! x + fstVal C.P C.f L[j]! y ≤ fstVal C.P C.f L[j]! x + fstVal C.P C.f L[j']! y
    unfold fstVal; linarith

theorem secondTab_ok (hC : IsView C) (hW : W.2 ≤ C.Y) : (secondTab C W D q).Ok where
  inj p hp p' hp' h := hC.P0.inj_key p (layer_pts hp).1 p' (layer_pts hp').1 h
  mono _ _ _ _ h := h
  cross p hp p' hp' hpp j j' hj hj' hf := by
    change p.2 < p'.2 at hpp; change j' < W.2 + 1 at hj'; change p'.2 ≤ j at hf
    have := second_crossing hC hp hp' hpp.le hj.le hf (by omega)
    change sndVal C.M C.P C.K C.f W j' p + sndVal C.M C.P C.K C.f W j p' ≤ sndVal C.M C.P C.K C.f W j p + sndVal C.M C.P C.K C.f W j' p'
    unfold sndVal; linarith

/-! ## What is stored, and the invariant -/

/-- **A short window**: the switch tree with its companion belongs to the present points, keys and profile. `K0` are the keys at the build. -/
def IsShort (C : View Q) (K0 : Finset ℕ) (W : ℕ × ℕ) (lam : ℕ) (S : Duo ℕ) : Prop := IsDuo (shortTab C W) (winRows K0 W) lam S

/-- What is stored for a layer: the first tree with its companion, the second tree. Its array of rows is the list of the pivots. -/
structure Lay where
  first : Duo ℕ
  second : Tr (ℕ × ℕ)

/-- **A layer**: the first tree with its companion and the second tree belong to the present points, keys and profile. -/
structure IsLay (C : View Q) (K0 : Finset ℕ) (W : ℕ × ℕ) (D q lam : ℕ) (L : Lay) : Prop where
  first : IsDuo (firstTab C W L.second.R) (winRows K0 W) lam L.first
  second : IsTr (secondTab C W D q) lam L.second

theorem IsLay.listed {K0 : Finset ℕ} {lam : ℕ} {L : Lay} (h : IsLay C K0 W D q lam L) : Listed (layer C.P0 W D q) L.second.R := h.second.rows.listed rfl

/-- The feasible rows for the pivot number `j` are the rows of the text: `x < p₂`. -/
theorem firstTab_best {L : Array (ℕ × ℕ)} {S : Finset (ℕ × ℕ)} (hL : Listed S L) {j : ℕ} (hj : j < L.size) {x : ℕ} :
    (firstTab C W L).Best j x ↔ BestIn (legRows C.K W L[j]!) (fstVal C.P C.f L[j]!) x := by
  have e : (firstTab C W L).Rs.filter (fun x => (firstTab C W L).jo x ≤ j) = legRows C.K W L[j]! := by
    unfold legRows; exact filter_congr fun x _ => (firstPiv_spec hL x (lam := L.size) (Nat.lt_two_pow_self).le).1 j hj
  unfold Tab.Best; rw [e]; exact Iff.rfl

/-- **"There are at most `S` of them"**: a companion has at most one row for each key that is new since the build. -/
theorem extra_le {A : Tab ℕ} {K K0 : Finset ℕ} {lam : ℕ} {F : Duo ℕ} (hA : A.Rs = winRows K W) (hκ : A.κ = id) (h : IsDuo A (winRows K0 W) lam F) :
    F.extra.length ≤ #(K \ K0) := by
  have hs := h.sorted; rw [hκ] at hs
  have nd : F.extra.Nodup := hs.imp fun h => ne_of_lt h
  rw [← List.toFinset_card_of_nodup nd]
  refine card_le_card_of_injOn (· + 1) (fun x hx => ?_) fun x _ y _ e => by simpa using e
  have hx := List.mem_toFinset.1 (mem_coe.1 hx)
  have h1 := (h.union x).2 (Or.inr hx); rw [hA] at h1
  have h2 := h.disj x hx
  have h1 := mem_filter.1 h1
  exact mem_coe.2 (mem_sdiff.2 ⟨h1.2, fun h3 => h2 (mem_filter.2 ⟨h1.1, h3⟩)⟩)

end RangeLIS.PaperText.Cube
