import RangeLIS.Curve.USFeed

/-!
# The searches of one flat term: birth, event, new family

**Paper:** `lem:joint`, `lem:layer-solvers`.

P1: "for an ordinary or low term, it is the latest date with stored entries.  Require the number of earlier local events back to `v` to be `≲ P_C`"; O4 for artificial names: the reference is the birth.
The proofs of the single steps are in `UFLife.lean`; here the hypotheses come from a `FlatTale`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ topOf unitsOf)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

variable {x : Desk₀} {φ : Fam} {W : Ind.Truth} {I : Ind.Place} {n S κ₀ K κ κ' A N D E π π₀ a b d : ℕ} {Λ : ℤ} {C : Term} {J : FlatTale} {ev : ℕ → ℕ} {Φ : ℕ → Mat} {c : Flat}

/-- The slab of a flat term. -/
def FlatTale.slab (J : FlatTale) (φ : Fam) (d : ℕ) : Slab := ⟨φ.n₀, φ.n₁, J.z.r₁, J.z.r₂, J.z.c₁, J.z.c₂, d⟩

/-- What may be a reference at the key `k` under real names. -/
def FlatTale.Near (J : FlatTale) (ev : ℕ → ℕ) (A k v : ℕ) : Prop := (J.u ≤ v ∧ v ≤ k / 2) ∧ evs ev v (k / 2) ≤ A

/-- **Real names**: the versions are right on the keys `a … b`, and the reference in use is the latest that was offered after an event. -/
def FlatIs (c : Flat) (J : FlatTale) (φ : Fam) (ev : ℕ → ℕ) (ext : ℤ) (Φ : ℕ → Mat) (A d a b N n κ : ℕ) : Prop := c.Is (J.slab φ d) ext Φ J.R (J.Near ev A) a b N n κ ∧ c.ref = topOf ev J.last J.u (b / 2)

/-- **Artificial names**: one version, with the birth as its reference. -/
def FlatKin (c : Flat) (J : FlatTale) (φ : Fam) (ext : ℤ) (g : Mat) (d a b N n κ : ℕ) : Prop := c.Is (J.slab φ d) ext (fun _ => g) J.R (fun _ v => v = J.u) a b N n κ

/-! ### Dates without an event -/

theorem evs_add (ev : ℕ → ℕ) {s t u : ℕ} (h1 : s ≤ t) (h2 : t ≤ u) : evs ev s u = evs ev s t + evs ev t u := (Finset.sum_Ico_consecutive ev h1 h2).symm

theorem evs_zero {ev : ℕ → ℕ} {s t : ℕ} (h : ∀ v, s ≤ v → v < t → ev v = 0) : evs ev s t = 0 := Finset.sum_eq_zero fun v hv => h v (Finset.mem_Ico.1 hv).1 (Finset.mem_Ico.1 hv).2

theorem evs_anti (ev : ℕ → ℕ) {s t u : ℕ} (h : s ≤ t) : evs ev t u ≤ evs ev s u := Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left h)

theorem FlatTale.Near.wait {k v b : ℕ} (h : J.Near ev A b v) (hk : b ≤ k) (no : ∀ t, b / 2 ≤ t → t < k / 2 → ev t = 0) : J.Near ev A k v := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hd : b / 2 ≤ k / 2 := Nat.div_le_div_right hk
  exact ⟨⟨h1, h2.trans hd⟩, by rw [evs_add ev h2 hd, evs_zero no]; exact h3⟩

theorem topOf_wait {last : ℕ → ℕ} {u s t : ℕ} (h : s ≤ t) (hu : u ≤ s) (no : ∀ v, s ≤ v → v < t → ev v = 0) : topOf ev last u t = topOf ev last u s := by
  unfold topOf
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    by_contra k
    rcases h3 with h3 | h3
    · omega
    · have := no (v - 1) (by omega) (by omega); omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2.trans h⟩, h3⟩

theorem topOf_next {last : ℕ → ℕ} {u t : ℕ} (hu : u ≤ t) (h : 1 ≤ ev t) : topOf ev last u (t + 1) = max (last (t + 1)) (topOf ev last u t) := by
  unfold topOf
  have e : (Finset.Icc u (t + 1)).filter (fun v => v = u ∨ 1 ≤ ev (v - 1)) = insert (t + 1) ((Finset.Icc u t).filter fun v => v = u ∨ 1 ≤ ev (v - 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases h2.eq_or_lt with k | k
      · exact Or.inl k
      · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨by omega, le_rfl⟩, Or.inr (by simpa using h)⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
  rw [e, Finset.sup_insert]

theorem topOf_self {last : ℕ → ℕ} (u : ℕ) : topOf ev last u u = last u := by
  unfold topOf
  have e : (Finset.Icc u u).filter (fun v => v = u ∨ 1 ≤ ev (v - 1)) = {u} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩; omega
    · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, Or.inl rfl⟩
  rw [e, Finset.sup_singleton]

/-- **Nothing changes for the term** until the key `b'`. -/
theorem FlatIs.wait {ext : ℤ} (h : FlatIs c J φ ev ext Φ A d a b N n κ) (hu : J.u ≤ a / 2) {b' : ℕ} (hb : b ≤ b') (no : ∀ t, b / 2 ≤ t → t < b' / 2 → ev t = 0) (hΦ : ∀ k, b < k → k ≤ b' → SameOn J.z φ (Φ k) (Φ b)) : FlatIs c J φ ev ext Φ A d a b' N n κ := by
  have ab : a ≤ b := KeyLine.span h.1
  exact ⟨h.1.wait' hb (fun k v k1 k2 hv => hv.wait k1.le fun t t1 t2 => no t t1 (by omega)) hΦ, by rw [h.2, topOf_wait (by omega) (by omega) no]⟩

theorem FlatKin.wait {ext : ℤ} {g : Mat} (h : FlatKin c J φ ext g d a b N n κ) {b' : ℕ} (hb : b ≤ b') : FlatKin c J φ ext g d a b' N n κ :=
  Flat.Is.wait' h hb (fun _ _ _ _ hv => hv) fun _ _ _ _ _ _ => rfl

/-! ### The facts at one date -/

theorem FlatTale.Ok.facts (hJ : J.Ok I.d I.e ev n A E) (h : φ.Ok I n S π) (hd : d ≤ lg n + 1 ∧ J.z.r₂ - J.z.r₁ < 2 ^ d) {t : ℕ} (h1 : J.u ≤ t) (h2 : t ≤ E) : FlatFacts (J.slab φ d) J.a J.b (J.Z t) (J.R t) n where
  slab := ⟨⟨h.names.1, h.names.2⟩, ⟨hJ.box.2.1.1, hJ.box.2.1.2, hd.2⟩, hJ.box.2.2.1, hd.1⟩
  box := hJ.box.2.2.2
  width := hJ.width
  points := hJ.points t h1 h2
  score := hJ.score t h1 h2

theorem flat_weights (hJ : J.Ok I.d I.e ev n A E) (h : φ.Ok I n S π) {ext : ℤ} (hs : 2 * (n : ℤ) < ext ∧ ext + n < Λ) : FlatNames (J.slab φ d) (wts φ Λ J.z.r₁ π) (fun i => termClip J.z.r₁ J.z.r₂ (φ.lo i)) Λ ext n := by
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩ := hJ.box
  have he : J.z.r₂ ≤ I.e := by omega
  exact ⟨(rooted_same (J.slab φ d) _ _).symm.rising (steep_rising h (by omega) he), fun i i1 i2 => steep_bent h ⟨b3, he⟩ (Int.natCast_nonneg _) (by omega) (by omega) ⟨i1, i2⟩ _, fun i k h1 h2 h3 => termClip_mono h h1 h2 h3⟩

/-! ### The three calls -/

theorem sizeT_spec : ∀ k w : ℕ, w < 2 ^ k → w < 2 ^ (sizeT k w).val ∧ ((sizeT k w).val = 0 ∨ 2 ^ ((sizeT k w).val - 1) ≤ w) ∧ (sizeT k w).cost ≤ k + 1
  | 0, w, h => ⟨by simpa [sizeT] using h, Or.inl (by simp [sizeT]), by simp [sizeT]⟩
  | k + 1, w, h => by
    by_cases c : w = 0
    · subst c; exact ⟨by simp [sizeT], Or.inl (by simp [sizeT]), by simp [sizeT]⟩
    · obtain ⟨h1, h2, h3⟩ := sizeT_spec k (w / 2) (by rw [pow_succ] at h; omega)
      have e1 : (sizeT (k + 1) w).val = (sizeT k (w / 2)).val + 1 := by simp only [sizeT, c, if_false, val_bind, val_pure]
      have e2 : (sizeT (k + 1) w).cost = 1 + (sizeT k (w / 2)).cost := by simp only [sizeT, c, if_false, cost_bind, cost_tick, cost_pure, Nat.add_zero]
      rw [e1, e2]
      refine ⟨by rw [pow_succ]; omega, Or.inr ?_, by omega⟩
      rw [Nat.add_sub_cancel]
      rcases h2 with h2 | h2
      · rw [h2]; omega
      · rcases Nat.eq_zero_or_pos (sizeT k (w / 2)).val with z | z
        · rw [z]; omega
        · obtain ⟨r, hr⟩ : ∃ r, (sizeT k (w / 2)).val = r + 1 := ⟨_, (Nat.sub_add_cancel z).symm⟩
          rw [hr, Nat.add_sub_cancel] at h2
          rw [hr, pow_succ]; omega

/-- **The birth of a flat term**: `last` is the birth itself.  First line: what both kinds of names need. -/
theorem item_flat {P : Price} (hP : FlatPickGood P) (hκ : P.unit n κ ≤ κ' ∧ κ ≤ κ') (hJ : J.Ok I.d I.e ev n A E) (hT : FlatTells x.kit C J K D) (hL : LentOk x φ W I n S κ₀ Λ π) (hK : K ≤ κ ∧ 4 * κ₀ ≤ κ) (hs : 2 * (n : ℤ) < x.kit.ext ∧ x.kit.ext + n < Λ)
    (hb : n < 2 ^ x.kit.b) (hu : J.u = D ∧ D ≤ E) (real : Bool) {V : ℕ → ℕ → Prop} (hV : V (keyOf π D) D) (hΦ : Φ (keyOf π D) = wts φ Λ J.z.r₁ π) :
    ∃ c d, (itemT x real π D N C).val = .flat c ∧ (d ≤ lg n + 1 ∧ J.z.r₂ - J.z.r₁ < 2 ^ d) ∧ c.Is (J.slab φ d) x.kit.ext Φ J.R V (keyOf π D) (keyOf π D) N n κ' ∧ c.ref = J.last D ∧ J.last D = D ∧
      (itemT x real π D N C).cost ≤ P.unit n κ * (flatNeed (J.slab φ d) (J.Z D) (J.R D) + 1) + Log.price.1.unit N 0 + K + x.kit.b + 2 := by
  obtain ⟨w1, w2⟩ := hJ.box.2.1
  obtain ⟨g1, g2, g3⟩ := sizeT_spec x.kit.b (J.z.r₂ - J.z.r₁).toNat (by omega)
  set d := (sizeT x.kit.b (J.z.r₂ - J.z.r₁).toNat).val with ed
  have hd : d ≤ lg n + 1 ∧ J.z.r₂ - J.z.r₁ < 2 ^ d := by
    refine ⟨?_, by have : ((J.z.r₂ - J.z.r₁).toNat : ℤ) < ((2 ^ d : ℕ) : ℤ) := Int.ofNat_lt.2 g1; push_cast at this; omega⟩
    rcases g2 with g2 | g2
    · omega
    · have : d - 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (g2.trans (by omega))
      unfold DynLIS.CubeOuter.lg; omega
  obtain ⟨⟨l1, l2⟩, l3⟩ := hJ.last D hu.1.le hu.2
  have lD : J.last D = D := by omega
  obtain ⟨t1, t2, t3⟩ := hT.last D hu.1.le le_rfl
  rw [lD] at t1 t3
  have rf := hL.reads (C := C) (by rw [hT.dom]; exact hJ.box.2.1.1) (by rw [hT.dom]; have := hJ.box; omega)
  rw [hT.dom] at rf
  have eX : flatSlab x C d = J.slab φ d := by unfold flatSlab FlatTale.slab; rw [hT.dom, hL.right.names.1, hL.right.names.2]
  obtain ⟨c1, ⟨-, c2⟩, c3⟩ := flatBirth_is' (N := N) (a := keyOf π D) (v := D) (Φ := Φ) (Sc := J.R) (V := V) (f := weightsT x π C) (r := x.kit.kept C D) (low := clipsT x C) (pts := x.kit.pts C D) (lo := fun i => termClip J.z.r₁ J.z.r₂ (φ.lo i)) hP hκ (hJ.facts hL.ok hd hu.1.le hu.2)
    (by rw [hΦ]; exact flat_weights hJ hL.ok hs) hV (fun i y f => by rw [hΦ]; exact ⟨(rf i y f).1, (rf i y f).2.trans hK.2⟩) (fun i y f => ⟨(t3 i y f).1, (t3 i y f).2.trans hK.1⟩)
    (fun i i1 i2 => by obtain ⟨a1, a2⟩ := hL.clips C i1 i2; exact ⟨by rw [a1, hT.dom], by omega⟩) (fun k => by obtain ⟨a1, a2⟩ := hT.pts k D hu.1.le le_rfl; exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ hK.1)⟩)
  have e1 : (itemT x real π D N C).val = .flat (flatBirthT N (keyOf π D) D (J.slab φ d) (weightsT x π C) (clipsT x C) (x.kit.kept C D) (x.kit.pts C D) x.kit.ext).val := by simp only [itemT, val_bind, hT.high, Bool.false_eq_true, if_false, t1, hT.dom, ← ed, eX, val_pure]
  have e2 : (itemT x real π D N C).cost = 1 + ((x.kit.last C D).cost + ((sizeT x.kit.b (J.z.r₂ - J.z.r₁).toNat).cost + (flatBirthT N (keyOf π D) D (J.slab φ d) (weightsT x π C) (clipsT x C) (x.kit.kept C D) (x.kit.pts C D) x.kit.ext).cost)) := by simp only [itemT, cost_bind, val_bind, hT.high, Bool.false_eq_true, if_false, t1, hT.dom, ← ed, eX, cost_pure, cost_tick, Nat.add_zero]
  exact ⟨_, d, e1, hd, c1, c2.trans lD.symm, lD, by rw [e2]; omega⟩

/-- **After an event in the span** at the present date `D`; `π₀` is the present period, `π` the one that the state reads. -/
theorem move_flat {P : Price} (hP : FlatPickGood P) (hκ : P.unit n κ ≤ κ' ∧ κ ≤ κ') (hJ : J.Ok I.d I.e ev n A E) (hT : FlatTells x.kit C J K D) (hL : LentOk x φ W I n S κ₀ Λ π) (hL₀ : φ.Ok I n S π₀) (hK : K ≤ κ ∧ 4 * κ₀ ≤ κ) (hs : 2 * (n : ℤ) < x.kit.ext ∧ x.kit.ext + n < Λ)
    (hd : d ≤ lg n + 1 ∧ J.z.r₂ - J.z.r₁ < 2 ^ d) (hE : D ≤ E) (h : FlatIs c J φ ev x.kit.ext Φ A d a b N n κ') (hb : b < 2 * D ∧ J.u ≤ a / 2) (room : 2 * D ≤ N) (no : ∀ t, b / 2 ≤ t → t + 1 < D → ev t = 0) (yes : 1 ≤ ev (D - 1))
    (hΦ : ∀ k, b < k → k ≤ 2 * D → SameOn J.z φ (Φ k) (Φ b)) (hw : SameOn J.z φ (wts φ Λ J.z.r₁ π) (Φ b)) (h0 : Φ b = wts φ Λ J.z.r₁ π₀) :
    ∃ c', (moveItemT x π D C (.flat c)).val = .flat c' ∧ FlatIs c' J φ ev x.kit.ext Φ A d a (2 * D) N n κ' ∧
      (moveItemT x π D C (.flat c)).cost ≤ κ + 2 * Log.price.1.unit N 0 + if topOf ev J.last J.u (D - 1) < J.last D then P.unit n κ * (flatNeed (J.slab φ d) (J.Z (J.last D)) (J.R (J.last D)) + 1) else 0 := by
  have ab : a ≤ b := KeyLine.span h.1
  have uD : J.u ≤ D := by omega
  have dt : 2 * D / 2 = D := by omega
  obtain ⟨⟨l1, l2⟩, l3⟩ := hJ.last D uD hE
  obtain ⟨t1, t2, t3⟩ := hT.last D uD le_rfl
  have size := KeyLine.room h.1
  have rf := hL.reads (C := C) (by rw [hT.dom]; exact hJ.box.2.1.1) (by rw [hT.dom]; have := hJ.box; omega)
  rw [hT.dom] at rf
  obtain ⟨c1, ⟨-, c2⟩, c3⟩ := h.1.move' (s := 2 * D) (v := J.last D) (last := x.kit.last C D) (f := weightsT x π C) (r := x.kit.kept C) (low := clipsT x C) (pts := x.kit.pts C) (lo := fun i => termClip J.z.r₁ J.z.r₂ (φ.lo i)) hP hκ hb.1 (by omega)
    (fun k v k1 k2 hv => hv.wait k1.le fun t t1 t2 => no t t1 (by omega)) hΦ ⟨t1, t2.trans hK.1⟩ (by unfold FlatTale.Near; rw [dt]; exact ⟨⟨l1, l2⟩, l3⟩)
    (fun v hv k => by obtain ⟨⟨v1, v2⟩, -⟩ := hv; unfold FlatTale.Near; rw [dt]; exact ⟨⟨v1, by omega⟩, (evs_anti ev k).trans l3⟩) (hJ.facts hL.ok hd l1 (l2.trans hE)) (by rw [h0]; exact flat_weights hJ hL₀ hs)
    (fun i y f => ⟨(rf i y f).1.trans (hw i y f), (rf i y f).2.trans hK.2⟩) (fun i y f => ⟨(t3 i y f).1, (t3 i y f).2.trans hK.1⟩)
    (fun i i1 i2 => by obtain ⟨a1, a2⟩ := hL.clips C i1 i2; exact ⟨by rw [a1, hT.dom], by omega⟩) (fun k => by obtain ⟨a1, a2⟩ := hT.pts k _ l1 l2; exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ hK.1)⟩)
  have rb : c.ref = topOf ev J.last J.u (D - 1) := by rw [h.2, topOf_wait (show b / 2 ≤ D - 1 by omega) (by omega) fun v v1 v2 => no v v1 (by omega)]
  refine ⟨_, rfl, ⟨c1, ?_⟩, ?_⟩
  · have e := topOf_next (last := J.last) (u := J.u) (t := D - 1) (by omega) yes
    rw [show D - 1 + 1 = D by omega] at e
    rw [c2, rb, dt]; exact e.symm
  · rw [rb] at c3
    exact (le_of_eq (by simp only [moveItemT, cost_bind, cost_pure, Nat.add_zero])).trans c3

/-- **A new family at a flat term**: `≲ 1 +` the number of changes that cut it. -/
theorem feed_flat {P : Price} (hP : JointGood P) (hJ : J.Ok I.d I.e ev n A E) (hT : FlatTells x.kit C J K D) (h1 : LentOk x φ W I n S κ₀ Λ D) (hΛ : 1 ≤ Λ) (hK : 4 * κ₀ ≤ κ) {ext : ℤ} (h : FlatIs c J φ ev ext Φ A d a (2 * D) N n κ) (room : 2 * D < N)
    (h0 : LentOk x φ W I n S κ₀ Λ π) (hw : SameOn J.z φ (wts φ Λ J.z.r₁ π) (Φ (2 * D))) (hw' : SameOn J.z φ (Φ (2 * D + 1)) (wts φ Λ J.z.r₁ D)) {V : List Shift} (hV : ∀ v ∈ V, φ.n₀ ≤ v.1 ∧ v.1 ≤ φ.n₁)
    (hf : ∀ i y, (full φ.n₀ φ.n₁ J.z.r₁ J.z.r₂).Feas i y → Φ (2 * D + 1) i y = Φ (2 * D) i y + nameLine V i y) :
    ∃ c', (feedItemT x π D C V (.flat c)).val = .flat c' ∧ FlatIs c' J φ ev ext Φ A d a (2 * D + 1) N n κ ∧ (feedItemT x π D C V (.flat c)).cost ≤ P.unit n κ * (V.length + 1) + 2 * Log.price.1.unit N 0 := by
  have he : J.z.r₂ ≤ I.e := by have := hJ.box; omega
  have dt : 2 * D / 2 = D := by omega
  have dt' : (2 * D + 1) / 2 = D := by omega
  have size := KeyLine.room h.1
  have rf := h0.reads (C := C) (by rw [hT.dom]; exact hJ.box.2.1.1) (by rw [hT.dom]; exact he)
  have rf' := h1.reads (C := C) (by rw [hT.dom]; exact hJ.box.2.1.1) (by rw [hT.dom]; exact he)
  rw [hT.dom] at rf rf'
  obtain ⟨c1, ⟨-, c2⟩, c3⟩ := h.1.feed' (s := 2 * D + 1) (f := weightsT x π C) (f' := weightsT x D C) (U := V) hP (by omega) (by omega) (fun k v k1 k2 hv => by rw [show k = 2 * D + 1 by omega]; unfold FlatTale.Near at hv ⊢; rw [dt] at hv; rw [dt']; exact hv) (fun k k1 k2 => by omega)
    (fun i y f => ⟨(rf i y f).1.trans (hw i y f), (rf i y f).2.trans hK⟩) (fun i y f => ⟨(rf' i y f).1.trans (hw' i y f).symm, (rf' i y f).2.trans hK⟩) (rising_congr (h1.rising hΛ he) hw') hV hf
  exact ⟨_, rfl, ⟨c1, by rw [c2, h.2, dt, dt']⟩, (le_of_eq (by simp only [feedItemT, cost_bind, cost_pure, Nat.add_zero])).trans c3⟩

end RangeLIS.Curve.Quest
