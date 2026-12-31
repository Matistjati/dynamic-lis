import RangeLIS.PaperText.CTimeThm

/-! # Time, 35: the build of the trees of a copy

"The trees are built from the leaves upwards." From the rows of each window, the pivots of each layer and the structures for the scores, `buildC` builds all trees of a copy. This file has one
window; `CTimeBuildC.lean` has the copy. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam : ℕ} {b2 : ℕ → ℕ → ℕ}

/-- A tree with an empty companion. -/
def mkDuo {ι : Type} [Inhabited ι] (N : ℕ) (jos : ι → Steps ℕ) (ev : ι → ℕ → Steps ℤ) (xs : List ι) : Steps (Duo ι) := do
  let t ← mkTr N jos ev xs
  let e ← mkTr N jos ev []
  return ⟨t, e, []⟩

theorem mkDuo_spec {ι : Type} [Inhabited ι] [DecidableEq ι] {A : Tab ι} {ev : ι → ℕ → Steps ℤ} {jos : ι → Steps ℕ} {τ : ℕ} {xs : List ι} (hs : xs.Pairwise fun x y => A.κ x < A.κ y)
    (hx : xs.toFinset = A.Rs) (ok : A.Ok) (hev : EvE A ev τ) (hjo : JoOk A jos τ) (hl : 1 ≤ lam) (h1 : #A.Rs ≤ 2 ^ lam) (h2 : A.N ≤ 2 ^ lam) :
    IsDuo A A.Rs lam (mkDuo A.N jos ev xs).val ∧ (mkDuo A.N jos ev xs).cost ≤ 100 * ((xs.length + 1) * (lam * (lam + τ))) := by
  obtain ⟨a1, a2⟩ := mkTr_spec hs hx.subset ok hev hjo hl h1 h2
  obtain ⟨b1, b2⟩ := mkTr_spec (A := A) (l := []) List.Pairwise.nil (by simp) ok hev hjo hl h1 h2
  rw [hx] at a1
  simp only [mkDuo, val_bind, cost_bind, val_pure, cost_pure]
  refine ⟨⟨a1, b1, List.Pairwise.nil, fun x => by simp, fun x hx => by simp at hx⟩, ?_⟩
  have e : 100 * ((xs.length + 1) * (lam * (lam + τ))) = 50 * ((xs.length + 1) * (lam * (lam + τ))) + 50 * (xs.length * (lam * (lam + τ))) + 50 * (lam * (lam + τ)) := by ring
  have e2 : 50 * ((([] : List ι).length + 1) * (lam * (lam + τ))) = 50 * (lam * (lam + τ)) := by simp
  rw [e2] at b2; rw [e]; omega

variable {C : View Q} {W : ℕ × ℕ} {D q : ℕ} {rf : ℕ → Steps ℤ} {rt ra rb : ℕ → ℕ → Steps ℤ}

/-- The tree of a short window. -/
def mkShort (rf : ℕ → Steps ℤ) (rt : ℕ → ℕ → Steps ℤ) (β : ℕ) (xs : List ℕ) : Steps (Duo ℕ) := mkDuo (β + 1) (fun x => pure x) (evS rf rt) xs

theorem mkShort_spec (hC : IsView C) (hW : W.2 ≤ C.Y) (hrf : RdF C rf τ) (hrt : RdT C W rt τ) {xs : List ℕ} (hs : xs.Pairwise (· < ·)) (hx : xs.toFinset = winRows C.K W) (hl : 1 ≤ lam)
    (h1 : #(winRows C.K W) ≤ 2 ^ lam) (h2 : W.2 + 1 ≤ 2 ^ lam) :
    IsShort C C.K W lam (mkShort rf rt W.2 xs).val ∧ (mkShort rf rt W.2 xs).cost ≤ 100 * ((xs.length + 1) * (lam ^ 2 * (lam + 2 * τ))) := by
  obtain ⟨a, b⟩ := mkDuo_spec (A := shortTab C W) (jos := fun x => pure x) hs hx (shortTab_ok hC hW) (evS_ok hrf hrt hW) (fun _ _ => ⟨rfl, Nat.zero_le _⟩) hl h1 h2
  exact ⟨a, b.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_facts (τ := τ) hl).2))⟩

/-- The two trees of a layer; `R` lists the pivots by increasing key. -/
def mkLay (rf : ℕ → Steps ℤ) (ra rb : ℕ → ℕ → Steps ℤ) (β : ℕ) (xs : List ℕ) (R : List (ℕ × ℕ)) : Steps Lay := do
  let Ra ← toArrayL R
  let F ← mkDuo Ra.size (firstPiv Ra) (evF rf ra) xs
  let J ← mapL Prod.snd R
  let Ja ← toArrayL J
  let T ← buildT (β + 1) (evB rf ra rb F) Ra Ja
  return ⟨F, T⟩

theorem mkLay_spec (hC : IsView C) (hW : W.2 ≤ C.Y) {R : List (ℕ × ℕ)} (hR : R.Pairwise fun a b => a.2 < b.2) (hR' : R.toFinset = layer C.P0 W D q) (hrf : RdF C rf τ)
    (hra : RdA C W R.toArray ra τ) (hrb : RdB C W R.toArray rb τ) {xs : List ℕ} (hs : xs.Pairwise (· < ·)) (hx : xs.toFinset = winRows C.K W) (hl : 1 ≤ lam)
    (h1 : #(winRows C.K W) ≤ 2 ^ lam) (h2 : R.length ≤ 2 ^ lam) (h3 : W.2 + 1 ≤ 2 ^ lam) :
    IsLay C C.K W D q lam (mkLay rf ra rb W.2 xs R).val ∧ (mkLay rf ra rb W.2 xs R).val.second.R = R.toArray ∧
      (mkLay rf ra rb W.2 xs R).cost ≤ 1100 * ((R.length + xs.length + 1) * (lam ^ 2 * (lam + 2 * τ))) := by
  have r0 := rows_of_list (A := secondTab C W D q) (jos := fun p => pure p.2) (l := R) hR fun _ _ => rfl
  have eA : (secondTab C W D q).on R.toFinset = secondTab C W D q := by rw [hR']; rfl
  rw [eA] at r0
  have hL : Listed (layer C.P0 W D q) R.toArray := r0.listed rfl
  have sz : R.toArray.size = R.length := by simp
  obtain ⟨a1, a3⟩ := mkDuo_spec (A := firstTab C W R.toArray) (τ := 2 * lam + 3 + 2 * τ) (jos := firstPiv R.toArray) (xs := xs) hs hx (firstTab_ok hC hW hL)
    (fun x hx j hj hf => ((evF_ok hrf hra hL hW) x hx j hj hf).imp id fun h => h.trans (by omega))
    (fun x _ => ⟨rfl, ((firstPiv_spec hL x (by rw [sz]; exact h2)).2).trans (by omega)⟩) hl h1 (by change R.toArray.size ≤ _; rw [sz]; exact h2)
  change IsDuo (firstTab C W R.toArray) (winRows C.K W) lam (mkDuo R.toArray.size (firstPiv R.toArray) (evF rf ra) xs).val at a1
  change (mkDuo R.toArray.size (firstPiv R.toArray) (evF rf ra) xs).cost ≤ _ at a3
  obtain ⟨b1, b2, b3⟩ := buildT_spec r0 (secondTab_ok hC hW) (evB_ok hC hW hL a1 hrf hra hrb hl) hl (by rw [sz]; exact h2) h3
  simp only [mkLay, val_bind, cost_bind, val_pure, cost_pure, val_toArrayL, cost_toArrayL, val_mapL, cost_mapL, List.length_map]
  generalize mkDuo R.toArray.size (firstPiv R.toArray) (evF rf ra) xs = F at *
  have b1' : (buildT (W.2 + 1) (evB rf ra rb F.val) R.toArray (R.map Prod.snd).toArray).val.R = R.toArray := b1
  refine ⟨⟨?_, b2⟩, b1', ?_⟩
  · change IsDuo (firstTab C W (buildT (W.2 + 1) (evB rf ra rb F.val) R.toArray (R.map Prod.snd).toArray).val.R) _ _ _; rw [b1']; exact a1
  · change (buildT (W.2 + 1) (evB rf ra rb F.val) R.toArray (R.map Prod.snd).toArray).cost ≤ _ at b3
    rw [sz] at b3
    have p := pow_facts (τ := τ) hl
    have q1 : lam * (lam + (2 * lam + 3 + 2 * τ)) ≤ 6 * (lam ^ 2 * (lam + 2 * τ)) := by
      calc _ ≤ lam * (6 * (lam + 2 * τ)) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (lam * (lam + 2 * τ)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ p.2
    have q2 : lam * (lam + (9 * lam + 19 * τ)) ≤ 10 * (lam ^ 2 * (lam + 2 * τ)) := by
      calc _ ≤ lam * (10 * (lam + 2 * τ)) := Nat.mul_le_mul_left _ (by omega)
        _ = 10 * (lam * (lam + 2 * τ)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ p.2
    generalize R.length = r at *
    generalize xs.length = s at *
    have a3' := a3.trans (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left (s + 1) q1))
    have b3' := b3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 41 (Nat.mul_le_mul_left r q2)) 2)
    generalize lam ^ 2 * (lam + 2 * τ) = X at *
    have f1 : 100 * ((s + 1) * (6 * X)) = 600 * (s * X) + 600 * X := by ring
    have f2 : 41 * (r * (10 * X)) = 410 * (r * X) := by ring
    have f3 : 1100 * ((r + s + 1) * X) = 1100 * (r * X) + 1100 * (s * X) + 1100 * X := by ring
    have f4 : r * 1 ≤ r * X := Nat.mul_le_mul_left _ p.1
    omega

/-- What is known about a window before its trees are built: its scale, its rows (the values `x` with `x+1 ∈ 𝒦`, in increasing order), and the structure for its scores; for each
layer of a long window its pivots by increasing key. -/
structure PWin (Q : ℕ) (σ1 σ2 : Type) where
  D : ℕ
  W : ℕ × ℕ
  xs : List ℕ
  B : σ1 ⊕ List (Fin Q × List (ℕ × ℕ) × σ2)

/-- These lists and structures are right. -/
def IsPWin (C : View Q) (Sc : Scores C.S C.M C.Y τ b1 b2) (D : ℕ) (w : PWin Q Sc.σ1 Sc.σ2) : Prop :=
  w.D = D ∧ w.xs.Pairwise (· < ·) ∧ w.xs.toFinset = winRows C.K w.W ∧ match w.B with
    | .inl s => D = C.S ∧ Sc.is1 C.P w.W s
    | .inr l => 2 * C.S ≤ D ∧ l.map Prod.fst = List.finRange Q ∧
      ∀ e ∈ l, e.2.1.Pairwise (fun a b => a.2 < b.2) ∧ e.2.1.toFinset = layer C.P0 w.W D (C.χ e.1) ∧ Sc.is2 C.P w.W D e.2.1.toArray 0 e.2.2

/-- All trees of one window. -/
def mkWin {S M Y : ℕ} (Sc : Scores S M Y τ b1 b2) (rf : ℕ → Steps ℤ) (w : PWin Q Sc.σ1 Sc.σ2) : Steps (Win Q Sc.σ1 Sc.σ2) :=
  match w.B with
  | .inl s => do
    let t ← mkShort rf (Sc.rt s) w.W.2 w.xs
    return ⟨w.D, w.W, .short t s []⟩
  | .inr l => do
    let l' ← traverseL (fun e => do
      let L ← mkLay rf (Sc.ra e.2.2) (Sc.rb e.2.2) w.W.2 w.xs e.2.1
      return (e.1, L, e.2.2, (#[] : Array (ℕ × ℕ)))) l
    return ⟨w.D, w.W, .long l'⟩

/-- The rows of a window are as many as its points at the build, and a layer has not more pivots. -/
theorem build_sizes (hK : C.K = C.P0.image Prod.snd) (hD : 1 ≤ D) : #(winRows C.K W) ≤ #(inWin C.P0 W) ∧ #(layer C.P0 W D q) ≤ #(inWin C.P0 W) := by
  constructor
  · rw [hK]
    refine (card_le_card_of_injOn (t := (inWin C.P0 W).image Prod.snd) (· + 1) (fun x hx => ?_) fun a _ b _ e => by simpa using e).trans card_image_le
    obtain ⟨h1, h2, h3⟩ := mem_winRows.1 (mem_coe.1 hx)
    obtain ⟨d, hd, e⟩ := mem_image.1 h3
    exact mem_coe.2 (mem_image.2 ⟨d, mem_filter.2 ⟨hd, by omega, by omega⟩, e⟩)
  · unfold layer; split_ifs with h
    · simp
    · exact (Nat.le_mul_of_pos_right _ hD).trans (not_lt.1 h)

end RangeLIS.PaperText.Cube
