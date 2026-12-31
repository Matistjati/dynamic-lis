import RangeLIS.PaperText.CTimeExtThm

/-! # Time, 9: a new key (§"Local events", the first step)

"If `c*` appears, then `k*` may be a new key. So we begin with a step that changes no score: we put `k*` into `K`, and the start `k*-1` becomes a row of all
trees that belong to `k*`, with its values without `c*`." The text does not say what this step does to the second trees. `wt_newKey`: nothing, because the new row
is not better than the next one, so no weight changes. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q : ℕ} {C : View Q} {W : ℕ × ℕ} {D q τ lam k : ℕ}

/-- The copy with the key `k` in `K`. -/
def View.key (C : View Q) (k : ℕ) : View Q := { C with K := insert k C.K }

theorem IsView.key (h : IsView C) (k : ℕ) : IsView (C.key k) :=
  ⟨h.hS, h.hSM, h.hY, h.P0, h.P, fun c hc => mem_insert_of_mem (h.K0 c hc), fun c hc => mem_insert_of_mem (h.K c hc), h.f⟩

theorem winRows_key {K : Finset ℕ} (hk : W.1 < k ∧ k ≤ W.2) : winRows (insert k K) W = insert (k - 1) (winRows K W) := by
  ext x; simp only [mem_winRows, mem_insert]
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h1, h2, h3⟩
  · rintro (h | h)
    · exact ⟨by omega, by omega, Or.inl (by omega)⟩
    · exact ⟨h.1, h.2.1, Or.inr h.2.2⟩

theorem winRows_key_not {K : Finset ℕ} (hk : ¬ (W.1 < k ∧ k ≤ W.2)) : winRows (insert k K) W = winRows K W := by
  ext x; simp only [mem_winRows, mem_insert]
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact absurd (by omega) hk
    · exact ⟨h1, h2, h3⟩
  · rintro h; exact ⟨h.1, h.2.1, Or.inr h.2.2⟩

/-- A start `x` such that `x+1` is not in `K` is not better than some row above it. -/
theorem row_better (hC : IsView C) {p : ℕ × ℕ} {q' : ℕ} (hp : p ∈ layer C.P0 W D q') : ∀ n x, p.2 - 1 - x = n → W.1 ≤ x → x < p.2 →
    ∃ y ∈ legRows C.K W p, fstVal C.P C.f p x ≤ fstVal C.P C.f p y := by
  have hl := layer_pts hp
  have pk := hC.P0.key p hl.1
  intro n; induction n with
  | zero =>
    intro x h1 h2 h3
    refine ⟨x, mem_legRows.2 ⟨h2, by omega, ?_, h3⟩, le_rfl⟩
    have : x + 1 = p.2 := by omega
    rw [this]; exact hC.K0 p hl.1
  | succ n ih =>
    intro x h1 h2 h3
    by_cases hx : x + 1 ∈ C.K
    · exact ⟨x, mem_legRows.2 ⟨h2, by omega, hx, h3⟩, le_rfl⟩
    · obtain ⟨y, hy, hy'⟩ := ih (x+1) (by omega) (by omega) (by omega)
      refine ⟨y, hy, le_trans ?_ hy'⟩
      have e : ch C.P (0, x) p = ch C.P (0, x+1) p := by
        unfold ch
        rw [ite_eq_left (show ((0, x) : ℕ × ℕ) ≤ p from ⟨Nat.zero_le _, h3.le⟩), ite_eq_left (show ((0, x+1) : ℕ × ℕ) ≤ p from ⟨Nat.zero_le _, by dsimp only; omega⟩)]
        congr 2
        refine filter_congr fun c hc => ?_
        have hne : c.2 ≠ x + 1 := fun h => hx (h ▸ hC.K c hc)
        unfold SLt; dsimp only
        exact ⟨fun h => ⟨⟨h.1.1, by have := h.1.2; omega⟩, h.2⟩, fun h => ⟨⟨h.1.1, by have := h.1.2; omega⟩, h.2⟩⟩
      have hf := (hC.f.2 x (by omega)).1
      unfold fstVal; rw [e]; have : (C.f x : ℤ) ≤ C.f (x+1) := by exact_mod_cast hf
      linarith

/-- **A new row changes no weight.** -/
theorem wt_newKey (hC : IsView C) {p : ℕ × ℕ} (hp : p ∈ layer C.P0 W D q) : wt C.P (insert k C.K) C.f W p = wt C.P C.K C.f W p := by
  obtain ⟨x, hx⟩ := exists_bestIn (fstVal C.P C.f p) (legRows_nonempty (hC.key k) hp)
  obtain ⟨y, hy⟩ := exists_bestIn (fstVal C.P C.f p) (legRows_nonempty hC hp)
  change BestIn (legRows (insert k C.K) W p) (fstVal C.P C.f p) x at hx
  have h1 := mem_legRows.1 hx.1; have h2 := mem_legRows.1 hy.1
  obtain ⟨z, hz, hz'⟩ := row_better hC hp _ x rfl h1.1 h1.2.2.2
  rw [wt_eq hx, wt_eq hy]
  exact le_antisymm (hz'.trans (hy.2 z hz)) (hx.2 y (mem_legRows.2 ⟨h2.1, h2.2.1, mem_insert_of_mem h2.2.2.1, h2.2.2.2⟩))

/-! ## The trees -/

/-- Short window: the companion is built again with the new row and the old scores. -/
def rowShort (rf : ℕ → Steps ℤ) (rt : ℕ → ℕ → Steps ℤ) (β k : ℕ) (S : Duo ℕ) : Steps (Duo ℕ) := addRow id (β + 1) (fun x => pure x) (evS rf rt) S (k - 1)

theorem rowShort_spec (hC : IsView C) (hW : W.2 ≤ C.Y) (hk : W.1 < k ∧ k ≤ W.2) {K0 : Finset ℕ} {S : Duo ℕ} (h : IsShort C K0 W lam S) {rf : ℕ → Steps ℤ}
    {rt : ℕ → ℕ → Steps ℤ} (hrf : RdF C rf τ) (hrt : RdT C W rt τ) (hl : 1 ≤ lam) (h1 : #(winRows (insert k C.K) W) ≤ 2 ^ lam) (h2 : W.2 + 1 ≤ 2 ^ lam) :
    IsShort (C.key k) K0 W lam (rowShort rf rt W.2 k S).val ∧ (rowShort rf rt W.2 k S).val.extra.length ≤ S.extra.length + 1 ∧
      (rowShort rf rt W.2 k S).cost ≤ 60 * ((S.extra.length + 2) * (lam * (lam + 2 * τ))) :=
  addRow_spec (A := shortTab (C.key k) W) (Rs := winRows C.K W) h (winRows_key hk) (shortTab_ok (hC.key k) hW) (evS_ok (C := C.key k) hrf hrt hW)
    (fun _ _ => ⟨rfl, Nat.zero_le _⟩) hl h1 h2

/-- Layer: the companion of the first tree is built again with the new row and the old scores. The second tree stays (`wt_newKey`). -/
def rowLay (rf : ℕ → Steps ℤ) (ra : ℕ → ℕ → Steps ℤ) (k : ℕ) (L : Lay) : Steps Lay := do
  let F ← addRow id L.second.R.size (firstPiv L.second.R) (evF rf ra) L.first (k - 1)
  return ⟨F, L.second⟩

theorem second_key (hC : IsView C) (hW : W.2 ≤ C.Y) {T : Tr (ℕ × ℕ)} (h : IsTr (secondTab C W D q) lam T) : IsTr (secondTab (C.key k) W D q) lam T :=
  IsTr.keep (A := secondTab C W D q) (v' := (secondTab (C.key k) W D q).v) h (secondTab_ok hC hW) fun x hx y hy _ j _ _ => by
    change (wt C.P (insert k C.K) C.f W y + ch C.P y (C.M, j)) - (wt C.P (insert k C.K) C.f W x + ch C.P x (C.M, j)) =
      (wt C.P C.K C.f W y + ch C.P y (C.M, j)) - (wt C.P C.K C.f W x + ch C.P x (C.M, j))
    rw [wt_newKey hC hx, wt_newKey hC hy]

theorem rowLay_spec (hC : IsView C) (hW : W.2 ≤ C.Y) (hk : W.1 < k ∧ k ≤ W.2) {K0 : Finset ℕ} {L : Lay} (h : IsLay C K0 W D q lam L) {rf : ℕ → Steps ℤ}
    {ra : ℕ → ℕ → Steps ℤ} (hrf : RdF C rf τ) (hra : RdA C W L.second.R ra τ) (hl : 1 ≤ lam) (h1 : #(winRows (insert k C.K) W) ≤ 2 ^ lam)
    (h2 : L.second.R.size ≤ 2 ^ lam) :
    IsLay (C.key k) K0 W D q lam (rowLay rf ra k L).val ∧ (rowLay rf ra k L).val.second = L.second ∧
      (rowLay rf ra k L).val.first.extra.length ≤ L.first.extra.length + 1 ∧
      (rowLay rf ra k L).cost ≤ 60 * ((L.first.extra.length + 2) * (lam * (lam + (2 * lam + 3 + 2 * τ)))) := by
  have hL := h.listed
  obtain ⟨a1, a2, a3⟩ := addRow_spec (A := firstTab (C.key k) W L.second.R) (Rs := winRows C.K W) (τ := 2 * lam + 3 + 2 * τ) h.first (winRows_key hk)
    (firstTab_ok (hC.key k) hW hL) (fun x hx j hj hf => ((evF_ok (C := C.key k) hrf hra hL hW) x hx j hj hf).imp id fun h => h.trans (by omega))
    (jos := firstPiv L.second.R) (fun x _ => ⟨rfl, ((firstPiv_spec hL x h2).2).trans (by omega)⟩) hl h1 h2
  exact ⟨⟨a1, second_key hC hW h.second⟩, rfl, a2, by simp only [rowLay, cost_bind, cost_pure, add_zero]; exact a3⟩

/-- A window that does not contain `k*` keeps its trees. -/
theorem IsShort.key_not (hk : ¬ (W.1 < k ∧ k ≤ W.2)) {K0 : Finset ℕ} {S : Duo ℕ} (h : IsShort C K0 W lam S) : IsShort (C.key k) K0 W lam S := by
  have e : shortTab (C.key k) W = shortTab C W := by unfold shortTab; rw [show (C.key k).K = insert k C.K from rfl, winRows_key_not hk]; rfl
  unfold IsShort; rw [e]; exact h

theorem IsLay.key_not (hC : IsView C) (hW : W.2 ≤ C.Y) (hk : ¬ (W.1 < k ∧ k ≤ W.2)) {K0 : Finset ℕ} {L : Lay} (h : IsLay C K0 W D q lam L) :
    IsLay (C.key k) K0 W D q lam L := by
  refine ⟨?_, second_key hC hW h.second⟩
  have e : firstTab (C.key k) W L.second.R = firstTab C W L.second.R := by
    unfold firstTab; rw [show (C.key k).K = insert k C.K from rfl, winRows_key_not hk]; rfl
  rw [e]; exact h.first

end RangeLIS.PaperText.Cube
