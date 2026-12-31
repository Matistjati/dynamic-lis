import RangeLIS.PaperText.CTimeExtCopy

/-! # Time, 15: one window at a local event (§"Changing the copy")

The point `c` with the key `k* = c.2` appears or disappears. `Local` puts `k*` into `𝒦` (step 1, `CTimeKey.lean`) and then changes the scores (step 2, here). `locBody` is step 2 for a
window that contains `k*`: the structures for the scores change, then the trees (`locShort`, `locLay`). `body_not`: "A window with `k* ∉ (α,β]` does not change". -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam : ℕ} {b2 : ℕ → ℕ → ℕ}

def locBody {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra rb : σ2 → ℕ → ℕ → Steps ℤ) (tg1 : σ1 → ℕ × ℕ → Steps (σ1 × List ℕ × List (ℕ × ℕ × ℕ)))
    (tg2 : σ2 → ℕ × ℕ → Steps (σ2 × List (ℕ × ℕ) × Array (ℕ × ℕ))) (rf : ℕ → Steps ℤ) (c : ℕ × ℕ) (w : Win Q σ1 σ2) : Steps (Win Q σ1 σ2) :=
  match w.B with
  | .short t s _ => do
    let r ← tg1 s c
    let t' ← locShort rf (rt r.1) w.W.2 r.2.1 t
    return ⟨w.D, w.W, .short t' r.1 r.2.2⟩
  | .long l => do
    let l' ← traverseL (fun e => do
      let r ← tg2 e.2.2.1 c
      let L ← locLay rf (ra r.1) (rb r.1) w.W.2 r.2.1 e.2.1
      return (e.1, L, r.1, r.2.2)) l
    return ⟨w.D, w.W, .long l'⟩

variable {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ} {W : ℕ × ℕ} {D q : ℕ} {P' : Finset (ℕ × ℕ)} {c : ℕ × ℕ}

theorem key_eq {k : ℕ} (h : k ∈ C.K) : C.key k = C := by unfold View.key; rw [insert_eq_of_mem h]

theorem Toggle.one {P : Finset (ℕ × ℕ)} (h : Toggle c P P') : OneStep P P' := ⟨c, h.imp And.right And.right⟩

/-- A window without `k*`: no score that belongs to it changes. -/
theorem Toggle.none {M : ℕ} {P : Finset (ℕ × ℕ)} (h : Toggle c P P') (hk : ¬ (W.1 < c.2 ∧ c.2 ≤ W.2)) : inWin P' W = inWin P W ∧
    ∀ x, W.1 ≤ x → ∀ p : ℕ × ℕ, p.2 ≤ W.2 → ch P' (0, x) p = ch P (0, x) p ∧ (∀ z ≤ W.2, T M P' x z = T M P x z) ∧
      (W.1 ≤ p.2 → ∀ z ≤ W.2, ch P' p (M, z) = ch P p (M, z)) := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨by unfold inWin; rw [filter_insert, ite_eq_right hk], fun x hx p hp => loc_none hk hx hp⟩
  · refine ⟨by unfold inWin; rw [filter_insert, ite_eq_right hk], fun x hx p hp => ?_⟩
    have := loc_none (M := M) (P := P') hk hx hp
    exact ⟨this.1.symm, fun z hz => (this.2.1 z hz).symm, fun h z hz => (this.2.2 h z hz).symm⟩

theorem wt_pts {P : Finset (ℕ × ℕ)} {K : Finset ℕ} {f : ℕ → ℕ} {p : ℕ × ℕ} (h : ∀ x ∈ legRows K W p, ch P' (0, x) p = ch P (0, x) p) : wt P' K f W p = wt P K f W p := by
  unfold wt
  split_ifs with hn
  · exact sup'_congr hn rfl fun x hx => by unfold fstVal; rw [h x hx]
  · rfl

/-- "A window `W = (α,β]` with `k* ∉ (α,β]` does not change." -/
theorem body_not (hC : IsView C) (ht : Toggle c C.P P') (hW : W.2 ≤ C.Y) (hk : ¬ (W.1 < c.2 ∧ c.2 ≤ W.2)) {B : Body Q Sc.σ1 Sc.σ2} (h : IsBody C Sc ag K0 lam D W B) :
    IsBody (C.pts P') Sc (ag+1) K0 lam D W B := by
  obtain ⟨n1, n2⟩ := ht.none (M := C.M) (W := W) hk
  rcases B with ⟨t, s, bs⟩ | l
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, ?_, Sc.keep1 h3 n1⟩
    refine IsDuo.keep (A := shortTab C W) (v' := (shortTab (C.pts P') W).v) h2 (shortTab_ok hC hW) fun x hx y hy _ j hj _ => ?_
    change j < W.2 + 1 at hj
    change ((C.f y : ℤ) + T C.M P' y j) - (C.f x + T C.M P' x j) = ((C.f y : ℤ) + T C.M C.P y j) - (C.f x + T C.M C.P x j)
    rw [((n2 y (mem_winRows.1 hy).1) (0, 0) (Nat.zero_le _)).2.1 j (by omega), ((n2 x (mem_winRows.1 hx).1) (0, 0) (Nat.zero_le _)).2.1 j (by omega)]
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, fun e he => ⟨?_, Sc.keep2 (h3 e he).2 n1⟩⟩
    have hb := (h3 e he).1
    have hL := hb.listed
    have hlay : ∀ p ∈ layer C.P0 W D (C.χ e.1), W.1 < p.2 ∧ p.2 ≤ W.2 := fun p hp => by have := (mem_filter.1 (mem_layer hp).1).2; exact this
    refine ⟨IsDuo.keep (A := firstTab C W e.2.1.second.R) (v' := (firstTab (C.pts P') W e.2.1.second.R).v) hb.first (firstTab_ok hC hW hL)
      fun x hx y hy _ j hj _ => ?_, IsTr.keep (A := secondTab C W D (C.χ e.1)) (v' := (secondTab (C.pts P') W D (C.χ e.1)).v) hb.second (secondTab_ok hC hW)
      fun x hx y hy _ j hj _ => ?_⟩
    · have hp := (hlay _ ((hL.set _).2 ⟨j, hj, rfl⟩)).2
      change ((C.f y : ℤ) + ch P' (0, y) _) - (C.f x + ch P' (0, x) _) = ((C.f y : ℤ) + ch C.P (0, y) _) - (C.f x + ch C.P (0, x) _)
      rw [(n2 y (mem_winRows.1 hy).1 _ hp).1, (n2 x (mem_winRows.1 hx).1 _ hp).1]
    · change j < W.2 + 1 at hj
      have hx := hlay x hx; have hy := hlay y hy
      change (wt P' C.K C.f W y + ch P' y (C.M, j)) - (wt P' C.K C.f W x + ch P' x (C.M, j)) =
        (wt C.P C.K C.f W y + ch C.P y (C.M, j)) - (wt C.P C.K C.f W x + ch C.P x (C.M, j))
      rw [wt_pts (P := C.P) fun z hz => (n2 z (mem_legRows.1 hz).1 y hy.2).1, wt_pts (P := C.P) fun z hz => (n2 z (mem_legRows.1 hz).1 x hx.2).1,
        (n2 W.1 le_rfl y hy.2).2.2 hy.1.le j (by omega), (n2 W.1 le_rfl x hx.2).2.2 hx.1.le j (by omega)]

/-- A layer has at most `M/S` pivots: `r ≤ m_W/D ≤ M/D`. -/
theorem layer_size (hC : IsView C) (hD2 : 2 * C.S ≤ D) : #(layer C.P0 W D q) * D ≤ C.M ∧ #(layer C.P0 W D q) ≤ C.M / C.S := by
  have h0 : #(inWin C.P0 W) ≤ C.M := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    refine (card_le_card_of_injOn (t := Finset.Icc 1 C.M) Prod.fst (fun p hp => mem_coe.2 (mem_Icc.2 (hC.P0.pos p hp))) fun a ha b hb e => hC.P0.inj_pos a ha b hb e).trans ?_
    rw [Nat.card_Icc]; omega
  have h1 : #(layer C.P0 W D q) * D ≤ C.M := by
    unfold layer; split_ifs with h
    · simp
    · exact (not_lt.1 h).trans h0
  exact ⟨h1, (Nat.le_div_iff_mul_le (by have := hC.hS; omega)).2 ((Nat.mul_le_mul_left _ (by omega)).trans h1)⟩

end RangeLIS.PaperText.Cube
