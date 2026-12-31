import RangeLIS.PaperText.CRows
import RangeLIS.PaperText.CRank
import RangeLIS.PaperText.CAlg

/-! # §"Probes and external events": `lem:probe` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {Q : ℕ}

/-- The conditions on a copy in its present state: `1 ≤ S ≤ M`, `Y ≥ 1`, sets of points at the build and now, `K` contains the keys of both, the
entering profile is a profile. -/
structure IsView (C : View Q) : Prop where
  hS : 1 ≤ C.S
  hSM : C.S ≤ C.M
  hY : 1 ≤ C.Y
  P0 : IsPts C.M C.Y C.P0
  P : IsPts C.M C.Y C.P
  K0 : ∀ c ∈ C.P0, c.2 ∈ C.K
  K : ∀ c ∈ C.P, c.2 ∈ C.K
  f : IsProf C.Y C.f

variable {C : View Q}

theorem mem_layer {P0 : Finset (ℕ × ℕ)} {W p : ℕ × ℕ} {D x : ℕ} (h : p ∈ layer P0 W D x) :
    p ∈ inWin P0 W ∧ rank (inWin P0 W) p = 1 + x % PD D := by
  unfold layer at h; split_ifs at h
  · simp at h
  · exact mem_filter.1 h

/-- "The pivots, ordered by increasing key, go from south-east to north-west." -/
theorem layer_anti {M Y : ℕ} {P0 : Finset (ℕ × ℕ)} (hP0 : IsPts M Y P0) {W p p' : ℕ × ℕ} {D x : ℕ} (h : p ∈ layer P0 W D x)
    (h' : p' ∈ layer P0 W D x) (hk : p.2 ≤ p'.2) : p'.1 ≤ p.1 := by
  have h1 := mem_layer h; have h2 := mem_layer h'
  rcases hk.eq_or_lt with e | e
  · rw [hP0.inj_key p (mem_filter.1 h1.1).1 p' (mem_filter.1 h2.1).1 e]
  · exact (rank_antichain (hP0.mono (filter_subset _ _)) h1.1 h2.1 (h1.2.trans h2.2.symm) e).le

theorem layer_pts {P0 : Finset (ℕ × ℕ)} {W p : ℕ × ℕ} {D x : ℕ} (h : p ∈ layer P0 W D x) : p ∈ P0 ∧ W.1 < p.2 ∧ p.2 ≤ W.2 :=
  mem_filter.1 (mem_layer h).1

theorem mem_legRows {K : Finset ℕ} {W p : ℕ × ℕ} {x : ℕ} : x ∈ legRows K W p ↔ W.1 ≤ x ∧ x < W.2 ∧ x + 1 ∈ K ∧ x < p.2 := by
  simp only [legRows, winRows, mem_filter, mem_Ico]; tauto

/-- The weight is the value of a best row. -/
theorem wt_eq {P : Finset (ℕ × ℕ)} {K : Finset ℕ} {f : ℕ → ℕ} {W p : ℕ × ℕ} {x : ℕ} (h : BestIn (legRows K W p) (fstVal P f p) x) :
    wt P K f W p = fstVal P f p x := by
  have hne : (legRows K W p).Nonempty := ⟨x, h.1⟩
  rw [wt, dite_eq_left hne]
  exact le_antisymm (sup'_le _ _ h.2) (le_sup' (fstVal P f p) h.1)

theorem le_wt {P : Finset (ℕ × ℕ)} {K : Finset ℕ} {f : ℕ → ℕ} {W p : ℕ × ℕ} {x : ℕ} (h : x ∈ legRows K W p) :
    fstVal P f p x ≤ wt P K f W p := by
  rw [wt, dite_eq_left ⟨x, h⟩]; exact le_sup' (fstVal P f p) h

theorem exists_bestIn {ι : Type*} {R : Finset ι} (v : ι → ℤ) (h : R.Nonempty) : ∃ x, BestIn R v x := by
  obtain ⟨x, hx, h⟩ := Finset.exists_max_image R v h; exact ⟨x, hx, h⟩

/-- The first tree of a pivot has a row: the key of a pivot is in `K`. -/
theorem legRows_nonempty (hC : IsView C) {W p : ℕ × ℕ} {D x : ℕ} (h : p ∈ layer C.P0 W D x) : (legRows C.K W p).Nonempty := by
  obtain ⟨h1, h2, h3⟩ := layer_pts h
  exact ⟨p.2 - 1, mem_legRows.2 ⟨by omega, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hC.K0 p h1, by omega⟩⟩

/-- The value of a pivot in the second tree is `f(x)` plus the length of an existing chain, so it is at most `f̂(z)`. -/
theorem snd_le (hC : IsView C) {W p : ℕ × ℕ} {D x y z : ℕ} (h : p ∈ layer C.P0 W D x) (hz : p.2 ≤ z)
    (hy : BestIn (legRows C.K W p) (fstVal C.P C.f p) y) :
    sndVal C.M C.P C.K C.f W z p ≤ (C.f y : ℤ) + T C.M C.P y z ∧ (C.f y : ℤ) + T C.M C.P y z ≤ fo C.M C.P C.f z := by
  have h1 := mem_legRows.1 hy.1
  have h2 := (hC.P0.pos p (layer_pts h).1).2
  refine ⟨?_, le_fo (by omega)⟩
  rw [sndVal, wt_eq hy, fstVal, add_assoc]
  exact add_le_add le_rfl (ch_add_le ⟨Nat.zero_le _, h1.2.2.2.le⟩ ⟨h2, hz⟩)

/-- "Every value that we compare is `f(x)` plus the length of an existing chain with keys in `(x,z]`, for a row `x`": for the two rows that belong to an answer. -/
theorem answer_le (hC : IsView C) {z : ℕ} {a : Ans Q} (h : Answer C z a) :
    (a.lo ∈ rows C.K z ∧ a.val ≤ (C.f a.lo : ℤ) + T C.M C.P a.lo z) ∧ (a.hi ∈ rows C.K z ∧ a.val ≤ (C.f a.hi : ℤ) + T C.M C.P a.hi z) := by
  cases h with
  | row => simp [mem_rows, T_self]
  | short W lo hi hW h1 h2 hlo hhi =>
    have r : ∀ x ∈ (winRows C.K W).filter (· ≤ z), x ∈ rows C.K z := fun x hx => by
      simp only [winRows, mem_filter, mem_Ico] at hx
      rw [mem_rows]; rcases hx.2.eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hx.1.2, h⟩
    exact ⟨⟨r lo hlo.1.1, le_rfl⟩, r hi hhi.1.1, hhi.1.2 lo hlo.1.1⟩
  | layer D W q p p' pb lo hi hD hD2 hW h1 h2 hp hpl hp' hpg hpb hlo hhi =>
    have a1 := mem_filter.1 hp.1; have a2 := mem_filter.1 hp'.1
    have b1 := mem_legRows.1 hlo.1.1; have b2 := mem_legRows.1 hhi.1.1
    refine ⟨⟨mem_rows.2 (Or.inr ⟨b1.2.2.1, by have := a1.2; dsimp; omega⟩), (snd_le hC a1.1 a1.2 hlo.1).1⟩,
      mem_rows.2 (Or.inr ⟨b2.2.2.1, by have := a2.2; dsimp; omega⟩), ?_⟩
    exact (hp'.2 p hp.1).trans (snd_le hC a2.1 a2.2 hhi.1).1

/-- "By `lem:winners` these are the least and the greatest row that are best in the layer": the crossing step, for two pivots and two rows. -/
theorem leg_cross (hC : IsView C) {W p p' : ℕ × ℕ} {D q x x' : ℕ} (h : p ∈ layer C.P0 W D q) (h' : p' ∈ layer C.P0 W D q) (hk : p.2 ≤ p'.2)
    (hx : x ≤ x') (hx' : x' ≤ p.2) (hxY : x' ≤ C.Y) :
    fstVal C.P C.f p' x + fstVal C.P C.f p x' ≤ fstVal C.P C.f p x + fstVal C.P C.f p' x' := by
  have h1 := hC.P0.pos p (layer_pts h).1; have h2 := hC.P0.key p (layer_pts h).1
  have h1' := hC.P0.pos p' (layer_pts h').1; have h2' := hC.P0.key p' (layer_pts h').1
  have := (lem_cut_monge hC.P (u := (0, x)) (u' := (0, x')) (v := p) (v' := p') ⟨Nat.zero_le _, by dsimp; omega⟩ ⟨Nat.zero_le _, hxY⟩
    ⟨h1.2, h2.2⟩ ⟨h1'.2, h2'.2⟩ le_rfl hx (layer_anti hC.P0 h h' hk) hk ⟨Nat.zero_le _, hx'⟩ ⟨Nat.zero_le _, by dsimp; omega⟩).2
  unfold fstVal; linarith

/-- "Conversely let `x` be a best row": some answer has the value `f̂(z)` and its rows are on both sides of `x`. If `x < z` and there is no such answer
without a pivot, the window is not short. -/
theorem best_answer (hC : IsView C) {z x : ℕ} (hx : IsBest C.M C.P C.K C.f z x) :
    (x = z → ∃ a, Answer C z a ∧ a.val = fo C.M C.P C.f z ∧ a.lo ≤ x ∧ x ≤ a.hi) ∧
    (∀ W ∈ windows C.M C.Y C.P0 C.S, W.1 ≤ x → z ≤ W.2 → x < z → ∃ a, Answer C z a ∧ a.val = fo C.M C.P C.f z ∧ a.lo ≤ x ∧ x ≤ a.hi) ∧
    (∀ D, IsScale C.S C.M D → 2 * C.S ≤ D → ∀ W ∈ windows C.M C.Y C.P0 D, W.1 ≤ x → z ≤ W.2 → ∀ q, ∀ p ∈ layer C.P0 W D (C.χ q), x < p.2 → p.2 ≤ z →
      ch C.P (0, x) p + ch C.P p (C.M, z) = T C.M C.P x z →
      ∃ a, Answer C z a ∧ a.val = fo C.M C.P C.f z ∧ a.lo ≤ x ∧ x ≤ a.hi ∧ a.piv ≠ none) := by
  classical
  refine ⟨?_, fun W hW h1 h2 hxz => ?_, fun D hD hD2 W hW h1 h2 q p hp h3 h4 h5 => ?_⟩
  · rintro rfl
    have := hx.2; rw [T_self] at this
    exact ⟨_, .row, by simpa using this, le_rfl, le_rfl⟩
  · have hxK : x + 1 ∈ C.K := by rcases mem_rows.1 hx.1 with h | h <;> first | omega | exact h.1
    have hxb : BestIn ((winRows C.K W).filter (· ≤ z)) (fun x => (C.f x : ℤ) + T C.M C.P x z) x := by
      refine ⟨by simp only [winRows, mem_filter, mem_Ico]; exact ⟨⟨⟨h1, by omega⟩, hxK⟩, hxz.le⟩, fun y hy => ?_⟩
      dsimp; rw [hx.2]; exact le_fo (mem_filter.1 hy).2
    have hs : {x | BestIn ((winRows C.K W).filter (· ≤ z)) (fun x => (C.f x : ℤ) + T C.M C.P x z) x}.Finite :=
      (finite_toSet _).subset fun y hy => hy.1
    obtain ⟨lo, hlo⟩ := hs.exists_minimal ⟨x, hxb⟩
    obtain ⟨hi, hhi⟩ := hs.exists_maximal ⟨x, hxb⟩
    have hlo' : IsLeast _ lo := ⟨hlo.1, fun y hy => by by_contra h; exact h (hlo.2 hy (not_le.1 h).le)⟩
    have hhi' : IsGreatest _ hi := ⟨hhi.1, fun y hy => by by_contra h; exact h (hhi.2 hy (not_le.1 h).le)⟩
    refine ⟨_, .short W lo hi hW (h1.trans hxz.le) h2 hlo' hhi', ?_, hlo'.2 hxb, hhi'.2 hxb⟩
    have e1 := hxb.2 lo hlo'.1.1; have e2 := hlo'.1.2 x hxb.1
    dsimp at e1 e2 ⊢; rw [← hx.2]; exact le_antisymm e1 e2
  · have hxK : x + 1 ∈ C.K := by rcases mem_rows.1 hx.1 with h | h <;> first | omega | exact h.1
    have hxl : x ∈ legRows C.K W p := mem_legRows.2 ⟨h1, by omega, hxK, h3⟩
    set L := (layer C.P0 W D (C.χ q)).filter (·.2 ≤ z) with hL
    set v := sndVal C.M C.P C.K C.f W z with hv
    have hpL : p ∈ L := mem_filter.2 ⟨hp, h4⟩
    have hle : ∀ r ∈ L, v r ≤ fo C.M C.P C.f z := fun r hr => by
      obtain ⟨y, hy⟩ := exists_bestIn (fstVal C.P C.f r) (legRows_nonempty hC (mem_filter.1 hr).1)
      have := snd_le hC (mem_filter.1 hr).1 (mem_filter.1 hr).2 hy; exact this.1.trans this.2
    have hx2 := hx.2
    have hpv : v p = fo C.M C.P C.f z ∧ wt C.P C.K C.f W p = fstVal C.P C.f p x := by
      have e1 := le_wt (P := C.P) (f := C.f) hxl; have e2 := hle p hpL
      simp only [hv, sndVal, fstVal] at e1 e2 ⊢
      constructor <;> linarith
    have hpb : BestIn L v p := ⟨hpL, fun r hr => by rw [hpv.1]; exact hle r hr⟩
    have hxb : BestIn (legRows C.K W p) (fstVal C.P C.f p) x := ⟨hxl, fun y hy => by rw [← hpv.2]; exact le_wt hy⟩
    obtain ⟨pl, hpl, hpl'⟩ := Finset.exists_min_image (L.filter fun r => ∀ s ∈ L, v s ≤ v r) (fun r => r.2) ⟨p, mem_filter.2 hpb⟩
    obtain ⟨pg, hpg, hpg'⟩ := Finset.exists_max_image (L.filter fun r => ∀ s ∈ L, v s ≤ v r) (fun r => r.2) ⟨p, mem_filter.2 hpb⟩
    rw [mem_filter] at hpl hpg
    have tree : ∀ r ∈ L, ∃ lo hi, IsLeast {x | BestIn (legRows C.K W r) (fstVal C.P C.f r) x} lo ∧
        IsGreatest {x | BestIn (legRows C.K W r) (fstVal C.P C.f r) x} hi := fun r hr => by
      have hs : {x | BestIn (legRows C.K W r) (fstVal C.P C.f r) x}.Finite := (finite_toSet _).subset fun y hy => hy.1
      have hne : {x | BestIn (legRows C.K W r) (fstVal C.P C.f r) x}.Nonempty := exists_bestIn _ (legRows_nonempty hC (mem_filter.1 hr).1)
      obtain ⟨lo, hlo⟩ := hs.exists_minimal hne; obtain ⟨hi, hhi⟩ := hs.exists_maximal hne
      exact ⟨lo, hi, ⟨hlo.1, fun y hy => by by_contra h; exact h (hlo.2 hy (not_le.1 h).le)⟩,
        ⟨hhi.1, fun y hy => by by_contra h; exact h (hhi.2 hy (not_le.1 h).le)⟩⟩
    obtain ⟨lo, -, hlo, -⟩ := tree pl hpl.1
    obtain ⟨-, hi, -, hhi⟩ := tree pg hpg.1
    have hwz : W.1 ≤ z := h1.trans (by omega)
    refine ⟨_, .layer D W q pl pg p lo hi hD hD2 hW hwz h2 hpl (fun r hr => hpl' r (mem_filter.2 hr)) hpg
      (fun r hr => hpg' r (mem_filter.2 hr)) hpb hlo hhi, ?_, ?_, ?_, by simp⟩
    · dsimp; exact (le_antisymm (hpb.2 pl hpl.1) (hpl.2 p hpL)).trans hpv.1
    · dsimp; by_contra h6
      have b := mem_legRows.1 hlo.1.1
      have k := hpl' p (mem_filter.2 hpb)
      have m := leg_cross hC (mem_filter.1 hpl.1).1 hp k (not_le.1 h6).le b.2.2.2.le (by have := (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY hW).2.1; omega)
      have e := hxb.2 lo (mem_legRows.2 ⟨b.1, b.2.1, b.2.2.1, by omega⟩)
      exact h6 (hlo.2 ⟨mem_legRows.2 ⟨h1, by omega, hxK, by omega⟩, fun y hy => (hlo.1.2 y hy).trans (by linarith)⟩)
    · dsimp; by_contra h6
      have b := mem_legRows.1 hhi.1.1
      have k := hpg' p (mem_filter.2 hpb)
      have m := leg_cross hC hp (mem_filter.1 hpg.1).1 k (not_le.1 h6).le h3.le (by have := (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY hW).2.1; omega)
      have e := hxb.2 hi (mem_legRows.2 ⟨b.1, b.2.1, b.2.2.1, by omega⟩)
      exact h6 (hhi.2 ⟨mem_legRows.2 ⟨h1, by omega, hxK, by omega⟩, fun y hy => (hhi.1.2 y hy).trans (by linarith)⟩)

/-- For a covered set: every best row has an answer, and if it is `< z` and no answer of the value `f̂(z)` has a pivot, there is a short window. -/
theorem best_covered (hC : IsView C) (hcov : Covered C.S C.M C.Y C.P0 C.χ C.P) {z x : ℕ} (hz : z ≤ C.Y) (hx : IsBest C.M C.P C.K C.f z x) :
    (∃ a, Answer C z a ∧ a.val = fo C.M C.P C.f z ∧ a.lo ≤ x ∧ x ≤ a.hi) ∧
    (x < z → (∀ a, Answer C z a → a.val = fo C.M C.P C.f z → a.piv = none) → ∃ W ∈ windows C.M C.Y C.P0 C.S, W.1 ≤ x ∧ z ≤ W.2) := by
  have hb := best_answer hC hx
  rcases hx.le.eq_or_lt with h | h
  · exact ⟨hb.1 h, fun h' => absurd h' (by omega)⟩
  · obtain ⟨D, hD, W, hW, h1, h2, rfl | ⟨h3, q, p, hp, h4, h5, h6⟩⟩ := hcov x z h hz
    · exact ⟨hb.2.1 W hW h1 h2 h, fun _ _ => ⟨W, hW, h1, h2⟩⟩
    · obtain ⟨a, a1, a2, a3, a4, a5⟩ := hb.2.2 D hD h3 W hW h1 h2 q p hp h4 h5 h6
      exact ⟨⟨a, a1, a2, a3, a4⟩, fun _ h7 => absurd (h7 a a1 a2) a5⟩

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`lem:probe`** (§"Probes and external events"): "If the present set of points is covered, then `Probe(z)` returns `f̂(z)`, `λ(z)` and `ρ(z)`. If no
pivot is returned, then for every best row `x < z` there is a short window with `α ≤ x` and `z ≤ β`. A probe takes `Õ(1)` time." The description of
the procedure is `IsProbe` (`CAlg.lean`); that it has a result is part of the theorem. Difference: none for the results. The time part is the count of
what is compared, `probe_count` in `CExternal.lean`. -/
theorem lem_probe {Q : ℕ} {C : View Q} (hC : IsView C) (hcov : Covered C.S C.M C.Y C.P0 C.χ C.P) {z : ℕ} (hz : z ≤ C.Y) :
    (∃ r, IsProbe C z r) ∧ ∀ r, IsProbe C z r →
      r.val = fo C.M C.P C.f z ∧ r.lo = lam C.M C.P C.K C.f z ∧ r.hi = rho C.M C.P C.K C.f z ∧
      (r.piv = none → ∀ x < z, IsBest C.M C.P C.K C.f z x → ∃ W ∈ windows C.M C.Y C.P0 C.S, W.1 ≤ x ∧ z ≤ W.2) := by
  classical
  have hl := lam_spec (M := C.M) hC.K hC.f hz; have hr := rho_spec (M := C.M) hC.K hC.f hz
  have hle : ∀ a, Answer C z a → a.val ≤ fo C.M C.P C.f z := fun a ha => by
    have h := (answer_le hC ha).1; exact h.2.trans (le_fo (by rcases mem_rows.1 h.1 with h | h <;> omega))
  have hlo : ∀ a, Answer C z a → a.val = fo C.M C.P C.f z → lam C.M C.P C.K C.f z ≤ a.lo := fun a ha h => by
    have h1 := (answer_le hC ha).1
    exact hl.2 ⟨h1.1, le_antisymm (le_fo (by rcases mem_rows.1 h1.1 with h | h <;> omega)) (h ▸ h1.2)⟩
  have hhi : ∀ a, Answer C z a → a.val = fo C.M C.P C.f z → a.hi ≤ rho C.M C.P C.K C.f z := fun a ha h => by
    have h1 := (answer_le hC ha).2
    exact hr.2 ⟨h1.1, le_antisymm (le_fo (by rcases mem_rows.1 h1.1 with h | h <;> omega)) (h ▸ h1.2)⟩
  obtain ⟨a, a1, a2, a3, -⟩ := (best_covered hC hcov hz hl.1).1
  obtain ⟨b, b1, b2, -, b3⟩ := (best_covered hC hcov hz hr.1).1
  have ea : a.lo = lam C.M C.P C.K C.f z := le_antisymm a3 (hlo a a1 a2)
  have eb : b.hi = rho C.M C.P C.K C.f z := le_antisymm (hhi b b1 b2) b3
  constructor
  · by_cases hp : ∃ a, Answer C z a ∧ a.val = fo C.M C.P C.f z ∧ a.piv ≠ none
    · obtain ⟨d, d1, d2, d3⟩ := hp
      exact ⟨⟨_, _, _, d.piv⟩, ⟨a, a1, a2⟩, hle, ⟨a, a1, a2, ea⟩, hlo, ⟨b, b1, b2, eb⟩, hhi, fun v hv => ⟨d, d1, d2, hv⟩, fun h => absurd h d3⟩
    · push Not at hp
      exact ⟨⟨_, _, _, none⟩, ⟨a, a1, a2⟩, hle, ⟨a, a1, a2, ea⟩, hlo, ⟨b, b1, b2, eb⟩, hhi, fun v hv => absurd hv (by simp), fun _ => hp⟩
  · intro r h
    have hv : r.val = fo C.M C.P C.f z := by
      obtain ⟨d, d1, d2⟩ := h.val; exact le_antisymm (d2 ▸ hle d d1) (a2 ▸ h.max a a1)
    refine ⟨hv, ?_, ?_, fun hn x hx hb => (best_covered hC hcov hz hb).2 hx fun d d1 d2 => h.nopiv hn d d1 (d2.trans hv.symm)⟩
    · obtain ⟨d, d1, d2, d3⟩ := h.lo
      exact le_antisymm (ea ▸ h.lo_le a a1 (a2.trans hv.symm)) (d3 ▸ hlo d d1 (d2.trans hv))
    · obtain ⟨d, d1, d2, d3⟩ := h.hi
      exact le_antisymm (d3 ▸ hhi d d1 (d2.trans hv)) (eb ▸ h.le_hi b b1 (b2.trans hv.symm))

end RangeLIS.PaperText
