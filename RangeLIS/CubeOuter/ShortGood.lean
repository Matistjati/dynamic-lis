module

public import RangeLIS.CubeOuter.ShortHeld

/-!
# One short window: `shortPartGood`

From the contracts of the row trees and of the short transfer, and `SkipStmt`, the operations `shortPartOps` satisfy
`ShortPartGood`, with a price that depends on the two given prices only.

* `build_ok`: at the build the points of the window are the points `pts` themselves, so the transfer is asked for a grid that has no other points.
* `Held.event`: the bands that the transfer reports for the points of the window are bands for all points of the strip; their marks suffice for
  the old tree, in both directions (`growthShort`, `marked_symm`). The tree of the new values is built again.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

namespace O4

variable {σ τ : Type} {sinv : σ → Win → Grid → ℕ → Prop} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {n T κ : ℕ} {l r : ℤ}
  {s : ShortPart σ τ} {w : Win} {V : Finset ℤ} {D : ℤ → ℤ} {Z : Grid} {age : ℕ} {O : ShortOps σ} {E : TreeOps τ} {PT PS : Price} {d : ℤ → Run ℤ}

/-! ### Build -/

theorem vals_length {vals : List ℤ} (hs : vals.Pairwise (· < ·)) (hv : ∀ v, v ∈ vals ↔ v ∈ Z.map Prod.snd) : vals.length ≤ Z.length := by
  have nd : vals.Nodup := hs.imp fun h => h.ne
  rw [← List.toFinset_card_of_nodup nd, ← List.length_map (f := Prod.snd) (as := Z)]
  exact (Finset.card_le_card fun v hx => by simpa using (hv v).1 (by simpa using hx)).trans (List.toFinset_card_le (Z.map Prod.snd))

theorem build_ok (hT : TreeGood E einv PT) (hS : ShortGoodS O sinv PS T n l r) (h1T : 1 ≤ T) (hZ : Sorted Z) (hin : w.pts Z l r = Z)
    (hsm : Small n l r Z) (hk : w.k = 0) (hlow : Low T w Z l r) (hlen : Z.length ≤ n) (hD : IsProfile D) (hd : Reads D d κ)
    {vals : List ℤ} (hs : vals.Pairwise (· < ·)) (hv : ∀ v, v ∈ vals ↔ v ∈ Z.map Prod.snd) (ps : List Point) :
    Held sinv einv n l r (build O E d w Z vals ps).val w vals.toFinset D Z 0 ∧
      (build O E d w Z vals ps).cost ≤ (PS.unit n 0 + 2 * treeUnit PT n κ (PS.unit n 0) + 3) * (Z.length + T + 2) := by
  obtain ⟨b1, b2⟩ := (hS h1T).2.1 w Z hZ hsm hk (by rw [hin]; exact hlen) hlow
  rw [hin] at b1 b2
  have hl := vals_length hs hv
  have holds : ∀ v ∈ vals.toFinset, w.Holds v := fun v hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ((hv v).1 (List.mem_toFinset.1 hx))
    rw [← hin] at hz; exact (mem_pts.1 hz).2.2
  have rows : HasRows vals.toFinset Z l r := fun z hz _ _ => List.mem_toFinset.2 ((hv _).2 (List.mem_map.2 ⟨z, hz, rfl⟩))
  have sc : Scene O (PS.unit n 0) n l r w vals.toFinset D Z (O.build w Z).val vals.toArray #[] :=
    ⟨hD, hZ, rows, holds, by simpa using hs, by simp, fun v => by simp, by simpa using by omega, by simp, (hS h1T).1 _ _ _ _ b1⟩
  obtain ⟨t1, t2⟩ := (scene_tree hT sc hd (rows := vals) (fun v hx => List.mem_toFinset.2 hx) hs (by omega)).1
  obtain ⟨u1, u2⟩ := (scene_tree hT sc hd (rows := []) (by simp) List.Pairwise.nil (by simp)).1
  constructor
  · exact { prof := hD, sorted := hZ, rows := rows, holds := holds, trans := ⟨0, le_rfl, b1⟩, baseL := by simp [build],
            newL := by simp [build], baseS := hs, newS := List.Pairwise.nil, vals := fun v => by simp [build], sizeB := hl.trans hlen,
            sizeN := le_rfl, fit := by simp [build], tree := t1, treeN := u1 }
  · have a1 := Nat.mul_le_mul_left (treeUnit PT n κ (PS.unit n 0)) (show vals.length + 1 ≤ Z.length + T + 2 by omega)
    have a2 := Nat.mul_le_mul_left (treeUnit PT n κ (PS.unit n 0)) (show ([] : List ℤ).length + 1 ≤ Z.length + T + 2 by simp)
    have a3 := Nat.mul_le_mul_left (PS.unit n 0) (show Z.length + T ≤ Z.length + T + 2 by omega)
    simp only [build, cost_bind, cost_pure, val_toArrayL, cost_toArrayL, Nat.add_mul, Nat.mul_assoc 2]
    have e : (List.toArray ([] : List ℤ)) = #[] := rfl
    simp only [List.length_nil] at a2 u2 ⊢
    rw [e]
    omega

/-! ### A point appears or disappears -/

theorem Held.event (h : Held sinv einv n l r s w V D Z age) (hT : TreeGood E einv PT) (hS : ShortGoodS O sinv PS T n l r) (h1T : 1 ≤ T)
    (hd : Reads D d κ) {z : Point} {Z' lo hi : Grid} {add : Bool} (hage : age < T) (hz : w.Holds z.2) (fz : Fit n z.2) (hzV : z.2 ∈ V)
    (hst : Step add Z Z' lo hi z l r) :
    Held sinv einv n l r (event O E d z add s).val.1 w V D Z age ∧ Held sinv einv n l r (event O E d z add s).val.2.1 w V D Z' (age + 1) ∧
      IsBands w lo hi l r (event O E d z add s).val.2.2 ∧ (event O E d z add s).val.2.2.length ≤ PS.unit n 0 * T ∧
      (event O E d z add s).cost ≤
        (4 * PS.unit n 0 + 2 + (4 * lg n + 3 + treeUnit PT n κ (PS.unit n 0)) * (2 * PS.unit n 0 + 1) + treeUnit PT n κ (PS.unit n 0)) * (T + 2) := by
  obtain ⟨a, ha, htr⟩ := h.trans
  obtain ⟨hg, elo, ehi⟩ := hst
  obtain ⟨g1, g2, g3, g4, g5⟩ := (hS h1T).2.2 s.s w Z a Z' z add htr (by omega) hz fz (by
    cases add
    · simp only [Bool.false_eq_true, ↓reduceIte] at elo ehi ⊢; rw [← elo, ← ehi]; exact hg
    · simp only [↓reduceIte] at elo ehi ⊢; rw [← elo, ← ehi]; exact hg)
  rw [← elo, ← ehi] at g3
  have hZ' : Sorted Z' ∧ HasRows V Z' l r := by
    cases add
    · simp only [Bool.false_eq_true, ↓reduceIte] at elo ehi
      rw [← elo]
      exact ⟨by rw [hg.eq]; exact sorted_erase hg.sorted z, rows_sub hg (ehi ▸ h.rows)⟩
    · simp only [↓reduceIte] at elo ehi
      rw [← ehi]
      exact ⟨hg.sorted, rows_grew hg hzV (elo ▸ h.rows)⟩
  have mk : Marked (shortM D Z l r w) (shortM D Z' l r w) s.vals ((O.event s.s z add).val.2.2.flatMap Band.marks) := by
    have := growthShort D lo hi z l r w _ s.vals hg (fun v hv => h.holds v ((h.vals v).2 (Or.inl hv))) g3
    cases add
    · simp only [Bool.false_eq_true, ↓reduceIte] at elo ehi; rw [← elo, ← ehi]; exact marked_symm this
    · simp only [↓reduceIte] at elo ehi; rw [← elo, ← ehi]; exact this
  have sc0 := h.scene hS h1T
  have sc : Scene O (PS.unit n 0) n l r w V D Z' (O.event s.s z add).val.2.1 s.base s.newA :=
    { sc0 with sorted := hZ'.1, rows := hZ'.2, read := (hS h1T).1 _ _ _ _ g2 }
  obtain ⟨t1, t2⟩ := mend_ok hT sc hd h.baseL (by have := h.sizeB; rw [h.baseL] at this; simpa using this) h.tree mk
  obtain ⟨u1, u2⟩ := (scene_tree hT sc hd (fun v hv => (h.vals v).2 (Or.inr hv)) h.newS (length_fit h.newS h.fit)).1
  refine ⟨{ h with trans := ⟨a, ha, g1⟩ }, ?_, g3, g4, ?_⟩
  · exact { h with sorted := hZ'.1, rows := hZ'.2, trans := ⟨a + 1, by omega, g2⟩, sizeN := by have := h.sizeN; exact this.trans (by omega),
                   tree := by simpa only [O4.event, val_bind, val_pure, bandMarks_val] using t1, treeN := u1 }
  · have hm := marks_length (O.event s.s z add).val.2.2
    have hn := h.sizeN
    simp only [O4.event, cost_bind, cost_pure, bandMarks_val, bandMarks_cost]
    generalize ((O.event s.s z add).val.2.2.flatMap Band.marks).length = x at *
    generalize (O.event s.s z add).val.2.2.length = y at *
    generalize treeUnit PT n κ (PS.unit n 0) = U at *
    generalize 4 * lg n + 3 + U = K at *
    generalize PS.unit n 0 = S at *
    have c1 : K * (x + 1) ≤ K * ((2 * S + 1) * (T + 2)) := Nat.mul_le_mul_left _ (by nlinarith)
    have c2 : U * (s.news.length + 1) ≤ U * (T + 2) := Nat.mul_le_mul_left _ (by omega)
    have c3 : (4 * S + 2 + K * (2 * S + 1) + U) * (T + 2) = 4 * (S * T) + 8 * S + 2 * T + 4 + K * ((2 * S + 1) * (T + 2)) + U * (T + 2) := by ring
    rw [c3]
    omega

end O4

open O4 in
/-- The price depends on the prices of the row trees and of the short transfer only. -/
def shortPartGood {τ : Type} {E : TreeOps τ} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {PT : Price} (hT : TreeGood E einv PT)
    (hs : SkipStmt) (PS : Price) : {P : Price // ∀ {σ : Type} (O : ShortOps σ) (sinv : σ → Win → Grid → ℕ → Prop) (T n : ℕ) (l r : ℤ),
      ShortGoodS O sinv PS T n l r → ShortPartGood (shortPartOps O E) (shortInv sinv einv n l r) P T n l r} := by
  obtain ⟨P, hP⟩ : K3.Cheap fun n κ => κ + 6 * PT.unit (2 * n + 1) (κ + PS.unit n 0 + 1) + 4 * PS.unit n 0 + 5 +
      (4 * lg n + 3 + PT.unit (2 * n + 1) (κ + PS.unit n 0 + 1)) * (2 * PS.unit n 0 + 1) := by cheap
  beta_reduce at hP
  refine ⟨P, fun {σ} O sinv T n l r hS h1T => ⟨?_, ?_⟩⟩
  · rintro w Y D d κ vals ps hY hsm hlow hD hd ⟨hk, rfl⟩ hlen hvs hv
    have hsub : ∀ z ∈ w.pts Y l r, z ∈ Y := fun z hz => (mem_pts.1 hz).1
    obtain ⟨b1, b2⟩ := build_ok (Z := w.pts Y l r) hT hS h1T (pts_sorted hY) pts_pts ⟨hsm.1, hsm.2.1, fun z hz => hsm.2.2 z (hsub z hz)⟩ hk
      (by unfold Low at hlow ⊢; rw [pts_pts]; exact hlow) hlen hD hd hvs hv []
    refine ⟨⟨hk, rfl, b1⟩, b2.trans ?_⟩
    have hp := hP n κ
    simp only [hk, List.length_nil, pow_zero, treeUnit]
    refine Nat.mul_le_mul (le_trans ?_ hp) (by omega)
    omega
  · rintro s q κ ⟨hk, hps, h⟩
    have hp := hP n κ
    refine ⟨fun X' _ e => ⟨hk, hps, by simpa only [e] using h⟩, fun d j hd hj => ?_,
      fun D' hi I hm => ⟨fun h1 h2 => ⟨hk, hps, h.skip hT hs hm h1 h2⟩, ?_⟩, ?_, ?_⟩
    · obtain ⟨p1, p2⟩ := probe_ok hT (h.scene hS h1T) h.baseL h.newL h.tree h.treeN hd hj
      refine ⟨ends_pts hj p1, p2.trans (le_trans ?_ hp)⟩
      unfold treeUnit; omega
    · intro dhi dnew _ hd
      obtain ⟨p1, p2⟩ := h.shift hT hS h1T hm dhi hd
      refine ⟨⟨hk, hps, p1⟩, p2.trans (le_trans ?_ hp)⟩
      unfold treeUnit; omega
    · intro d y hd hage hy fy
      obtain ⟨p1, p2⟩ := h.admit hT hS h1T hd hage hy fy
      refine ⟨⟨hk, hps, p1⟩, p2.trans (Nat.mul_le_mul_right _ (le_trans ?_ hp))⟩
      unfold treeUnit; omega
    · rintro d X' lo hi z add hd hage hz fz hzV ⟨hg, elo, ehi⟩
      have hst : Step add (q.w.pts q.X l r) (q.w.pts X' l r) (q.w.pts lo l r) (q.w.pts hi l r) z l r :=
        ⟨grew_pts hg hz, by rw [elo]; split_ifs <;> rfl, by rw [ehi]; split_ifs <;> rfl⟩
      obtain ⟨p1, p2, p3, p4, p5⟩ := h.event hT hS h1T hd hage hz fz hzV hst
      refine ⟨⟨hk, hps, p1⟩, ⟨hk, hps, p2⟩, ⟨bands_pts p3, p4.trans (Nat.mul_le_mul_right _ ?_)⟩, p5.trans ?_⟩
      · have := hP n 0; omega
      · simp only [hk, hps, List.length_nil, pow_zero, treeUnit]
        refine Nat.mul_le_mul (le_trans ?_ hp) (by omega)
        omega

end DynLIS.CubeOuter
