module

public import RangeLIS.BelowHalf.StoreMask
public import RangeLIS.BelowHalf.StoreFind

/-!
# Part 3, stores: masks and restricted masks are correct and cheap: `maskGood`, `clipGood`

* `Dir.Holds.reads`: if the rectangles together are a mask, the directory reads the ends of `Ends` for all rows, empty ones included (by
  `ends_of_box`), and the next nonempty rows.
* **`maskGood`**: building takes one price for every rectangle and one more, for both axes together; every reading takes one price.
* **`clipGood`**: one name's part of the rows and columns. Both ends are brought into the columns (`Ends.clamp`); the rows whose slice reaches the
  columns are an interval, found once by two searches (`Ends.meets`), and the nonempty ones among them are found in the directory of the whole mask,
  however many rows the restriction empties.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps DynLIS.CubeBlock Ord
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Up Down first_range last_range Cheap)

variable {n : ℕ} {L U : ℤ}

/-- What the rectangles of `S` cover. -/
def Cover (S : Rect → Prop) (z x : ℤ) : Prop := ∃ r, (S r ∧ r.Pos) ∧ r.Has z x

theorem Dir.Holds.reads {P : Price} (hP : MapGood mapOps mapInv P) {T : Dir} {S : Rect → Prop} (H : T.Holds n L U fun r => S r ∧ r.Pos)
    (hS : ∀ r, S r → r.Ok n L U) (hLU : L ≤ U) (hB : Box (Cover S)) : ∃ a b, DirReads n (2 * P.unit n 0) L U T (Cover S) a b := by
  obtain ⟨⟨A1, a1, b1⟩, ⟨A2, a2, b2⟩, ⟨A3, a3, b3⟩, ⟨A4, a4, b4⟩⟩ := H
  have get := fun m A (Hm : mapInv n m A) z (hz : Fit n z) => ((hP n).2 m A Hm).2 z hz
  simp only [mapOps] at get
  have row : ∀ {z x}, Cover S z x → -n ≤ z ∧ z ≤ n ∧ L ≤ x ∧ x < U := fun ⟨r, h, h'⟩ => by
    obtain ⟨c1, c2, c3, c4⟩ := hS r h.1; obtain ⟨⟨d1, d2⟩, d3, d4⟩ := h'
    exact ⟨by omega, by omega, by omega, by omega⟩
  have corner : ∀ r, S r ∧ r.Pos → ∀ z x, r.a ≤ z → z < r.b → r.u ≤ x → x < r.v → Cover S z x := fun r h z x h1 h2 h3 h4 => ⟨r, h, ⟨h1, h2⟩, h3, h4⟩
  have cp : ∀ z : ℤ, -n ≤ z → Fit n (min z n) := fun z h => ⟨by omega, by omega⟩
  have cn : ∀ z : ℤ, z ≤ n → Fit n (-(max z (-n))) := fun z h => ⟨by omega, by omega⟩
  let a : ℤ → ℤ := fun z => if z < -n then U else A1 (min z n)
  let b : ℤ → ℤ := fun z => max (a z) (if (n : ℤ) < z then L else -A2 (-(max z (-n))))
  have x1 : ∀ z w x, w ≤ z → Cover S w x → a z ≤ x := fun z w x hw hc => by
    have h0 := row hc
    obtain ⟨r, h, ⟨d1, d2⟩, d3, d4⟩ := hc
    have hz : ¬ z < -n := by omega
    have := (b1 _ (cp z (by omega))).2.2 _ _ ⟨r, h, rfl, rfl⟩ (show r.a ≤ min z n by omega)
    simp only [a, hz, ↓reduceIte]; omega
  have x2 : ∀ z, a z = U ∨ ∃ w, w ≤ z ∧ Cover S w (a z) := fun z => by
    by_cases hz : z < -n
    · exact Or.inl (by simp only [a, hz, ↓reduceIte])
    · simp only [a, hz, ↓reduceIte]
      rcases (b1 _ (cp z (by omega))).1 with e | ⟨p, hp, r, h, rfl, h'⟩
      · exact Or.inl e
      · have := h.2
        exact Or.inr ⟨r.a, by omega, h' ▸ corner r h _ _ le_rfl this.1 le_rfl this.2⟩
  have x0 : ∀ z, L ≤ a z ∧ a z ≤ U := fun z => by
    rcases x2 z with e | ⟨w, _, hc⟩
    · omega
    · have := row hc; omega
  have y1 : ∀ z w x, z ≤ w → Cover S w x → x < b z := fun z w x hw hc => by
    have h0 := row hc
    obtain ⟨r, h, ⟨d1, d2⟩, d3, d4⟩ := hc
    have hz : ¬ (n : ℤ) < z := by omega
    have := (b2 _ (cn z (by omega))).2.2 _ _ ⟨r, h, rfl, rfl⟩ (show 1 - r.b ≤ -(max z (-n)) by omega)
    beta_reduce at this
    simp only [b, hz, ↓reduceIte]; omega
  have y2 : ∀ z, b z = a z ∨ ∃ w, z ≤ w ∧ Cover S w (b z - 1) := fun z => by
    have h0 := x0 z
    by_cases hz : (n : ℤ) < z
    · exact Or.inl (by simp only [b, hz, ↓reduceIte]; omega)
    · simp only [b, hz, ↓reduceIte]
      rcases (b2 _ (cn z (by omega))).1 with e | ⟨p, hp, r, h, hq, h'⟩ <;> beta_reduce at *
      · exact Or.inl (by omega)
      · have p1 := h.2.1
        have p2 := h.2.2
        by_cases c : a z < r.v
        · exact Or.inr ⟨r.b - 1, by omega, corner r h _ _ (by omega) (by omega) (by omega) (by omega)⟩
        · exact Or.inl (by omega)
  have y0 : ∀ z, a z ≤ b z := fun z => le_max_left _ _
  have top : ∀ z, b z ≤ U := fun z => by
    rcases y2 z with e | ⟨w, _, hc⟩
    · have := x0 z; omega
    · have := row hc; omega
  have g := get
  refine ⟨a, b, ends_of_box hB (fun z x h => (row h).2.2.2) x1 x2 y1 y2 y0, fun z => ⟨(x0 z).1, top z⟩, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz' : Fit n (-z) := ⟨by have := hz.2; omega, by have := hz.1; omega⟩
    obtain ⟨u1, u2⟩ := get _ _ a1 z hz
    obtain ⟨v1, v2⟩ := get _ _ a2 (-z) hz'
    have h1 := hz.1; have h2 := hz.2
    simp only [Dir.ends, val_bind, val_pure, cost_bind, cost_pure, u1, v1]
    refine ⟨?_, by omega⟩
    simp only [b, a, not_lt.2 h1, not_lt.2 h2, ↓reduceIte, min_eq_left h2, max_eq_left h1]
  · have hz' : Fit n (-z) := ⟨by have := hz.2; omega, by have := hz.1; omega⟩
    obtain ⟨v1, v2⟩ := get _ _ a4 (-z) hz'
    simp only [Dir.succ, val_bind, val_pure, cost_bind, cost_pure, v1]
    refine ⟨⟨le_max_left _ _, fun hn => ?_, fun w x hw hc => ?_⟩, by omega⟩
    · rcases (b4 _ hz').1 with e | ⟨p, hp, r, h, hq, h'⟩ <;> beta_reduce at *
      · omega
      · exact ⟨r.u, corner r h _ _ (by omega) (by have := h.2.1; omega) le_rfl h.2.2⟩
    · obtain ⟨r, h, ⟨d1, d2⟩, d3, d4⟩ := hc
      have := (b4 _ hz').2.2 _ _ ⟨r, h, rfl, rfl⟩ (show 1 - r.b ≤ -z by omega)
      omega
  · obtain ⟨v1, v2⟩ := get _ _ a3 z hz
    simp only [Dir.pred, val_bind, val_pure, cost_bind, cost_pure, v1]
    refine ⟨⟨min_le_left _ _, fun hn => ?_, fun w x hw hc => ?_⟩, by omega⟩
    · rcases (b3 _ hz).1 with e | ⟨p, hp, r, h, hq, h'⟩ <;> beta_reduce at *
      · omega
      · exact ⟨r.u, corner r h _ _ (by have := h.2.1; omega) (by omega) le_rfl h.2.2⟩
    · obtain ⟨r, h, ⟨d1, d2⟩, d3, d4⟩ := hc
      have := (b3 _ hz).2.2 _ _ ⟨r, h, rfl, rfl⟩ (show r.a ≤ z by omega)
      beta_reduce at this
      omega

theorem DirReads.mono {κ κ' : ℕ} {T : Dir} {D : ℤ → ℤ → Prop} {a b : ℤ → ℤ} (H : DirReads n κ L U T D a b) (h : κ ≤ κ') : DirReads n κ' L U T D a b :=
  ⟨H.is_ends, H.range, fun z hz => ⟨(H.ends z hz).1, (H.ends z hz).2.trans h⟩, fun z hz => ⟨(H.succ z hz).1, (H.succ z hz).2.trans h⟩,
    fun z hz => ⟨(H.pred z hz).1, (H.pred z hz).2.trans h⟩⟩

theorem cover_list (rs : List Rect) : Cover (fun r => r ∈ rs) = fun z x => ∃ r ∈ rs, r.Has z x := by
  funext z x
  refine propext ⟨fun ⟨r, h, h'⟩ => ⟨r, h.1, h'⟩, fun ⟨r, h, h'⟩ => ⟨r, ⟨h, ?_⟩, h'⟩⟩
  exact ⟨h'.1.1.trans_lt h'.1.2, h'.2.1.trans_lt h'.2.2⟩

/-- **Masks.** -/
def maskGood : {P // MaskGood P} := by
  obtain ⟨P₀, h₀⟩ := mapGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 20 * (lg (2 * n) * (P₀.unit n κ + 1) + 1 + P₀.unit n κ) + 10 := by cheap
  have hP' : ∀ n, 20 * (lg (2 * n) * (P₀.unit n 0 + 1) + 1 + P₀.unit n 0) + 10 ≤ P.unit n 0 := fun n => hP n 0
  refine ⟨P, fun n R R' L L' rs h1 h2 h3 h4 h5 h6 hr hB => ?_⟩
  have hK := hP' n
  let ts := rs.map fun r : Rect => (⟨r.u, r.v, r.a, r.b⟩ : Rect)
  obtain ⟨e1, c1⟩ := empty_holds h₀ n L (L' + 1)
  obtain ⟨e2, c2⟩ := empty_holds h₀ n R (R' + 1)
  have ok1 : ∀ r ∈ rs, r.Ok n L (L' + 1) := fun r h => by obtain ⟨⟨a, b⟩, c, d⟩ := hr r h; exact ⟨by omega, by omega, c, d⟩
  have ok2 : ∀ r ∈ ts, r.Ok n R (R' + 1) := fun r h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    obtain ⟨⟨a, b⟩, c, d⟩ := hr q hq; exact ⟨by simp only; omega, by simp only; omega, a, b⟩
  obtain ⟨p1, d1⟩ := putAll_holds h₀ rs _ _ e1 ok1
  obtain ⟨p2, d2⟩ := putAll_holds h₀ ts _ _ e2 ok2
  simp only [false_or] at p1 p2
  have flip : (fun z x => ∃ r ∈ ts, r.Has z x) = fun x z => ∃ r ∈ rs, r.Has z x := by
    funext x z
    refine propext ⟨fun ⟨r, h, h'⟩ => ?_, fun ⟨r, h, h'⟩ => ⟨_, List.mem_map.2 ⟨r, h, rfl⟩, h'.symm⟩⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact ⟨q, hq, h'.symm⟩
  have q1 := p1.reads h₀ ok1 (by omega) (by rw [cover_list]; exact hB)
  have q2 := p2.reads h₀ ok2 (by omega) (by rw [cover_list, flip]; exact Box.flip hB)
  rw [cover_list] at q1 q2
  rw [flip] at q2
  have le : 2 * P₀.unit n 0 ≤ P.unit n 0 := by omega
  obtain ⟨a, b, q1⟩ := q1
  obtain ⟨a', b', q2⟩ := q2
  refine ⟨⟨a, b, q1.mono le⟩, ⟨a', b', q2.mono le⟩, ?_⟩
  have hl : ts.length = rs.length := List.length_map _
  rw [hl] at d2
  simp only [Mask.build, cost_bind, val_bind, val_mapL, cost_mapL, cost_pure]
  generalize lg (2 * n) * (P₀.unit n 0 + 1) = X at hK d1 d2
  have t := Nat.mul_le_mul_right (rs.length + 1) hK
  have e : (20 * (X + 1 + P₀.unit n 0) + 10) * (rs.length + 1) = 2 * ((4 * (X + 1 + P₀.unit n 0) + 1) * rs.length) + 12 * ((X + 1 + P₀.unit n 0) * rs.length) +
    8 * rs.length + 20 * (X + 1 + P₀.unit n 0) + 10 := by ring
  simp only [ts] at d2
  omega

/-- **Restriction of both axes.** -/
def clipGood : {P // ClipGood P} := by
  obtain ⟨P₂, h₂⟩ := findGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₂.unit (2 * n) κ + (2 * κ + 1) := by cheap
  have hP' : ∀ n κ, P₂.unit (2 * n) κ + (2 * κ + 1) ≤ P.unit n κ := hP
  refine ⟨P, fun n κ L U T D a b p q c d H hp hpq hq hcd => ?_⟩
  have hK := hP' n κ
  have fit : ∀ z, p ≤ z → z ≤ q → Fit n z := fun z h1 h2 => ⟨by omega, by omega⟩
  have up : Up p q fun z => do let x ← T.ends z; return decide (x.1 ≤ d) := fun i j h1 h2 h3 h => by
    simp only [val_bind, val_pure, decide_eq_true_eq, (H.ends i (fit i h1 (h2.trans h3))).1, (H.ends j (fit j (h1.trans h2) h3)).1] at h ⊢
    exact (H.is_ends.lower h2).trans h
  have down : Down p q fun z => do let x ← T.ends z; return decide (c < x.2) := fun i j h1 h2 h3 h => by
    simp only [val_bind, val_pure, decide_eq_true_eq, (H.ends i (fit i h1 (h2.trans h3))).1, (H.ends j (fit j (h1.trans h2) h3)).1] at h ⊢
    exact h.trans_le (H.is_ends.upper h2)
  obtain ⟨x, y, w⟩ := (h₂ (2 * n) κ p q (by push_cast; omega)).1 _ _ up down fun i h1 h2 => by
    have := (H.ends i (fit i h1 h2)).2
    simp only [cost_bind, cost_pure]; omega
  replace y := y (by omega)
  have key : ∀ z, p ≤ z → z ≤ q → (a z ≤ d ∧ c < b z ↔ (Clip.make T p q c d).val.s ≤ z ∧ z ≤ (Clip.make T p q c d).val.e) := fun z h1 h2 => by
    have := x z h1 h2
    simp only [val_bind, val_pure, decide_eq_true_eq, (H.ends z (fit z h1 h2)).1] at this
    exact this
  have ps : p ≤ (Clip.make T p q c d).val.s := y.1
  have eq' : (Clip.make T p q c d).val.e ≤ q := y.2
  have fc : (Clip.make T p q c d).val.c = c := rfl
  have fd : (Clip.make T p q c d).val.d = d := rfl
  refine ⟨?_, fun z h1 h2 => ?_, fun l h => ?_⟩
  · simp only [Clip.make, cost_bind, cost_pure]; omega
  · obtain ⟨e1, e2⟩ := H.ends z (fit z h1 h2)
    have e3 : ((Clip.make T p q c d).val.ends T z).val = (clampI c d (a z), clampI c d (b z)) := by
      simp only [Clip.ends, val_bind, val_pure, e1, fc, fd]; rfl
    refine ⟨e3, by simp only [Clip.ends, cost_bind, cost_pure]; omega, fun x => ?_⟩
    rw [e3, ← (H.is_ends.clamp c d).mem z x]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨h1, h2⟩, h.2⟩⟩
  · generalize (Clip.make T p q c d).val = K at key ps eq'
    simp only [Clip.hull, val_ite, cost_ite, val_bind, val_pure, cost_bind, cost_pure]
    have inside : ∀ z x, D z x ∧ (p ≤ z ∧ z ≤ q) ∧ c ≤ x ∧ x ≤ d → K.s ≤ z ∧ z ≤ K.e := fun z x ⟨h1, h2, h3⟩ => by
      have := (H.is_ends.mem z x).1 h1
      exact (key z h2.1 h2.2).1 ⟨by omega, by omega⟩
    have full : ∀ z x, D z x → K.s ≤ z → z ≤ K.e → ∃ x, D z x ∧ (p ≤ z ∧ z ≤ q) ∧ c ≤ x ∧ x ≤ d := fun z x h1 h2 h3 => by
      have h4 : p ≤ z ∧ z ≤ q := ⟨by omega, by omega⟩
      obtain ⟨x', a1, a2⟩ := (H.is_ends.meets hcd z).2 ⟨⟨x, h1⟩, (key z h4.1 h4.2).2 ⟨h2, h3⟩⟩
      exact ⟨x', a1, h4, a2⟩
    by_cases hh : max l K.s ≤ min h K.e
    · simp only [hh, ↓reduceIte]
      obtain ⟨⟨s1, s2, s3⟩, s4⟩ := H.succ (max l K.s) (fit _ (by omega) (by omega))
      obtain ⟨⟨t1, t2, t3⟩, t4⟩ := H.pred (min h K.e) (fit _ (by omega) (by omega))
      refine ⟨fun z x h1 h2 h3 => ?_, fun hle => ?_, by omega⟩
      · have := inside z x h3
        exact ⟨s3 z x (by omega) h3.1, t3 z x (by omega) h3.1⟩
      · obtain ⟨x1, hx1⟩ := s2 (by omega)
        obtain ⟨x2, hx2⟩ := t2 (by omega)
        exact ⟨⟨by omega, by omega⟩, full _ x1 hx1 (by omega) (by omega), full _ x2 hx2 (by omega) (by omega)⟩
    · simp only [hh, ↓reduceIte]
      refine ⟨fun z x h1 h2 h3 => ?_, fun hle => by omega, by omega⟩
      have := inside z x h3; omega

end RangeLIS.BelowHalf.Store
