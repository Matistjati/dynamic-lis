import RangeLIS.PaperText.DScoresBands

/-!
# (F1) for the program, 4: the structure of a short window

The state: the strip of all points of the window between the lowest and the highest staircase (`shortOps`, on top of `stripOps` as in `F1_steps`),
the tree of the positions, and the window.  A change returns the list of the changed starts and the list of the bands.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock

/-- Sums of prices are prices. -/
theorem units (R R' : Price) (a b d : ℕ) : ∃ Q : Price, ∀ n, a * R.unit n 0 + b * R'.unit n 0 + d ≤ Q.unit n 0 := by
  refine ⟨⟨a * R.c + b * R'.c + d, max R.e R'.e⟩, fun n => ?_⟩
  have L1 : 1 ≤ lg n := Nat.succ_pos _
  have h1 := Nat.mul_le_mul_left (a * R.c) (Nat.pow_le_pow_right L1 (le_max_left R.e R'.e))
  have h2 := Nat.mul_le_mul_left (b * R'.c) (Nat.pow_le_pow_right L1 (le_max_right R.e R'.e))
  have h3 := Nat.mul_le_mul_left d (Nat.one_le_pow (max R.e R'.e) _ L1)
  unfold Price.unit
  dsimp only
  calc a * (R.c * lg n ^ R.e * (0 + 1)) + b * (R'.c * lg n ^ R'.e * (0 + 1)) + d
      = a * R.c * lg n ^ R.e + b * R'.c * lg n ^ R'.e + d * 1 := by ring
    _ ≤ a * R.c * lg n ^ max R.e R'.e + b * R'.c * lg n ^ max R.e R'.e + d * lg n ^ max R.e R'.e := by omega
    _ = _ := by ring

/-- The program of the library for a short window; the block is the strip `0 < position ≤ M`. -/
def shortProg (M Y : ℕ) := shortOps (stripOps domOps) (M + Y) 0 M

/-- The starts where a piece begins, and those after its end. -/
def startsS : List Band → Steps (List ℕ)
  | [] => do tick; return []
  | b :: bs => do
    tick
    let r ← startsS bs
    return (b.r0.getD 0).toNat :: (b.r1 + 1).toNat :: r

theorem startsS_spec (bs : List Band) : (∀ b ∈ bs, (b.r0.getD 0).toNat ∈ (startsS bs).val ∧ (b.r1 + 1).toNat ∈ (startsS bs).val) ∧
    (startsS bs).val.length = 2 * bs.length ∧ (startsS bs).cost = bs.length + 1 := by
  induction bs with
  | nil => simp [startsS]
  | cons b bs ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [startsS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, h2, h3]
    refine ⟨fun b' hb => ?_, by omega, by omega⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · simp
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h1 b' hb).1), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h1 b' hb).2)⟩

/-- The structure of a short window: the strip, the tree of the positions, the window. -/
abbrev Short := K9.Whole (K6.Strip CellSum) × SegMap × (ℕ × ℕ)

/-- `T(x,z)`. -/
def read1 (M Y : ℕ) (s : Short) (x z : ℕ) : Steps ℤ := (shortProg M Y).read s.1 x z

/-- The build, from the points of the window by increasing position. -/
def build1 (M Y : ℕ) (l : List (ℕ × ℕ)) (W : ℕ × ℕ) : Steps Short := do
  let Z ← mapL cz l
  let s ← (shortProg M Y).build (wz W 0) Z
  let m ← (do let m ← mapOps.const (M + Y) 0; fillS l m)
  return (s, m, W)

/-- The point `c` appears or disappears: the new structure, the changed starts, the bands. -/
def event1 (M Y : ℕ) (s : Short) (c : ℕ × ℕ) : Steps (Short × List ℕ × List (ℕ × ℕ × ℕ)) := do
  let t ← tagS s.2.1 c
  let o ← (shortProg M Y).event s.1 (cz c) t.1
  let xs ← startsS o.2.2
  let L ← mergeS s.2.2 c.2 o.2.2
  let B ← mapL (fun e : Piece => (e.1, e.2.1, e.2.2.1)) L
  return ((o.2.1, t.2, s.2.2), xs, B)

/-- `s` is the structure of the points of `P` with keys in `W`. -/
def Is1 (M Y : ℕ) (P : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (s : Short) : Prop :=
  IsPts M Y (inWin P W) ∧ W.2 ≤ Y ∧ s.2.2 = W ∧ IsTag (M + Y) s.2.1 (inWin P W) ∧
    ∃ T, 1 ≤ T ∧ K9.shortInv (stripInv domInv) T (M + Y) 0 M s.1 (wz W 0) (gz (inWin P W)) 0

variable {M Y : ℕ} {P P' : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {W : ℕ × ℕ}

theorem cz_start (x : ℕ) : cz (0, x) = ((0 : ℤ), (x : ℤ)) := by unfold cz; norm_num

/-- The transfer of the window is the score of the library. -/
theorem T_gz (h : IsPts M Y (inWin P W)) {x z : ℕ} (h1 : W.1 ≤ x) (h2 : x ≤ z) (h3 : z ≤ W.2) :
    score (gz (inWin P W)) ((0 : ℤ), (x : ℤ)) ((M : ℤ), (z : ℤ)) = T M P x z := by
  have := score_gz h (u := (0, x)) (v := (M, z)) ⟨Nat.zero_le _, h2⟩
  rw [cz_start] at this
  exact this.trans (ch_inWin (u := (0, x)) (v := (M, z)) h1 h3)

/-- What the pieces of the library say about the two states without and with the point `c`. -/
theorem bands_of {Q : Finset (ℕ × ℕ)} (hc : c ∉ Q) (hQ : IsPts M Y (insert c Q)) (h1 : W.1 < c.2) (h2 : c.2 ≤ W.2) {bs : List Band}
    (h : IsBands (wz W 0) (gz (inWin Q W)) (gz (inWin (insert c Q) W)) 0 M bs) :
    F1b M (insert c Q) Q W c.2 ((mergeS W c.2 bs).val.map fun e : Piece => (e.1, e.2.1, e.2.2.1)) ∧
    ∀ x z, W.1 < x → x ≤ z → z ≤ W.2 → T M (insert c Q) x z - T M (insert c Q) (x-1) z ≠ T M Q x z - T M Q (x-1) z → x ∈ (startsS bs).val := by
  obtain ⟨h3, h4, -⟩ := h
  have pQ := inWin_pts (W := W) (hQ.mono (subset_insert c Q))
  have pQ' := inWin_pts (W := W) hQ
  have key : ∀ x z : ℕ, W.1 ≤ x → x ≤ z → z ≤ W.2 → (T M (insert c Q) x z ≠ T M Q x z ↔ ∃ b ∈ bs, b.Col z ∧ b.Row x) := fun x z a1 a2 a3 => by
    rw [← T_gz pQ a1 a2 a3, ← T_gz pQ' a1 a2 a3]
    exact h3 x z (by exact_mod_cast a2) (wz_covers.2 ⟨by exact_mod_cast a1, by exact_mod_cast a3⟩)
  obtain ⟨m1, m2, m3, m4⟩ := mergeS_spec (W := W) (k := c.2) bs h4
  constructor
  · constructor
    · intro s0 s1 hb
      obtain ⟨e, he, e1, e2, e3⟩ := merged_band m1 (G := gain M (insert c Q) Q W.1 c.2) (fun z z1 z2 x => by
        rw [mem_gain, and_assoc, and_congr_right_iff]
        intro x1
        rw [and_congr_right_iff]
        intro x2
        rw [← key x z x1 (by omega) z2]
        have := (T_insert (M := M) (P := Q) (c := c) x z).1
        exact ⟨fun h => by omega, fun h => by omega⟩) hb.le hb.lo hb.hi hb.ne hb.same hb.left hb.right
      exact List.mem_map.2 ⟨e, he, by rw [e1, e2, e3]⟩
    · intro b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      exact ⟨(m1.box e he).1.2.1, (m1.box e he).1.2.2⟩
  · intro x z a1 a2 a3 ne
    have k1 := key x z (by omega) a2 a3
    have k2 := key (x-1) z (by omega) (by omega) a3
    have i1 := T_insert (M := M) (P := Q) (c := c) x z
    have i2 := T_insert (M := M) (P := Q) (c := c) (x-1) z
    obtain ⟨s1, -, -⟩ := startsS_spec bs
    by_cases g : T M (insert c Q) x z ≠ T M Q x z
    · have g' : ¬ T M (insert c Q) (x-1) z ≠ T M Q (x-1) z := fun g' => by omega
      obtain ⟨b, hb, b1, b2, b3⟩ := k1.1 g
      have b4 : ¬ b.Row ((x-1 : ℕ) : ℤ) := fun h => g' (k2.2 ⟨b, hb, b1, h⟩)
      rcases hr : b.r0 with _ | r
      · exact absurd ⟨by simp [hr], by omega⟩ b4
      · have b5 : r = x := by
          by_contra q
          have := b2 r hr
          exact b4 ⟨fun c hc => by rw [hr, Option.mem_some_iff] at hc; omega, by omega⟩
        have := (s1 b hb).1
        rw [hr, b5] at this; simpa using this
    · have g' : T M (insert c Q) (x-1) z ≠ T M Q (x-1) z := by omega
      obtain ⟨b, hb, b1, b2, b3⟩ := k2.1 g'
      have b4 : ¬ b.Row (x : ℤ) := fun h => g (k1.2 ⟨b, hb, b1, h⟩)
      have b5 : b.r1 + 1 = x := by
        by_contra q
        exact b4 ⟨fun c hc => by have := b2 c hc; omega, by omega⟩
      have := (s1 b hb).2
      rw [b5] at this; simpa using this

/-- Coding keeps the length of the window. -/
theorem lis_coded (h : IsPts M Y (inWin P W)) (k : ℕ) :
    DynLIS.lis ((K9.coded (K9.frame (M + Y) 0 M) (wz W k) (gz (inWin P W)) 0 M).map Prod.snd) ≤ len (inWin P W) := by
  have pts : K9.Pts (M + Y) 0 M ((wz W k).pts (gz (inWin P W)) 0 M) := K9.pts_of (gz_sorted h) fun z hz => fit_gz h ((pts_gz h k) ▸ hz)
  have a := K9.lis_part pts fun _ => true
  rw [List.filter_eq_self.2 fun _ _ => rfl, pts_gz h k] at a
  unfold K9.coded; rw [pts_gz h k]
  exact a.trans (lis_gz h)

/-- **(F1) for the program**: there is one price `u = c·(lg n)^e`, `n = M+Y`, for all blocks and windows. -/
theorem short_spec : ∃ Q : Price, ∀ M Y : ℕ,
    (∀ {P W s}, Is1 M Y P W s → ∀ x z, W.1 ≤ x → x ≤ z → z ≤ W.2 → (read1 M Y s x z).val = T M P x z ∧ (read1 M Y s x z).cost ≤ Q.unit (M + Y) 0) ∧
    (∀ {S P P' W s c}, 1 ≤ S → Is1 M Y P W s → IsPts M Y P → IsPts M Y P' → Toggle c P P' → W.1 < c.2 → c.2 ≤ W.2 →
      len (inWin P W) ≤ 801 * S → len (inWin P' W) ≤ 801 * S → let out := event1 M Y s c
      Is1 M Y P' W out.val.1 ∧
      (∀ x z, W.1 < x → x ≤ z → z ≤ W.2 → T M P' x z - T M P' (x-1) z ≠ T M P x z - T M P (x-1) z → x ∈ out.val.2.1) ∧
      F1b M (P ∪ P') (P ∩ P') W c.2 out.val.2.2 ∧ out.val.2.1.length ≤ Q.unit (M + Y) 0 * S ∧ out.val.2.2.length ≤ Q.unit (M + Y) 0 * S ∧
      out.cost ≤ Q.unit (M + Y) 0 * S) ∧
    ∀ {S P W l}, 1 ≤ S → IsPts M Y P → W.2 ≤ Y → l.toFinset = inWin P W → l.Pairwise (fun a b => a.1 < b.1) → len (inWin P W) ≤ 800 * S →
      Is1 M Y P W (build1 M Y l W).val ∧ (build1 M Y l W).cost ≤ Q.unit (M + Y) 0 * (#(inWin P W) + 1) := by
  obtain ⟨R, hR⟩ := faceShort (stripGood domGood.2 (toggleStmt unitStmt)).2 unitStmt (toggleStmt unitStmt)
  obtain ⟨R', hT⟩ := tag_spec
  obtain ⟨Q, hQ⟩ := units R R' 8 1 6
  refine ⟨Q, fun M Y => ?_⟩
  have hQ := hQ (M + Y)
  have hR := fun T => hR T (M + Y) 0 M
  obtain ⟨t1, t2⟩ := hT (M + Y)
  simp only [ShortGoodS] at hR
  generalize R.unit (M + Y) 0 = u at *
  generalize R'.unit (M + Y) 0 = u' at *
  generalize Q.unit (M + Y) 0 = v at *
  refine ⟨?_, ?_, ?_⟩
  · rintro P W s ⟨hP, hW, -, -, T, hT1, hs⟩ x z x1 x2 x3
    obtain ⟨a, b⟩ := (hR T hT1).1 _ _ _ _ hs x z (by exact_mod_cast x2) (wz_covers.2 ⟨by exact_mod_cast x1, by exact_mod_cast x3⟩)
    exact ⟨a.trans (T_gz hP x1 x2 x3), b.trans (by omega)⟩
  · rintro S P P' W ⟨s, m, W'⟩ c hS ⟨pA, hW, rfl, hm, T, hT1, hs⟩ hP hP' ht h1 h2 l1 l2
    dsimp only at pA hW hm hs h1 h2 l1 l2 ⊢
    obtain ⟨e1, e2, e3⟩ := t1 (by omega : M ≤ M + Y) hm (inWin_pts hP) (inWin_pts hP') (ht.inWin h1 h2)
    have S2 : 1 ≤ 2 * S := by omega
    have pA' := inWin_pts (W := W') hP'
    -- the height of the text: `801 S` before and after, so the bound of the library holds with the threshold `2S`
    have hs' : K9.shortInv (stripInv domInv) (2 * S) (M + Y) 0 M s (wz W' 0) (gz (inWin P W')) 0 := by
      obtain ⟨i1, i2, i3, i4, -⟩ := hs
      refine ⟨i1, i2, i3, i4, ?_⟩
      have := lis_coded pA 0
      omega
    have fc : Fit (M + Y) (cz c).2 := by unfold Fit cz; dsimp only; omega
    have hh : (wz W' 0).Holds (cz c).2 := wz_holds.2 (by unfold cz; dsimp only; omega)
    have ev := (hR (2 * S) S2).2.2 s (wz W' 0) (gz (inWin P W')) 0 (gz (inWin P' W')) (cz c) (tagS m c).val.1 hs' (by omega) hh fc
    have fin : ∀ o : K9.Whole (K6.Strip CellSum), K9.shortInv (stripInv domInv) (2 * S) (M + Y) 0 M o (wz W' 0) (gz (inWin P' W')) (0+1) →
        Is1 M Y P' W' (o, (tagS m c).val.2, W') := by
      rintro o ⟨i1, i2, i3, i4, -⟩
      refine ⟨pA', hW, rfl, e2, 2 * S, S2, i1, i2, i3, i4, ?_⟩
      have := lis_coded pA' 0
      omega
    obtain ⟨Q0, hQ0, g, b⟩ : ∃ Q0, (c ∉ Q0 ∧ IsPts M Y (insert c Q0) ∧ P ∪ P' = insert c Q0 ∧ P ∩ P' = Q0 ∧ ((P = Q0 ∧ P' = insert c Q0) ∨ (P = insert c Q0 ∧ P' = Q0))) ∧
        (if (tagS m c).val.1 then Grew (gz (inWin P W')) (gz (inWin P' W')) (cz c) 0 M else Grew (gz (inWin P' W')) (gz (inWin P W')) (cz c) 0 M) ∧
        ((if (tagS m c).val.1 then gz (inWin P W') else gz (inWin P' W')) = gz (inWin Q0 W') ∧
          (if (tagS m c).val.1 then gz (inWin P' W') else gz (inWin P W')) = gz (inWin (insert c Q0) W')) := by
      have ins : ∀ {A : Finset (ℕ × ℕ)}, inWin (insert c A) W' = insert c (inWin A W') := fun {A} => by
        unfold inWin; rw [filter_insert, ite_eq_left ⟨h1, h2⟩]
      rcases ht with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
      · have t : (tagS m c).val.1 = true := e1.2 fun h => hc (mem_filter.1 h).1
        have g := grew_gz (A := inWin P W') (fun h => hc (mem_filter.1 h).1) (ins ▸ pA')
        exact ⟨P, ⟨hc, hP', by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩, by rw [t, ins]; exact g, by rw [t]; exact ⟨rfl, rfl⟩⟩
      · have t : (tagS m c).val.1 = false := by
          rw [← Bool.not_eq_true, e1, not_not]; exact mem_filter.2 ⟨mem_insert_self _ _, h1, h2⟩
        have g := grew_gz (A := inWin P' W') (fun h => hc (mem_filter.1 h).1) (ins ▸ pA)
        exact ⟨P', ⟨hc, hP, by simp, by simp, Or.inr ⟨rfl, rfl⟩⟩, by rw [t, ins]; exact g, by rw [t]; exact ⟨rfl, rfl⟩⟩
    obtain ⟨n1, n2, n3, n4, n5⟩ := hQ0
    have ev := ev g
    simp only [b.1, b.2] at ev
    obtain ⟨-, v2, v3, v4, v5⟩ := ev
    obtain ⟨w1, w2⟩ := bands_of n1 n2 h1 h2 v3
    obtain ⟨-, x1, x2⟩ := startsS_spec ((shortProg M Y).event s (cz c) (tagS m c).val.1).val.2.2
    obtain ⟨-, -, y1, y2⟩ := mergeS_spec (W := W') (k := c.2) ((shortProg M Y).event s (cz c) (tagS m c).val.1).val.2.2 v3.2.1
    simp only [event1, val_bind, val_pure, cost_bind, cost_pure, val_mapL, cost_mapL, List.length_map]
    change ((shortProg M Y).event s (cz c) (tagS m c).val.1).val.2.2.length ≤ _ at v4
    change ((shortProg M Y).event s (cz c) (tagS m c).val.1).cost ≤ _ at v5
    have q1 : 8 * (u * S) + u' * S + 6 * S ≤ v * S := by
      have := Nat.mul_le_mul_right S hQ
      have e : (8 * u + 1 * u' + 6) * S = 8 * (u * S) + u' * S + 6 * S := by ring
      omega
    have q2 : u * (2 * S) = 2 * (u * S) := by ring
    have q3 : u' * 1 ≤ u' * S := Nat.mul_le_mul_left _ hS
    rw [q2] at v4 v5
    refine ⟨fin _ v2, fun x z a1 a2 a3 ne => w2 x z a1 a2 a3 ?_, ?_, by omega, by omega, by omega⟩
    · rcases n5 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rw [p1, p2] at ne
      · exact ne
      · exact ne.symm
    · rw [n3, n4]; exact w1
  · intro S P W l hS hP hW e hl hlen
    have pA := inWin_pts (W := W) hP
    have hlist := list_gz pA e hl
    have hcard : l.length = #(inWin P W) := by rw [← length_gz, ← hlist, List.length_map]
    have hpts := pts_gz pA 0
    have few : (gz (inWin P W)).length ≤ M + Y := by
      rw [length_gz]
      have := card_le_card_of_injOn (s := inWin P W) (t := Icc 1 M) Prod.fst (fun c hc => mem_coe.2 (mem_Icc.2 (pA.pos c hc))) fun a ha b hb h => pA.inj_pos a ha b hb h
      rw [Nat.card_Icc] at this; omega
    -- the threshold only bounds the height, and the library charges `u·(m+T)`: `T = m+1` is enough, since the length is at most `m`
    have low : Low (#(inWin P W) + 1) (wz W 0) (gz (inWin P W)) 0 M := by
      unfold Low; rw [hpts]
      have h1 := lis_gz pA
      have h2 := len_le_card (inWin P W)
      change _ ≤ 800 * ((#(inWin P W) + 1) * 2 ^ 0)
      rw [pow_zero, mul_one]; omega
    obtain ⟨a, b⟩ := (hR (#(inWin P W) + 1) (by omega)).2.1 (wz W 0) (gz (inWin P W)) (gz_sorted pA) (small_gz pA) rfl (by rw [hpts]; exact few) low
    obtain ⟨m1, m2⟩ := t2 (by omega : M ≤ M + Y) pA e
    rw [hpts] at a b
    rw [length_gz] at b
    simp only [build1, val_bind, cost_bind, val_pure, cost_pure, val_mapL, cost_mapL, hlist] at m1 m2 ⊢
    refine ⟨⟨pA, hW, rfl, m1, _, by omega, a⟩, ?_⟩
    change ((shortProg M Y).build (wz W 0) (gz (inWin P W))).cost ≤ _ at b
    rw [hcard] at m2 ⊢
    have q := Nat.mul_le_mul_right (#(inWin P W) + 1) hQ
    have e1 : (8 * u + 1 * u' + 6) * (#(inWin P W) + 1) = 8 * (u * (#(inWin P W) + 1)) + u' * (#(inWin P W) + 1) + 6 * #(inWin P W) + 6 := by ring
    have e2 : u * (#(inWin P W) + (#(inWin P W) + 1)) ≤ u * (2 * (#(inWin P W) + 1)) := Nat.mul_le_mul_left _ (by omega)
    have e3 : u * (2 * (#(inWin P W) + 1)) = 2 * (u * (#(inWin P W) + 1)) := by ring
    omega

end RangeLIS.PaperText.Cube
