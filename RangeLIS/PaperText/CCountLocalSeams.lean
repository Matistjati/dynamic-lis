import RangeLIS.PaperText.CCountSeams

/-! # Counts, 5: the seams of the trees at a local event (§"Changing the copy") -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {Q : ℕ} {C : View Q} {c : ℕ × ℕ} {W : ℕ × ℕ}

/-- The two ends of a set `E` of rows: every pair `x < x'` with exactly one row in `E` has one of them in `(x,x']`, if `E` is an interval. -/
theorem ends_between {E : Finset ℕ} (hE : ∀ a ∈ E, ∀ b ∈ E, ∀ x, a ≤ x → x ≤ b → x ∈ E) {x x' : ℕ} (hx : x < x') (h : (x ∈ E ∧ x' ∉ E) ∨ (x ∉ E ∧ x' ∈ E)) :
    ∃ t ∈ ({sInf (E : Set ℕ), E.sup id + 1} : Finset ℕ), x < t ∧ t ≤ x' := by
  classical
  have hn : E.Nonempty := by rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> exact ⟨_, h⟩
  have h0 : sInf (E : Set ℕ) ∈ E := by exact_mod_cast Nat.sInf_mem (s := (E : Set ℕ)) hn
  have h1 : E.sup id ∈ E := by obtain ⟨y, hy, e⟩ := exists_mem_eq_sup E hn id; rw [e]; exact hy
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · refine ⟨_, by simp, Nat.lt_succ_of_le (le_sup (f := id) a), ?_⟩
    by_contra h5; exact b (hE x a _ h1 x' hx.le (by omega))
  · refine ⟨sInf (E : Set ℕ), by simp, ?_, Nat.sInf_le b⟩
    by_contra h5; exact a (hE _ h0 x' b x (not_lt.1 h5) hx.le)

/-- A window without `k*` "does not change, because all scores that belong to it are about chains with keys in `W`". -/
theorem loc_none {M : ℕ} {P : Finset (ℕ × ℕ)} (hk : ¬ (W.1 < c.2 ∧ c.2 ≤ W.2)) {x : ℕ} (hx : W.1 ≤ x) {p : ℕ × ℕ} (hp : p.2 ≤ W.2) :
    ch (insert c P) (0, x) p = ch P (0, x) p ∧ (∀ z ≤ W.2, T M (insert c P) x z = T M P x z) ∧
    (W.1 ≤ p.2 → ∀ z ≤ W.2, ch (insert c P) p (M, z) = ch P p (M, z)) := by
  refine ⟨ch_insert_of_not fun h => hk ?_, fun z hz => ch_insert_of_not fun h => hk ?_, fun h1 z hz => ch_insert_of_not fun h => hk ?_⟩
  · have a := h.1.2; have b := h.2.2; dsimp only at a; omega
  · have a := h.1.2; have b := h.2.2; dsimp only at a b; omega
  · have a := h.1.2; have b := h.2.2; dsimp only at b; omega

/-- **"So by (F1) the tree has `O(S)` seams"**: at most two for each band, and none if the window does not contain `k*`. `K` is any set of keys, so this
holds for the large tree and for its companion. -/
theorem loc_short (h : IsPair C c) (hW : W ∈ windows C.M C.Y C.P0 C.S) (K : Finset ℕ) :
    #(shortSeams C.M C.P (insert c C.P) K C.f C.f W) ≤ 2 * #(bandStarts C c W) ∧
    (¬ (W.1 < c.2 ∧ c.2 ≤ W.2) → #(shortSeams C.M C.P (insert c C.P) K C.f C.f W) = 0) := by
  classical
  have hWY := (windows_basic h.dn.P0 h.dn.hS h.dn.hY hW).2.1
  constructor
  · let G := fun z => gain C.M (insert c C.P) C.P W.1 c.2 z
    let B := (bandStarts C c W).biUnion fun s => {sInf (G s : Set ℕ), (G s).sup id + 1}
    have hB : #B ≤ 2 * #(bandStarts C c W) := by
      refine card_biUnion_le.trans ((sum_le_sum fun s _ => card_le_two).trans ?_); rw [sum_const, smul_eq_mul, mul_comm]
    refine (card_seams (B := B) (fun _ _ _ _ e => e) ?_).trans hB
    rintro x x' ⟨⟨a1, a2, a3, -⟩, z, ⟨_, z1⟩, ⟨z2, _⟩, hne⟩
    simp only [winRows, mem_filter, mem_Ico] at a1 a2
    change x < x' at a3
    have i1 := T_insert (M := C.M) (P := C.P) (c := c) x z; have i2 := T_insert (M := C.M) (P := C.P) (c := c) x' z
    have g : ∀ y, W.1 ≤ y → (y ∈ G z ↔ T C.M C.P y z < T C.M (insert c C.P) y z) := fun y hy => by
      change y ∈ gain _ _ _ _ _ _ ↔ _
      rw [mem_gain]
      refine ⟨fun h1 => h1.2.2, fun h1 => ⟨hy, ?_, h1⟩⟩
      by_contra h2; have := (T_insert (M := C.M) (P := C.P) (c := c) y z).2.2.1 (not_lt.1 h2); omega
    have hx : (x ∈ G z ∧ x' ∉ G z) ∨ (x ∉ G z ∧ x' ∈ G z) := by
      rw [g x a1.1.1, g x' a2.1.1]; dsimp only at hne; omega
    have hn : (G z).Nonempty := by rcases hx with ⟨h, -⟩ | ⟨-, h⟩ <;> exact ⟨_, h⟩
    have hkz : c.2 ≤ z := by
      obtain ⟨y, hy⟩ := hn; have := (mem_gain.1 hy).2.2
      by_contra h2; have := (T_insert (M := C.M) (P := C.P) (c := c) y z).2.2.2 (not_le.1 h2); omega
    obtain ⟨s0, s1, hb, b1, b2, e⟩ := exists_band hkz z1 hn
    obtain ⟨t, ht, ht'⟩ := ends_between (fun a ha b hb y => h.gain_interval (z1.trans hWY) ha hb) a3 hx
    refine ⟨t, mem_biUnion.2 ⟨s0, mem_filter.2 ⟨mem_Icc.2 ⟨hb.lo, b1.trans z1⟩, s1, hb⟩, ?_⟩, ht'⟩
    change t ∈ ({sInf (gain C.M (insert c C.P) C.P W.1 c.2 s0 : Set ℕ), (gain C.M (insert c C.P) C.P W.1 c.2 s0).sup id + 1} : Finset ℕ)
    rw [← e]; exact ht
  · intro hk
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨⟨a1, a2, -, -⟩, z, z1, z2, hne⟩ := mem_seams.1 hp
    simp only [winRows, mem_filter, mem_Ico] at a1 a2
    refine hne ?_
    dsimp only
    rw [(loc_none (M := C.M) (P := C.P) hk a1.1.1 (p := (0, W.2)) le_rfl).2.1 z z1.2, (loc_none (M := C.M) (P := C.P) hk a2.1.1 (p := (0, W.2)) le_rfl).2.1 z z1.2]

/-- "Each `a_i` changes on an interval of rows" (`lem:one-point`), for a pivot `p`. -/
theorem fst_interval (h : IsPair C c) {p : ℕ × ℕ} (hp : p ∈ C.P0) {a b x : ℕ} (ha : ch C.P (0, a) p < ch (insert c C.P) (0, a) p)
    (hb : ch C.P (0, b) p < ch (insert c C.P) (0, b) p) (h1 : a ≤ x) (h2 : x ≤ b) : ch C.P (0, x) p < ch (insert c C.P) (0, x) p := by
  by_contra h3
  have hcp := h.uP.pos c (mem_insert_self _ _); have hck := h.uP.key c (mem_insert_self _ _)
  have pp := h.dn.P0.pos p hp; have pk := h.dn.P0.key p hp
  have hbc : SLt (0, b) c ∧ c ≤ p := by
    by_contra h4; rw [ch_insert_of_not h4] at hb; exact absurd hb (lt_irrefl _)
  have b2 := hbc.1.2; dsimp only at b2
  have e : ch (insert c C.P) (0, x) p = ch C.P (0, x) p := le_antisymm (not_lt.1 h3) (ch_insert_le _ _).1
  have vx : ∀ y, y ≤ b → IsVtx C.M C.Y (0, y) := fun y hy => ⟨Nat.zero_le _, by dsimp only; omega⟩
  rcases gain_dir h.new h.uP (vx x h2) ⟨pp.2, pk.2⟩ ⟨hcp.1, by dsimp only; omega⟩ hbc.2 e with d | d
  · have := d (0, a) p (vx a (h1.trans h2)) ⟨pp.2, pk.2⟩ le_rfl h1 le_rfl le_rfl; omega
  · have := d (0, b) p (vx b le_rfl) ⟨pp.2, pk.2⟩ le_rfl h2 le_rfl le_rfl; omega

/-- **"So the first tree has at most two seams for each pivot, together at most `2r`"**, and none if the window does not contain `k*`. -/
theorem loc_first (h : IsPair C c) (K : Finset ℕ) (D q : ℕ) :
    #(firstSeams C.P (insert c C.P) K C.f C.f W (layer C.P0 W D q)) ≤ 2 * #(layer C.P0 W D q) ∧
    (¬ (W.1 < c.2 ∧ c.2 ≤ W.2) → #(firstSeams C.P (insert c C.P) K C.f C.f W (layer C.P0 W D q)) = 0) := by
  classical
  constructor
  · let E := fun p : ℕ × ℕ => (range p.2).filter fun x => ch C.P (0, x) p < ch (insert c C.P) (0, x) p
    let B := (layer C.P0 W D q).biUnion fun p => {sInf (E p : Set ℕ), (E p).sup id + 1}
    have hB : #B ≤ 2 * #(layer C.P0 W D q) := by
      refine card_biUnion_le.trans ((sum_le_sum fun s _ => card_le_two).trans ?_); rw [sum_const, smul_eq_mul, mul_comm]
    refine (card_seams (B := B) (fun _ _ _ _ e => e) ?_).trans hB
    rintro x x' ⟨⟨a1, a2, a3, -⟩, p, ⟨p1, p2⟩, ⟨_, p3⟩, hne⟩
    change x < x' at a3
    have i1 := ch_insert_le (P := C.P) (c := c) (0, x) p; have i2 := ch_insert_le (P := C.P) (c := c) (0, x') p
    have g : ∀ y, y < p.2 → (y ∈ E p ↔ ch C.P (0, y) p < ch (insert c C.P) (0, y) p) := fun y hy => by simp [E, hy]
    have hx : (x ∈ E p ∧ x' ∉ E p) ∨ (x ∉ E p ∧ x' ∈ E p) := by
      rw [g x p2, g x' p3]; simp only [fstVal] at hne; omega
    have hI : ∀ a ∈ E p, ∀ b ∈ E p, ∀ y, a ≤ y → y ≤ b → y ∈ E p := fun a ha b hb y h1 h2 => by
      have hb' := mem_filter.1 hb
      exact mem_filter.2 ⟨mem_range.2 (lt_of_le_of_lt h2 (mem_range.1 hb'.1)), fst_interval h (layer_pts p1).1 (mem_filter.1 ha).2 hb'.2 h1 h2⟩
    obtain ⟨t, ht, ht'⟩ := ends_between hI a3 hx
    exact ⟨t, mem_biUnion.2 ⟨p, p1, ht⟩, ht'⟩
  · intro hk
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨⟨a1, a2, -, -⟩, p, ⟨p1, -⟩, -, hne⟩ := mem_seams.1 hs
    simp only [winRows, mem_filter, mem_Ico] at a1 a2
    refine hne ?_
    simp only [fstVal]
    rw [(loc_none (M := C.M) (P := C.P) hk a1.1.1 (layer_pts p1).2.2).1, (loc_none (M := C.M) (P := C.P) hk a2.1.1 (layer_pts p1).2.2).1]

/-- The second tree of a layer does not change if the window does not contain `k*`. ("The second tree has only `r` rows, and we build it again" otherwise.) -/
theorem loc_second (hC : IsView C) (hk : ¬ (W.1 < c.2 ∧ c.2 ≤ W.2)) (D q : ℕ) :
    ∀ p ∈ layer C.P0 W D q, ∀ z ≤ W.2, sndVal C.M (insert c C.P) C.K C.f W z p = sndVal C.M C.P C.K C.f W z p := fun p hp z hz => by
  have hl := layer_pts hp
  obtain ⟨y, hy⟩ := exists_bestIn (fstVal C.P C.f p) (legRows_nonempty hC hp)
  have hv : ∀ x ∈ legRows C.K W p, fstVal (insert c C.P) C.f p x = fstVal C.P C.f p x := fun x hx => by
    unfold fstVal; rw [(loc_none (M := C.M) (P := C.P) hk (mem_legRows.1 hx).1 hl.2.2).1]
  have hy' : BestIn (legRows C.K W p) (fstVal (insert c C.P) C.f p) y := ⟨hy.1, fun x hx => by rw [hv x hx, hv y hy.1]; exact hy.2 x hx⟩
  unfold sndVal
  rw [wt_eq hy, wt_eq hy', hv y hy.1, (loc_none (M := C.M) (P := C.P) hk le_rfl hl.2.2).2.2 hl.2.1.le z hz]

end RangeLIS.PaperText.Cube
