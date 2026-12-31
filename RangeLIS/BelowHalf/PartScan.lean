module

public import RangeLIS.BelowHalf.PartBins

/-!
# Range LIS with both operations below `√n`, part 6: the counted scan for the bins

**`binsS_spec`**: from the points with heights in `(c, hi]`, in any order, `binsS` returns the runs of the bins of `j ↦ H(c, j)` for `lo ≤ j ≤ hi`, with all
gaps between the heights of points. `binsS_cost`: at most `26 (lg N) (m + 1)` steps for `m ≤ N` points.

After the points up to a height are read, the tree holds the tails of their columns, in the order of the heights. So its size is `H(c, j)` (`O2.lis_keys`)
for all `j` from there to the next height. The width follows the size: it is doubled at most once for each point, since the size grows by at most one.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS
open DynLIS (le_lis lis_append_singleton)
open DynLIS.CubeOuter (lg)
open DynLIS.CubeOuter.O2 (push byKey Tails Keyed tails_nil lis_keys sort_keyed msort_steps)
open DynLIS.CubeBlock.K3 (two_le_lg)

variable {B S : ℕ}

theorem lis_mono {l l' : List ℤ} (h : l.Sublist l') : DynLIS.lis l ≤ DynLIS.lis l' := by
  obtain ⟨s, hs, hinc, e⟩ := DynLIS.exists_lis l
  rw [← e]; exact le_lis (hs.trans h) hinc

theorem lis_snoc (l : List ℤ) (z : ℤ) : DynLIS.lis l ≤ DynLIS.lis (l ++ [z]) ∧ DynLIS.lis (l ++ [z]) ≤ DynLIS.lis l + 1 := by
  rw [lis_append_singleton]
  have : DynLIS.lis (l.filter (· < z)) ≤ DynLIS.lis l := lis_mono List.filter_sublist
  omega

/-- The longest chain among the keys up to the height `j`. -/
def upTo (K : List Point) (j : ℤ) : ℕ := DynLIS.lis ((K.filter fun z => decide (z.2 ≤ j)).map Prod.fst)

theorem runs_spec (hB : 0 < B) (hS : 0 < S) {K : List Point} (hK : Keyed K) {hi : ℤ} (top : ∀ z ∈ K, z.2 ≤ hi) :
    ∀ (ks pre : List Point) (t : Ordnode ℤ) (e wd : ℕ) (st : ℤ), K = pre ++ ks → Tails t (pre.map Prod.fst) → Wd B S (DynLIS.lis (pre.map Prod.fst)) e wd →
      st ≤ hi → (∀ z ∈ ks, st ≤ z.2) →
      (∀ j, st ≤ j → j ≤ hi → (∀ z ∈ ks, j < z.2) → binNo B S (upTo K j) = binNo B S (DynLIS.lis (pre.map Prod.fst))) →
      Runs (fun j => binNo B S (upTo K j)) B hi st (runs B hi t e wd st ks).val := by
  intro ks
  induction ks with
  | nil =>
    intro pre t e wd st _ ht hw hst _ inv
    have k0 := inv st le_rfl hst (by simp)
    have := Runs.last (key := fun j => binNo B S (upTo K j)) (B := B) hst fun j h1 h2 => by
      rw [inv j h1 h2 (by simp), k0]
    rw [k0, hw.eq hB hS, ← ht.size] at this
    exact this
  | cons p ks ih =>
    intro pre t e wd st eK ht hw hst hks inv
    have ht' : Tails (push p.1 t).val ((pre ++ [p]).map Prod.fst) := by rw [List.map_append]; exact ht.push p.1
    have sn := lis_snoc (pre.map Prod.fst) p.1
    have e0 : (pre ++ [p]).map Prod.fst = pre.map Prod.fst ++ [p.1] := by simp
    rw [← e0] at sn
    have hw' := hw.next hB hS sn.1 sn.2
    have eK' : K = (pre ++ [p]) ++ ks := by rw [eK]; simp
    have hK' : Keyed (pre ++ p :: ks) := eK ▸ hK
    obtain ⟨-, kp, cross⟩ := List.pairwise_append.1 hK'
    have above : ∀ z ∈ ks, p.2 ≤ z.2 := fun z hz => by have : p.2 < z.2 ∨ p.2 = z.2 ∧ z.1 < p.1 := (List.pairwise_cons.1 kp).1 z hz; omega
    have below : ∀ z ∈ pre, z.2 ≤ p.2 := fun z hz => by have : z.2 < p.2 ∨ z.2 = p.2 ∧ p.1 < z.1 := cross z hz p (by simp); omega
    have hp : p.2 ≤ hi := top p (by rw [eK]; simp)
    -- from the height of `p` on, up to the next height
    have here : ∀ j, p.2 ≤ j → (∀ z ∈ ks, j < z.2) → upTo K j = DynLIS.lis ((pre ++ [p]).map Prod.fst) := fun j h1 h2 => by
      rw [upTo, eK', List.filter_append, List.filter_eq_self.2 fun z hz => ?_, List.filter_eq_nil_iff.2 fun z hz => ?_, List.append_nil]
      · have := h2 z hz; simp only [decide_eq_true_eq]; omega
      · rcases List.mem_append.1 hz with hz | hz
        · have := below z hz; simp only [decide_eq_true_eq]; omega
        · rw [List.mem_singleton.1 hz]; simpa using h1
    have old := hw.eq hB hS
    have new := hw'.eq hB hS
    rw [← ht.size] at old
    rw [← ht'.size] at new hw'
    simp only [runs, val_bind]
    rw [← new, ← old, ht'.size, ht.size]
    rw [ht'.size] at hw'
    by_cases same : binNo B S (DynLIS.lis ((pre ++ [p]).map Prod.fst)) = binNo B S (DynLIS.lis (pre.map Prod.fst))
    · rw [if_pos same]
      refine ih _ _ _ _ st eK' ht' hw' hst (fun z hz => hks z (by simp [hz])) fun j h1 h2 h3 => ?_
      by_cases hj : j < p.2
      · rw [same]
        exact inv j h1 h2 fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ hj) (h3 z)
      · rw [here j (by omega) h3]
    · rw [if_neg same]
      have rest := ih _ _ _ _ p.2 eK' ht' hw' hp above fun j h1 _ h3 => by rw [here j h1 h3]
      by_cases hs : p.2 ≤ st
      · rw [if_pos hs]
        obtain rfl : st = p.2 := le_antisymm (hks p (by simp)) hs
        exact rest
      · rw [if_neg hs]
        simp only [val_bind, val_pure]
        have k0 : ∀ j, st ≤ j → j ≤ p.2 - 1 → binNo B S (upTo K j) = binNo B S (DynLIS.lis (pre.map Prod.fst)) := fun j h1 h2 =>
          inv j h1 (by omega) fun z hz => by
            rcases List.mem_cons.1 hz with rfl | hz
            · omega
            · have := above z hz; omega
        have k1 := k0 st le_rfl (by omega)
        have grow : DynLIS.lis ((pre ++ [p]).map Prod.fst) ≤ upTo K p.2 := by
          refine lis_mono (List.Sublist.map _ ?_)
          rw [eK', List.filter_append, List.filter_eq_self.2 fun z hz => ?_]
          · exact List.sublist_append_left _ _
          · rcases List.mem_append.1 hz with hz | hz
            · simpa using below z hz
            · rw [List.mem_singleton.1 hz]; simp
        have m1 := binNo_mono hB hS sn.1
        have m2 := binNo_mono hB hS grow
        have := Runs.cons (key := fun j => binNo B S (upTo K j)) (B := B) (hi := hi) (st := st) (e := p.2 - 1) (by omega)
          (fun j h1 h2 => by rw [k0 j h1 h2, k1]) (by rw [k1, sub_add_cancel]; omega) (by rw [sub_add_cancel]; exact rest)
        rw [k1] at this
        exact this

theorem runs_cost {N : ℕ} (hi : ℤ) : ∀ (ks pre : List Point) (t : Ordnode ℤ) (e wd : ℕ) (st : ℤ), Tails t (pre.map Prod.fst) → pre.length + ks.length ≤ N →
    (runs B hi t e wd st ks).cost ≤ 21 * lg N * ks.length + 1 := by
  intro ks
  induction ks with
  | nil => intro pre t e wd st _ _; simp [runs]
  | cons p ks ih =>
    intro pre t e wd st ht le
    rw [List.length_cons] at le
    have h0 := two_le_lg N
    have h1 := ht.push_cost (N := N) (by simp; omega) p.1
    have h2 := fun e wd st => ih (pre ++ [p]) (push p.1 t).val e wd st (by simpa using ht.push p.1) (by simp; omega)
    simp only [runs, cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons, Nat.mul_succ]
    split_ifs <;>
    · rename_i h3
      first
      | (have := h2 (e + 1) (2 * wd) st; omega)
      | (have := h2 (e + 1) (2 * wd) p.2; omega)
      | (have := h2 e wd st; omega)
      | (have := h2 e wd p.2; omega)

/-! ### In terms of scores -/

/-- The bin of `H(c, j)`. -/
def keyUp (B S : ℕ) (X : List Point) (x₀ x₁ c j : ℤ) : ℕ := binNo B S (strip X x₀ x₁ c j).toNat

theorem upTo_eq {K X : List Point} (hK : Keyed K) (hX : Sorted X) (mem : ∀ z, z ∈ K ↔ z ∈ X) {x₀ x₁ c : ℤ}
    (inside : ∀ z ∈ X, x₀ < z.1 ∧ z.1 ≤ x₁ ∧ c < z.2) (j : ℤ) : upTo K j = (strip X x₀ x₁ c j).toNat := by
  unfold upTo strip score
  rw [Int.toNat_natCast]
  refine lis_keys (hK.filter _) (hX.filter _) fun z => ?_
  simp only [List.mem_filter, WaveLIS.interior, decide_eq_true_eq, mem z]
  constructor
  · rintro ⟨m, h⟩; have := inside z m; exact ⟨m, this.1, this.2.2, this.2.1, h⟩
  · rintro ⟨m, h⟩; exact ⟨m, h.2.2.2⟩

/-- **The scan is right.** -/
theorem binsS_spec (hB : 0 < B) (hS : 0 < S) {Z X : List Point} (hX : Sorted X) (perm : Z.Perm X) {x₀ x₁ c lo hi : ℤ}
    (inside : ∀ z ∈ X, x₀ < z.1 ∧ z.1 ≤ x₁ ∧ c < z.2) (range : ∀ z ∈ X, lo ≤ z.2 ∧ z.2 ≤ hi) (hl : lo ≤ hi) :
    Runs (keyUp B S X x₀ x₁ c) B hi lo (binsS B S lo hi Z).val := by
  have nd : X.Nodup := hX.imp fun h e => h.ne (congrArg Prod.fst e)
  have hK : Keyed (msort byKey Z.length Z).1 := sort_keyed (perm.nodup_iff.2 nd) le_rfl
  have mem : ∀ z, z ∈ (msort byKey Z.length Z).1 ↔ z ∈ X := fun z => ((msort_perm byKey Z.length Z).trans perm).mem_iff
  have h := runs_spec hB hS hK (fun z hz => (range z ((mem z).1 hz)).2) (msort byKey Z.length Z).1 [] .nil 0 S lo rfl tails_nil (wd_zero hB hS) hl
    (fun z hz => (range z ((mem z).1 hz)).1) fun j _ _ h3 => by
      rw [upTo, List.filter_eq_nil_iff.2 fun z hz => by have := h3 z hz; simp only [decide_eq_true_eq]; omega]
  have e : (fun j => binNo B S (upTo (msort byKey Z.length Z).1 j)) = keyUp B S X x₀ x₁ c := funext fun j => by
    rw [keyUp, upTo_eq hK hX mem inside]
  rw [e] at h
  simpa only [binsS, val_bind, val_lenL, val_ofPair] using h

theorem binsS_cost {N : ℕ} (lo hi : ℤ) (Z : List Point) (h : Z.length ≤ N) : (binsS B S lo hi Z).cost ≤ 26 * lg N * (Z.length + 1) := by
  have h0 := two_le_lg N
  have h1 := msort_steps (N := N) byKey Z.length Z h
  have h2 := runs_cost (B := B) (N := N) hi (msort byKey Z.length Z).1 [] .nil 0 S lo tails_nil (by simpa [(msort_perm byKey Z.length Z).length_eq] using h)
  rw [(msort_perm byKey Z.length Z).length_eq] at h2
  simp only [binsS, cost_bind, cost_lenL, cost_ofPair, val_lenL, val_ofPair]
  have e1 : 26 * lg N * (Z.length + 1) = 4 * lg N * Z.length + 21 * lg N * Z.length + lg N * Z.length + 26 * lg N := by ring
  have e2 : 2 * Z.length ≤ lg N * Z.length := Nat.mul_le_mul_right _ h0
  omega

theorem binsS_length (hB : 0 < B) (hS : 0 < S) {X : List Point} {x₀ x₁ c lo hi : ℤ} {bs : List Bin} (h : Runs (keyUp B S X x₀ x₁ c) B hi lo bs) {N : ℕ}
    (le : X.length ≤ N) : bs.length ≤ B * (lg N + 1) := by
  have h1 := h.length
  have h2 : (strip X x₀ x₁ c hi).toNat ≤ N := by
    unfold strip score
    rw [Int.toNat_natCast]
    exact ((DynLIS.lis_le_length _).trans (by rw [List.length_map]; exact List.length_filter_le _ _)).trans le
  have h3 := binNo_le hB hS h2
  unfold keyUp at h1
  omega

end RangeLIS.BelowHalf
