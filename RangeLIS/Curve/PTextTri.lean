import RangeLIS.Curve.PTextSmall

/-!
# The text in Lean, §8: lem:small, the whole triangle

**Paper:** `lem:small`.

The division is the program `partS` with the width `⌊S/M⌋`, so `V = M⌊S/M⌋`, and `m₀ = S` (lem:terms); the layers are those of `layersS`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.PaperText RangeLIS.PaperText.Below RangeLIS.PaperText.E
open DynLIS.CubeOuter (lg)
open RangeLIS.BelowHalf (Term Kind Entry layersS layer band strip partS perNode findS incidentS)

/-- The span of an entry: its points, its length. -/
theorem entry_span {P : Finset E.Pt} {Z : List E.Pt} {a b l w : ℤ} (one : E.OnePer P) (inside : ∀ c ∈ P, a < c.1 ∧ c.1 ≤ b) (hZ : WaveLIS.Sorted Z) (hm : ∀ c, c ∈ Z ↔ c ∈ P) :
    WaveLIS.Sorted (band Z l w) ∧ (∀ c, c ∈ band Z l w ↔ c ∈ spanOf P l w) ∧ (band Z l w).length = (spanOf P l w).card ∧ ((band Z l w).map Prod.snd).Nodup ∧
      strip Z a b l w = E.len (spanOf P l w) ∧ DynLIS.lis ((band Z l w).map Prod.snd) = E.len (spanOf P l w) := by
  have s : WaveLIS.Sorted (band Z l w) := List.Pairwise.filter _ hZ
  have m : ∀ c, c ∈ band Z l w ↔ c ∈ spanOf P l w := fun c => by simp [band, spanOf, hm]
  have o : E.OnePer (spanOf P l w) := one.sub (Finset.filter_subset _ _)
  have nd : (band Z l w).Nodup := E.sorted_nodup s
  have full : E.ch P (a, l) (b, w) = E.len (spanOf P l w) := by
    unfold E.ch spanOf
    congr 1
    refine Finset.filter_congr fun c hc => ?_
    have := inside c hc
    simp only [E.SLt, Prod.le_def]; omega
  have full' : E.ch (spanOf P l w) (a, l) (b, w) = E.len (spanOf P l w) := by
    unfold E.ch
    congr 1
    refine Finset.filter_true_of_mem fun c hc => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    have := inside c h1
    simp only [E.SLt, Prod.le_def]; omega
  refine ⟨s, m, ?_, ?_, ?_, ?_⟩
  · rw [← List.toFinset_card_of_nodup nd]
    exact congrArg _ (Finset.ext fun c => List.mem_toFinset.trans (m c))
  · refine (List.nodup_map_iff_inj_on nd).2 fun x hx y hy e => ?_
    exact o x ((m x).1 hx) y ((m y).1 hy) (.inr e)
  · rw [← full]; exact (E.ch_eq_score hZ hm one _ _).symm
  · have e : WaveLIS.score (band Z l w) (a, l) (b, w) = DynLIS.lis ((band Z l w).map Prod.snd) := by
      unfold WaveLIS.score
      rw [List.filter_eq_self.2 fun c hc => ?_]
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ((m c).1 hc)
      have := inside c h1
      exact decide_eq_true ⟨this.1, h2.1, this.2, h2.2⟩
    have g := E.ch_eq_score s m o (a, l) (b, w)
    rw [e, full'] at g
    exact_mod_cast g.symm

/-- The number of pivots of all layers of a high rectangle, with repetitions. -/
def pivots (M : ℕ) (ws : List ℕ) (G : Entry) : ℕ := if G.term.kind = .high then ((layersS M ws G.pts).val.2.map List.length).sum else 0

/-- What the lemma says of one term `G`, for the points `P t` of the slab after `t` events. `Q i` are the points of its span after `i` events that concern it. -/
def Kept (u₁ u₂ n M S : ℕ) (a b : ℤ) (T : ℕ) (P : ℕ → Finset E.Pt) (ws : List ℕ) (G : Entry) : Prop :=
  let t := G.term; let T' := clock P t.l t.w T
  ∃ Q : ℕ → Finset E.Pt, History a b t.l t.w S T' Q ∧ (∀ s ≤ T, Q (clock P t.l t.w s) = spanOf (P s) t.l t.w) ∧ (∀ c, c ∈ G.pts ↔ c ∈ Q 0) ∧ G.pts.length = (Q 0).card ∧
    (t.kind ≠ .high → ShortKept u₁ n S a b t.l t.w T' Q) ∧
    (t.kind = .high → M * T' ≤ E.len (Q 0) ∧ S ≤ 2 * E.len (Q 0) ∧ ∀ ps ∈ (layersS M ws G.pts).val.2,
      ps.length * E.len (Q 0) ≤ M * (Q 0).card ∧ (∀ p ∈ ps, p ∈ Q 0) ∧ (ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) ∧ LegsKept u₂ n S (17 * M * S) a b t.l t.w T' Q ps)

theorem sum_scale {α : Type} (L : List α) (S A : ℕ) (f g : α → ℕ) (h : ∀ x ∈ L, S * f x ≤ A * g x) : S * (L.map f).sum ≤ A * (L.map g).sum := by
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  exact List.sum_le_sum h

/-- **lem:small.** "Let `S ≥ M`, and let a slab and a range of heights be given with `m ≤ 2S²` points. Take the terms of lem:terms with `m₀ = S` and with `V = M⌊S/M⌋` in every crossing, and let at most `⌊S/M⌋` events follow. There is a structure with the following properties. It is built in `≲ 1+m` time and changed in `≲ S` time for an event.
The scores of every pair in a leaf or low rectangle, and both legs of every pivot, are read directly at every date. An event returns its patch on each leaf and low rectangle that it concerns, as a union of `O(S)` products, and for each pivot of a high rectangle that it concerns the intervals on which the two legs change.
All terms and all pivots of all layers together, with repetitions, are `≲ 1+m/S`. At most `δΛ` events concern a high rectangle."

`N` rectangles of one crossing and `k` levels are `≲ 1`; so are `M`, the number of the draws `ws`, and the units `C₁ (lg n)^e₁`, `C₂ (lg n)^e₂`. In this order: every pair is in exactly one term and it is found in `≲ 1`; the terms of an event, which are `≲ 1`, are found in `≲ 1`; the number of terms and of pivots, times `S`; the sum `Σ (1 + m_*)`,
which with the unit is the time for all terms, together with the division itself and the layers; and what each term keeps (`Kept`). -/
theorem lem_small : ∃ C₁ e₁ C₂ e₂ : ℕ, ∀ (n M S T : ℕ) (a b d f : ℤ) (P : ℕ → Finset E.Pt) (ws : List ℕ) (Z : List E.Pt), 2 ≤ M → M ≤ S → d ≤ f →
    History a b d f (S / M) T P → (P 0).card ≤ 2 * S ^ 2 → Fits n a b d f (P 0) → WaveLIS.Sorted Z → (∀ c, c ∈ Z ↔ c ∈ P 0) →
    let r := partS M (S / M) S ((f - d).toNat + 1) d f 0 Z
    let es := r.val.1.entries; let N := perNode M n; let k := lg n + 1; let m := (P 0).card
    (∀ x z, d ≤ x → x ≤ z → z ≤ f → ∃ G ∈ es, es.filter (fun G => decide (G.term.Has x z)) = [G] ∧ (findS x z r.val.1).val = some G ∧ (findS x z r.val.1).cost ≤ 2 * (N + 1) * k + 3) ∧
    (∀ y, (incidentS y r.val.1).val = es.filter (fun G => decide (G.term.Sees y)) ∧ (incidentS y r.val.1).val.length ≤ N * k + 1 ∧ (incidentS y r.val.1).cost ≤ 2 * (N + 1) * k + 3) ∧
    S * es.length ≤ (N + 1) * (k * m) + S ∧ S * (es.map (pivots M ws)).sum ≤ 2 * M * ws.length * (N * (k + 1) * m) ∧
    (es.map fun G => G.pts.length + 1).sum ≤ 4 * N * (k + 1) * (m + 1) ∧ r.cost ≤ RangeLIS.BelowHalf.nodeCost M n * (4 * (k + 1) * (m + 1)) ∧ (∀ G ∈ es, (layersS M ws G.pts).cost ≤ (40 * lg n + 5 * ws.length) * (G.pts.length + 1)) ∧
    ∀ G ∈ es, Kept (C₁ * lg n ^ e₁) (C₂ * lg n ^ e₂) n M S a b T P ws G := by
  obtain ⟨C₁, e₁, short⟩ := ord_kept
  obtain ⟨C₂, e₂, legs⟩ := high_kept
  refine ⟨C₁, e₁, C₂, e₂, ?_⟩
  intro n M S T a b d f P ws Z hM hMS hdf hP hm hn hZ hmem r es N k m
  have w0 : 0 < S / M := Nat.div_pos hMS (by omega)
  have S1 : 1 ≤ S := by omega
  have vS : M * (S / M) ≤ S := Nat.mul_div_le S M
  have Sv : S ≤ 2 * (M * (S / M)) := by
    have a1 := Nat.lt_div_mul_add (a := S) (b := M) (by omega)
    have a2 : M ≤ M * (S / M) := Nat.le_mul_of_pos_right _ w0
    rw [mul_comm (S / M) M] at a1; omega
  have qS : S / M ≤ S := Nat.div_le_self _ _
  have rect0 := hP.rect 0 (Nat.zero_le _)
  have one0 := hP.one 0 (Nat.zero_le _)
  have ins : ∀ c ∈ P 0, a < c.1 ∧ c.1 ≤ b := fun c hc => (rect0 c hc).1
  have insZ : ∀ z ∈ Z, a < z.1 ∧ z.1 ≤ b := fun z hz => ins z ((hmem z).1 hz)
  have eb : band Z d f = Z := List.filter_eq_self.2 fun c hc => decide_eq_true (rect0 c ((hmem c).1 hc)).2
  have lZ : Z.length = m := by
    have := (entry_span (l := d) (w := f) one0 ins hZ hmem).2.2.1
    rw [eb] at this
    rw [this]; exact congrArg _ (Finset.filter_true_of_mem fun c hc => (rect0 c hc).2)
  have lN : Z.length ≤ n := lZ.trans_le hn.points
  have hk : f - d < 2 ^ k := by
    have a1 : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) _
    have a2 : (2 : ℤ) ^ k = 2 * ((2 ^ lg n : ℕ) : ℤ) := by show (2 : ℤ) ^ (lg n + 1) = _; push_cast; ring
    have := hn.keys
    rw [a2]; omega
  have part := RangeLIS.BelowHalf.partS_spec (B := M) (S := S / M) (P := S) hM w0 hZ hn.slots.1 insZ lN ((f - d).toNat + 1) d f 0 hdf (Nat.lt_succ_self _)
  have cost := RangeLIS.BelowHalf.partS_cost (B := M) (S := S / M) (P := S) hM w0 hZ insZ lN ((f - d).toNat + 1) d f 0 k hdf (Nat.lt_succ_self _) hk
  rw [eb] at part cost
  have N1 : 1 ≤ N := Nat.succ_pos _
  have mass := part.mass_le N1 k hk
  have sp := part.splits_le k hk
  rw [eb, lZ] at mass sp
  rw [lZ] at cost
  have few := part.entries_le
  obtain ⟨g, hg⟩ : ∃ g, g = r.val.1.splits := ⟨_, rfl⟩
  rw [← hg] at sp few cost
  have gk : g ≤ k * m := (Nat.le_mul_of_pos_left _ S1).trans sp
  have span := fun l w => entry_span (l := l) (w := w) one0 ins hZ hmem
  -- a high rectangle has length `Λ ≥ S / 2`, and its layers have `≤ M m_* / Λ` pivots
  have long : ∀ G ∈ es, G.term.kind = .high → M * (S / M) ≤ E.len (spanOf (P 0) G.term.l G.term.w) := fun G hE hk => by
    have := ((part.entry G hE).high hk).1
    rw [(span _ _).2.2.2.2.1] at this
    exact_mod_cast this
  have lay : ∀ G ∈ es, ∀ ps ∈ (layersS M ws G.pts).val.2, ps.length * E.len (spanOf (P 0) G.term.l G.term.w) ≤ M * (spanOf (P 0) G.term.l G.term.w).card ∧
      (∀ p ∈ ps, p ∈ spanOf (P 0) G.term.l G.term.w) ∧ ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2 := fun G hE ps hps => by
    obtain ⟨s1, s2, s3, s4, -, s6⟩ := span G.term.l G.term.w
    rw [(part.entry G hE).pts, (RangeLIS.BelowHalf.layersS_spec s1 ws).2, s6] at hps
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hps
    refine ⟨?_, fun p hp => (s2 p).1 (RangeLIS.BelowHalf.mem_layer.1 hp).2.1, RangeLIS.BelowHalf.layer_rising s1 s4 _⟩
    rw [← s3]; exact RangeLIS.BelowHalf.layer_size M _ _ _
  refine ⟨fun x z h1 h2 h3 => ?_, fun y => RangeLIS.BelowHalf.incidentS_spec part y hk, ?_, ?_, ?_, cost.trans (Nat.mul_le_mul_left _ ?_), fun G hE => ?_, fun G hE => ?_⟩
  · obtain ⟨G, hE, e1⟩ := part.locate x z h1 h2 h3
    obtain ⟨G', hE', e2, e3, e4⟩ := RangeLIS.BelowHalf.findS_spec part h1 h2 h3 hk
    have : G' ∈ es.filter (fun G => decide (G.term.Has x z)) := List.mem_filter.2 ⟨hE', decide_eq_true e2⟩
    rw [e1, List.mem_singleton] at this
    exact ⟨G, hE, e1, this ▸ e3, e4⟩
  · calc S * es.length ≤ S * ((N + 1) * g + 1) := Nat.mul_le_mul_left _ few
      _ = (N + 1) * (S * g) + S := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ sp) _
  · refine (sum_scale es S (2 * M * ws.length) _ (fun G => G.pts.length) fun G hE => ?_).trans (Nat.mul_le_mul_left _ mass)
    unfold pivots
    split_ifs with hh
    · have L := long G hE hh
      have e3 : G.pts.length = (spanOf (P 0) G.term.l G.term.w).card := by rw [(part.entry G hE).pts]; exact (span _ _).2.2.1
      have cnt : (layersS M ws G.pts).val.2.length = ws.length := by
        rw [(part.entry G hE).pts, (RangeLIS.BelowHalf.layersS_spec (span _ _).1 ws).2, List.length_map]
      have all : ∀ ps ∈ (layersS M ws G.pts).val.2, ps.length * S ≤ 2 * M * G.pts.length := fun ps hps => by
        have := (lay G hE ps hps).1
        rw [← e3] at this
        calc ps.length * S ≤ ps.length * (2 * E.len (spanOf (P 0) G.term.l G.term.w)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (ps.length * E.len (spanOf (P 0) G.term.l G.term.w)) := by ring
          _ ≤ 2 * (M * G.pts.length) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      calc S * ((layersS M ws G.pts).val.2.map List.length).sum = ((layersS M ws G.pts).val.2.map fun ps => ps.length * S).sum := by rw [List.sum_map_mul_right, mul_comm]
        _ ≤ ((layersS M ws G.pts).val.2.map fun _ => 2 * M * G.pts.length).sum := List.sum_le_sum all
        _ = _ := by rw [List.map_const', List.sum_replicate, cnt, smul_eq_mul]; ring
    · rw [mul_zero]; exact Nat.zero_le _
  · have s1 : (es.map fun G => G.pts.length + 1).sum = (es.map fun G => G.pts.length).sum + es.length := by
      rw [List.sum_map_add]; simp
    rw [s1]
    have a1 : (N + 1) * g ≤ 2 * N * (k * m) := Nat.mul_le_mul (by omega) gk
    have a2 : 2 * N * (k * m) ≤ 2 * (N * (k + 1) * m) := by
      calc 2 * N * (k * m) = 2 * (N * k * m) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ k)))
    have a3 : 1 ≤ N * (k + 1) := Nat.mul_pos N1 (Nat.succ_pos k)
    have a4 : 4 * N * (k + 1) * (m + 1) = 4 * (N * (k + 1) * m) + 4 * (N * (k + 1)) := by ring
    have mass' : (es.map fun G => G.pts.length).sum ≤ N * (k + 1) * m := mass
    have few' : es.length ≤ (N + 1) * g + 1 := few
    omega
  · have a1 : k * m ≤ (k + 1) * m := Nat.mul_le_mul_right _ (Nat.le_succ k)
    have a4 : 4 * (k + 1) * (m + 1) = 4 * ((k + 1) * m) + 4 * (k + 1) := by ring
    omega
  · refine RangeLIS.BelowHalf.layersS_cost ?_ ws
    rw [(part.entry G hE).pts]; exact (List.length_filter_le _ _).trans lN
  · have ok := part.entry G hE
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ok.bounds
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := span G.term.l G.term.w
    obtain ⟨Q, q1, q2, q3⟩ := span_history (l := G.term.l) (w := G.term.w) hP b1 b4
    have hQ : History a b G.term.l G.term.w S (clock P G.term.l G.term.w T) Q := ⟨q1.few.trans qS, q1.rect, q1.one, q1.step⟩
    have sub : (Q 0).card ≤ m := by rw [q3]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have fits : Fits n a b G.term.l G.term.w (Q 0) := ⟨hn.slots, ⟨hn.keys.1.trans b1, b4.trans hn.keys.2⟩, sub.trans hn.points⟩
    refine ⟨Q, hQ, q2, fun c => by rw [ok.pts, q3]; exact s2 c, by rw [ok.pts, q3]; exact s3, fun nh => ?_, fun hh => ?_⟩
    · refine short n S _ a b _ _ Q S1 hQ ?_ fits
      have : E.len (Q 0) ≤ 2 * S := by
        cases kk : G.term.kind with
        | leaf =>
          have h1 := (ok.leaf kk).1
          rw [ok.pts, s3, ← q3] at h1
          have : E.len (Q 0) ≤ (Q 0).card := Finset.sup_le fun C hC => Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1)
          omega
        | low =>
          have h1 := ok.low kk
          rw [s5, ← q3] at h1
          have h2 : E.len (Q 0) < 2 * (M * (S / M)) := by exact_mod_cast h1
          omega
        | high => exact absurd kk nh
      omega
    · have L := long G hE hh
      rw [← q3] at L
      refine ⟨(Nat.mul_le_mul_left _ q1.few).trans L, by omega, fun ps hps => ?_⟩
      have l3 := lay G hE ps hps
      rw [← q3] at l3
      exact ⟨l3.1, l3.2.1, l3.2.2, legs n S _ M a b _ _ Q ps S1 (by omega) hQ fits (by omega) (sub.trans hm) l3.1 l3.2.2 l3.2.1⟩

end RangeLIS.Curve.Text
