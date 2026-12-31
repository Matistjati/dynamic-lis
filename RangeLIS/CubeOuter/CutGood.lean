module

public import RangeLIS.CubeOuter.CutRoom

/-!
# The contract of the cutter

**Proved here, with no hypotheses:** `cutterGood : ∃ P, CutterGood cutter P`, for all numbers of cells `M` and repetitions `R` with one price.

`scale_val`: the windows of one scale are those of the reference program, each as the contract wants it. `loop_val`, `loop_cost`: all scales;
there are at most `lg M`, and one costs `O(lg M)` steps for each cell and repetition, since its windows together hold each key at most twice.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps RangeLIS.SqrtAlg
open CubeBlock.K3 (two_le_lg)

namespace O2

variable {M R T c : ℕ} {S K : List Point} {l r : ℤ} {ω : Tape (Shared.Scale M) R}

theorem row_val (ω : Tape (Shared.Scale M) R) (k : Shared.Scale M) : ∀ (j : ℕ) (h : j ≤ R), (row ω k j h).val.length = j ∧
    ∀ (i : ℕ) (hi : i < j), (row ω k j h).val[i]? = some (ω k ⟨R - j + i, by omega⟩) := by
  intro j
  induction j with
  | zero => intro h; exact ⟨rfl, fun i hi => by omega⟩
  | succ j ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le h)
    simp only [row, val_bind, val_pure]
    refine ⟨by rw [List.length_cons, h1], fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getElem?_cons_succ, h2 i (by omega)]
      congr 3
      omega

theorem row_cost (ω : Tape (Shared.Scale M) R) (k : Shared.Scale M) : ∀ (j : ℕ) (h : j ≤ R), (row ω k j h).cost = j + 1 := by
  intro j
  induction j with
  | zero => intro h; rfl
  | succ j ih => intro h; simp only [row, cost_bind, cost_tick, cost_pure, ih]; omega

/-- What the contract says about each entry of the output. -/
def DataOk (S : List Point) (l r : ℤ) (T c : ℕ) (ω : Tape (Shared.Scale M) R) (d : WinData) : Prop :=
  d.pts = d.win.pts S l r ∧ d.vals.Pairwise (· < ·) ∧ (∀ v, v ∈ d.vals ↔ v ∈ d.pts.map Prod.snd) ∧ d.layers.length = R ∧
    ∀ (q : Fin R) (ps : List Point), d.layers[q.val]? = some ps → ps.Nodup ∧ (∀ p, p ∈ ps ↔ p ∈ d.win.pivots S l r T c ω q) ∧
      ps.Pairwise fun p p' => p.2 < p'.2 ∨ (p.2 = p'.2 ∧ p'.1 < p.1)

theorem dataOk_of {k : ℕ} (hk : k < Nat.log 2 M + 1) {u : Option ℤ × Option ℤ} {d : WinData}
    (h : RoomOk S l r T c k u (row ω ⟨k, hk⟩ R le_rfl).val d) : DataOk S l r T c ω d := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨r1, r2⟩ := row_val ω ⟨k, hk⟩ R le_rfl
  refine ⟨by rw [e, h1], h2, h3, by rw [h4, r1], fun q ps hq => ?_⟩
  obtain ⟨x, hx, kp, mem⟩ := h5 q ps hq
  rw [r2 q q.isLt] at hx
  have hx := Option.some.inj hx
  refine ⟨keyed_nodup kp, fun p => ?_, kp⟩
  rw [mem p, e, Win.pivots, ← hx]
  have t : Shared.tag M (mkWin k u).k = ⟨k, hk⟩ := by simp [Shared.tag, mkWin, hk]
  rw [t]
  simp

/-- The points of the strip, and their keys. -/
structure Input (S K : List Point) (l r : ℤ) : Prop where
  sorted : Sorted S
  inside : ∀ z ∈ S, l < z.1 ∧ z.1 ≤ r
  keyed : Keyed K
  mem : ∀ z, z ∈ K ↔ z ∈ S

/-- **One scale.** -/
theorem scale_val (I : Input S K l r) (hT : 0 < T) (c k : ℕ) (xs : List ℕ) :
    let es := (cuts (400 * (T * 2 ^ k)) .nil none (suf K)).val
    let us := (parts none es K).val
    let ds := us.map fun u => (room (T * 2 ^ k) c k xs u).val
    es.Pairwise (· < ·) ∧ (ds.map WinData.win).Nodup ∧ (ds.map WinData.win).toFinset = (Fixed.pairs S l r (400 * (T * 2 ^ k))).image (Win.of S k) ∧
      ∀ d ∈ ds, ∃ u, RoomOk S l r T c k u xs d := by
  intro es us ds
  have hc : 0 < 400 * (T * 2 ^ k) := by positivity
  have span (z) (m : z ∈ S) := Fixed.label_span m
  have ch : Cuts (slice S l r) (400 * (T * 2 ^ k)) (Fixed.top S) (Fixed.bottom S) es :=
    cuts_val I.sorted I.inside I.mem I.keyed hc (fun z m => (span z m).2.le) K [] [] .nil none _ rfl (by simp) (by simp) tails_nil
      (by simpa [lis_nil] using hc) (by simp) fun z m => by have := (span z ((I.mem z).mp m)).1; simp [isCut]; omega
  have se : es.Pairwise (· < ·) := (List.pairwise_cons.mp ch.sorted).2
  have eu : us = (wpairs none es).map fun u => (u, keysOf K u) := parts_val es none K (rising_of_keyed I.keyed) (by simp) se
  have ok (u) := room_val I.sorted I.mem I.keyed I.inside T c k u xs
  have ew : ds.map WinData.win = (wpairs none es).map (mkWin k) := by
    simp only [ds, eu, List.map_map]
    exact List.map_congr_left fun u _ => (ok u).1
  refine ⟨se, ?_, ?_, fun d m => ?_⟩
  · rw [ew]
    refine (wpairs_nodup es none (by simp) se).map fun u v h => ?_
    simp only [mkWin, Win.mk.injEq, and_true] at h
    exact Prod.ext h.1 h.2
  · rw [ew, image_wins I.sorted hc k ch]
  · simp only [ds, eu, List.map_map, List.mem_map] at m
    obtain ⟨u, _, rfl⟩ := m
    exact ⟨u, ok u⟩

theorem loop_val (I : Input S K l r) (c : ℕ) (ω : Tape (Shared.Scale M) R) (hT : 0 < T) : ∀ (n k p : ℕ) (e : IsPow k p), M < k + n →
    let out := (loop 400 T c ω K (suf K) n k p e).val
    (out.map WinData.win).Nodup ∧ (∀ w, w ∈ out.map WinData.win ↔ w ∈ winsOf T M S l r ∧ k ≤ w.k) ∧ ∀ d ∈ out, DataOk S l r T c ω d := by
  have none_left (k : ℕ) (h : ¬ T * 2 ^ k ≤ M) (w : Win) : ¬ (w ∈ winsOf T M S l r ∧ k ≤ w.k) := by
    rintro ⟨m, le⟩
    obtain ⟨k', hk, u, _, rfl⟩ := mem_wins.mp m
    have := (mem_scales hT).mp hk
    exact h ((Nat.mul_le_mul_left T (Nat.pow_le_pow_right (by norm_num) le)).trans this)
  intro n
  induction n with
  | zero =>
    intro k p e lt out
    have : ¬ T * 2 ^ k ≤ M := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ T * 2 ^ k := Nat.le_mul_of_pos_left _ hT
      omega
    exact ⟨by simp [out, loop], fun w => by simpa [out, loop] using none_left k this w, by simp [out, loop]⟩
  | succ n ih =>
    intro k p e lt out
    have ep : p = 2 ^ k := e
    by_cases h : 0 < T ∧ T * p ≤ M
    · have e' := isPow_succ e
      obtain ⟨n1, m1, d1⟩ := ih (k + 1) (2 * p) e' (by omega)
      have hk := scale_lt e h
      obtain ⟨_, n2, m2, d2⟩ := scale_val I hT c k (row ω (scaleOf e h) R le_rfl).val
      rw [← ep] at n2 m2 d2
      set B := (parts none (cuts (400 * (T * p)) .nil none (suf K)).val K).val.map fun u =>
        (room (T * p) c k (row ω (scaleOf e h) R le_rfl).val u).val with hB
      have eo : out = B ++ (loop 400 T c ω K (suf K) n (k + 1) (2 * p) e').val := by
        simp only [out, loop, val_bind, h, and_self, ↓reduceDIte, val_appendL, val_traverseL]
        rfl
      have mw (w : Win) : w ∈ B.map WinData.win ↔ w ∈ (Fixed.pairs S l r (400 * (T * p))).image (Win.of S k) := by rw [← List.mem_toFinset, m2]
      have scale : k ∈ scales T M := (mem_scales hT).mpr (by rw [← ep]; exact h.2)
      rw [eo, List.map_append]
      refine ⟨List.nodup_append.mpr ⟨n2, n1, fun a ha b hb eq => ?_⟩, fun w => ?_, fun d m => ?_⟩
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ((mw a).mp ha)
        have := ((m1 b).mp hb).2
        rw [← eq] at this
        have : k + 1 ≤ k := this
        omega
      · rw [List.mem_append, mw w, m1 w]
        constructor
        · rintro (h | h)
          · obtain ⟨u, mu, rfl⟩ := Finset.mem_image.mp h
            rw [ep] at mu
            exact ⟨mem_wins.mpr ⟨k, scale, u, mu, rfl⟩, le_rfl⟩
          · exact ⟨h.1, by omega⟩
        · rintro ⟨m, le⟩
          rcases le.lt_or_eq with lt | eq
          · exact Or.inr ⟨m, lt⟩
          · obtain ⟨k', _, u, mu, rfl⟩ := mem_wins.mp m
            obtain rfl : k = k' := eq
            rw [← ep] at mu
            exact Or.inl (Finset.mem_image_of_mem _ mu)
      · rcases List.mem_append.mp m with m | m
        · obtain ⟨u, ok⟩ := d2 d m
          exact dataOk_of hk ok
        · exact d1 d m
    · have : ¬ T * 2 ^ k ≤ M := fun h' => h ⟨hT, by rw [ep]; exact h'⟩
      have eo : out = [] := by simp [out, loop, h]
      rw [eo]
      exact ⟨by simp, fun w => by simpa using none_left k this w, by simp⟩

/-- The steps of one scale. -/
theorem scale_cost (I : Input S K l r) (hT : 0 < T) (c k : ℕ) (xs : List ℕ) (hM : K.length ≤ M) (hx : xs.length = R) :
    let q := cuts (400 * (T * 2 ^ k)) .nil none (suf K)
    let us := parts none q.val K
    let ws := traverseL (room (T * 2 ^ k) c k xs) us.val
    q.cost + us.cost + ws.cost + 2 * ws.val.length ≤ 170 * (lg M * (R + 1) * (M + 1)) := by
  intro q us ws
  have s := (scale_val I hT c k xs).1
  have hr := rising_of_keyed I.keyed
  have h1 : q.cost ≤ 21 * lg M * K.length + 1 := cuts_cost K [] .nil none tails_nil (by simpa using hM)
  have h2 : q.val.length ≤ K.length := (cuts_length _ _ _).trans (suf_length K).le
  have h3 : us.cost ≤ 2 * mass us.val + 3 * q.val.length + 1 := parts_cost _ none K hr s
  have h4 : mass us.val ≤ 2 * K.length := parts_mass hr s none
  have eu : us.val = (wpairs none q.val).map fun u => (u, keysOf K u) := parts_val _ none K hr (by simp) s
  have h5 : us.val.length ≤ K.length + 1 := by rw [eu, List.length_map]; have := wpairs_length q.val none; omega
  have h6 : ws.cost ≤ 41 * lg M * (R + 1) * (mass us.val + us.val.length) + us.val.length + 1 := by
    simp only [ws]
    rw [cost_traverseL]
    have each : ∀ u ∈ us.val, (room (T * 2 ^ k) c k xs u).cost ≤ 41 * lg M * (R + 1) * (u.2.length + 1) := by
      intro u m
      rw [eu] at m
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp m
      have := room_cost (E := keysOf K u) (N := M) (T * 2 ^ k) c k xs u ((List.length_filter_le _ _).trans hM)
      rwa [hx] at this
    have total : ∀ vs : List ((Option ℤ × Option ℤ) × List Point), (∀ u ∈ vs,
          (room (T * 2 ^ k) c k xs u).cost ≤ 41 * lg M * (R + 1) * (u.2.length + 1)) →
        (vs.map fun u => (room (T * 2 ^ k) c k xs u).cost).sum ≤ 41 * lg M * (R + 1) * (mass vs + vs.length) := by
      intro vs
      induction vs with
      | nil => intro _; simp
      | cons v vs ih =>
        intro h
        have a := h v (by simp)
        have b := ih fun u m => h u (List.mem_cons_of_mem _ m)
        simp only [List.map_cons, List.sum_cons, mass, List.length_cons] at b ⊢
        calc _ ≤ _ := Nat.add_le_add a b
          _ = _ := by ring
    have := total us.val each
    omega
  have h7 : ws.val.length = us.val.length := by simp [ws]
  have h0 := two_le_lg M
  have b1 : M + 1 ≤ lg M * (R + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have b2 : lg M * K.length ≤ lg M * (R + 1) * (M + 1) := by
    calc _ ≤ lg M * (M + 1) := by gcongr; omega
      _ ≤ _ := by gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
  have b3 : 41 * lg M * (R + 1) * (mass us.val + us.val.length) ≤ 123 * (lg M * (R + 1) * (M + 1)) := by
    calc _ ≤ 41 * lg M * (R + 1) * (3 * (M + 1)) := by gcongr; omega
      _ = _ := by ring
  have b4 : 21 * lg M * K.length = 21 * (lg M * K.length) := by ring
  rw [b4] at h1
  omega

theorem loop_cost (I : Input S K l r) (c : ℕ) (ω : Tape (Shared.Scale M) R) (hT : 0 < T) (hM : K.length ≤ M) : ∀ (n k p : ℕ) (e : IsPow k p),
    (loop 400 T c ω K (suf K) n k p e).cost ≤ (Nat.log 2 M + 1 - k) * (173 * (lg M * (R + 1) * (M + 1))) + 1 := by
  intro n
  induction n with
  | zero => intro k p e; simp [loop]
  | succ n ih =>
    intro k p e
    by_cases h : 0 < T ∧ T * p ≤ M
    · have ep : p = 2 ^ k := e
      have hk := scale_lt e h
      have h1 := ih (k + 1) (2 * p) (isPow_succ e)
      have h2 := scale_cost I hT c k (row ω (scaleOf e h) R le_rfl).val hM (row_val ω _ R le_rfl).1
      have h3 := row_cost ω (scaleOf e h) R le_rfl
      have h0 := two_le_lg M
      have b1 : R + 1 ≤ lg M * (R + 1) * (M + 1) := by
        calc R + 1 = 1 * (R + 1) * 1 := by ring
          _ ≤ _ := by gcongr <;> omega
      have b2 : Nat.log 2 M + 1 - k = (Nat.log 2 M + 1 - (k + 1)) + 1 := by omega
      rw [b2, add_one_mul]
      rw [← ep] at h2
      simp only [loop, cost_bind, cost_tick, h, and_self, ↓reduceDIte, cost_appendL, h3] at h2 ⊢
      generalize (Nat.log 2 M + 1 - (k + 1)) * (173 * (lg M * (R + 1) * (M + 1))) = A at *
      generalize lg M * (R + 1) * (M + 1) = B at *
      omega
    · simp [loop, h]

end O2

open O2

/-- **The cutter keeps its contract**, in `O(lg² M)` steps for each cell and repetition. -/
theorem cutterGood_price (M R : ℕ) : CutterGood (cutter (M := M) (R := R)) ⟨200, 2⟩ := by
  intro T c ω S l r hT _ hS inside le
  have perm := msort_perm byKey S.length S
  have I : Input S (msort byKey S.length S).1 l r := ⟨hS, inside, sort_keyed (nodup_of hS) le_rfl, fun z => perm.mem_iff⟩
  have lenK : (msort byKey S.length S).1.length = S.length := msort_length _ _ _
  obtain ⟨n1, m1, d1⟩ := loop_val I c ω hT (M + 1) 0 1 isPow_zero (by omega)
  have cl := loop_cost I c ω hT (by rw [lenK]; exact le) (M + 1) 0 1 isPow_zero
  have c1 := msort_steps byKey S.length S le
  have c2 := tops_cost (N := M) (msort byKey S.length S).1 (by rw [lenK]; exact le)
  have e := (tops_val (msort byKey S.length S).1).2
  intro out
  have ev : out.val = (loop 400 T c ω (msort byKey S.length S).1 (suf (msort byKey S.length S).1) (M + 1) 0 1 isPow_zero).val := by
    simp only [out, cutter, cutterWith, val_bind, val_lenL, val_ofPair, e]
  refine ⟨by rw [ev]; exact n1, ?_, fun d m => d1 d (by rw [← ev]; exact m), ?_⟩
  · ext w
    rw [List.mem_toFinset, ev, m1 w]
    exact and_iff_left (Nat.zero_le _)
  · simp only [out, cutter, cutterWith, cost_bind, cost_lenL, val_lenL, val_ofPair, cost_ofPair, e]
    rw [lenK] at c2
    have h0 := two_le_lg M
    have lgM : Nat.log 2 M + 1 ≤ lg M := by unfold lg; have := Nat.log_mono_right (b := 2) (show M ≤ M + 2 by omega); omega
    have a1 : lg M * (M + 1) ≤ lg M * (lg M * (R + 1) * (M + 1)) := by
      gcongr; exact Nat.le_mul_of_pos_left _ (by positivity)
    have a2 : (Nat.log 2 M + 1 - 0) * (173 * (lg M * (R + 1) * (M + 1))) ≤ 173 * (lg M * (lg M * (R + 1) * (M + 1))) := by
      calc _ ≤ lg M * (173 * (lg M * (R + 1) * (M + 1))) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have a3 : lg M * S.length ≤ lg M * M := Nat.mul_le_mul_left _ le
    have a4 : lg M * (M + 1) = lg M * M + lg M := by ring
    have a5 : 2 * M ≤ lg M * M := Nat.mul_le_mul_right _ h0
    have a6 : 4 * lg M * S.length = 4 * (lg M * S.length) := by ring
    have a7 : 21 * lg M * S.length = 21 * (lg M * S.length) := by ring
    have goal : Price.unit ⟨200, 2⟩ M 0 * (R + 1) * (M + 1) = 200 * (lg M * (lg M * (R + 1) * (M + 1))) := by unfold Price.unit; ring
    rw [goal]
    rw [a6] at c1
    rw [a7] at c2
    omega

def cutterGood : {P : Price // ∀ M R : ℕ, CutterGood (cutter (M := M) (R := R)) P} := ⟨_, cutterGood_price⟩

end DynLIS.CubeOuter
