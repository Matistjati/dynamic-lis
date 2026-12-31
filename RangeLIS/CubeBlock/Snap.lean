module

public import RangeLIS.CubeBlock.SnapNet
public import RangeLIS.CubeBlock.SnapCost

/-!
# Static scores from an antichain of sources: the contract

`snapGood : ∃ P, SnapGood snapOps P`, with no hypotheses: after a build in `Õ(m + k)` steps, the score from any of the `k` sources to any
corner is read in `Õ(1)` steps. `snapGood_unit` says the same with explicit bounds. The program and the idea: `SnapDefs.lean`.

A reading is right (`read_val`): the end `t` of a best chain to `v` has a vertex at a common ancestor of both positions between them. The vertex
that is read on this line is not below that one, and it is below `v`, so its score is the score of `v`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open DynLIS WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps

namespace K4

/-- What `build` returns. -/
structure Built (n : ℕ) (src : List Point) (Z : Grid) (S : Snap) (L : List Spot) : Prop where
  top : S.top = 2 * n + 1
  source : ∀ i, S.src.getD i (0, 0) = dbl (srcAt src i)
  spots : S.spots = L.toArray
  net : Net src Z L
  row : ∀ t, (t ∈ src ∨ t ∈ Z) → ∀ d ∈ (climb (-1) (2 * n + 1) (2 * t.1)).val, ∃ s ∈ L, s.at = (d, 2 * t.2)
  ask : ∀ i t s, i < src.length → L[t]? = some s → dbl (srcAt src i) ≤ s.at → (ask S.tree i t).val = sc Z (srcAt src i) s.at

variable {n : ℕ} {src : List Point} {Z : Grid} {S : Snap} {L : List Spot} {i : ℕ} {v : Point} {d : ℤ}

theorem getD_dbl (src : List Point) (i : ℕ) :
    (src.map fun p : Point => ((2 * p.1, 2 * p.2) : Point)).toArray.getD i (0, 0) = dbl (srcAt src i) := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, srcAt, List.getD_eq_getElem?_getD]
  cases src[i]? <;> simp [dbl]

theorem build_spec (H : Plane src Z) (hb : ∀ z ∈ Z ++ src, 0 ≤ z.1 ∧ z.1 ≤ n ∧ 0 ≤ z.2 ∧ z.2 ≤ n) :
    ∃ L, Built n src Z (build n src Z).val L := by
  have T := terms_of H hb
  obtain ⟨o1, o2⟩ := sorted_spots (gather_nodup T)
  set sp := (gather (2 * n + 1) (terminals src Z).val).val with hsp
  set L := (msort spotLe sp.length sp).1 with hL
  have N : Net src Z L := net_of H hb o1 o2
  refine ⟨L, rfl, getD_dbl src, rfl, N, fun t ht d hd => ?_, fun i t s hi hs ho => ?_⟩
  · obtain ⟨k, u1⟩ : ∃ k : ℕ, (dbl t, k) ∈ (terminals src Z).val := by
      rcases ht with ht | ht
      · exact ⟨2, mem_terminals.2 (.inl ⟨t, ht, rfl⟩)⟩
      · exact ⟨1, mem_terminals.2 (.inr (.inl ⟨t, ht, rfl⟩))⟩
    obtain ⟨s, s1, s2⟩ := gather_at u1 T hd
    exact ⟨s, (o2 s).2 s1, s2⟩
  · obtain ⟨q, hq⟩ := get_of_snd (dn := trail (-2, -2) L) (by rw [trail_snd]; exact hs)
    have inv := links_inv H N L [] [] (-2, -2) rfl rfl (.inl ⟨rfl, rfl⟩)
    have e : (src.map fun p : Point => ((2 * p.1, 2 * p.2) : Point)).toArray.size = src.length := by simp
    have := halve_spec (W := worldOf H) (src.map fun p : Point => ((2 * p.1, 2 * p.2) : Point)).toArray src.length 0 src.length _ _ (by omega)
      le_rfl (fun i _ => getD_dbl src i) inv i t (q, s) (Nat.zero_le _) hi hq ho
    simp only [build, val_bind, val_pure, val_lenL, val_ofPair, val_toArrayL, val_mapL, ← hsp, ← hL, e]
    exact this

/-- What is read on one line. -/
theorem probe_cases (B : Built n src Z S L) (hi : i < src.length) (x y d : ℤ) :
    (probe S i (dbl (srcAt src i)) x y d).val = 0 ∨ ∃ s ∈ L, d ≤ x ∧ s.pos = d ∧ s.key ≤ y ∧ dbl (srcAt src i) ≤ s.at ∧
      (probe S i (dbl (srcAt src i)) x y d).val = sc Z (srcAt src i) s.at := by
  unfold probe
  split_ifs with h1
  · simp only [val_bind, val_ite, val_pure]
    split_ifs with h2
    · right
      obtain ⟨h2, h3, h4, h5⟩ := h2
      rw [B.spots] at h2 h3 h4 h5 ⊢
      obtain ⟨s, s1, s2, -⟩ := find_last B.net.order h2
      rw [getD_arr s1] at h3 h4 h5
      refine ⟨s, List.mem_of_getElem? s1, h1, h3, ?_, ⟨h4, h5⟩, B.ask i _ s hi s1 ⟨h4, h5⟩⟩
      simp only [Lt2, Spot.at] at s2; omega
    · exact .inl rfl
  · exact .inl rfl

theorem probe_ge (H : Plane src Z) (B : Built n src Z S L) (hi : i < src.length) {x y : ℤ} (h : d ≤ x) {s : Spot} (hs : s ∈ L) (h1 : s.pos = d)
    (h2 : s.key ≤ y) (h3 : dbl (srcAt src i) ≤ s.at) : sc Z (srcAt src i) s.at ≤ (probe S i (dbl (srcAt src i)) x y d).val := by
  have p0 : ¬ Lt2 (d, y) s.at := by simp only [Lt2, Spot.at]; omega
  have p1 := find_pos B.net.order hs p0
  obtain ⟨u, u1, u2, u3⟩ := find_last B.net.order p1
  have u4 := u3 s hs p0
  have a1 : (dbl (srcAt src i)).1 ≤ s.pos := h3.1
  have a2 : (dbl (srcAt src i)).2 ≤ s.key := h3.2
  have hu : u.pos = d ∧ s.key ≤ u.key := by simp only [Lt2, Spot.at] at u2 u4; omega
  have ho : dbl (srcAt src i) ≤ u.at := ⟨show _ ≤ u.pos by omega, show _ ≤ u.key by omega⟩
  unfold probe
  rw [ite_eq_left h, B.spots]
  simp only [val_bind, val_ite, val_pure, getD_arr u1]
  rw [ite_eq_left ⟨p1, hu.1, ho.1, ho.2⟩, B.ask i _ u hi u1 ho]
  exact sc_mono H.sorted h3 ⟨show s.pos ≤ u.pos by omega, hu.2⟩

theorem best_le {p : Point} {x y M : ℤ} (h0 : 0 ≤ M) : ∀ ds : List ℤ, (∀ d ∈ ds, (probe S i p x y d).val ≤ M) → (best S i p x y ds).val ≤ M
  | [], _ => h0
  | d :: ds, h => by
    simp only [best, val_bind, val_pure]
    exact max_le (h d (by simp)) (best_le h0 ds fun e he => h e (by simp [he]))

theorem le_best {p : Point} {x y : ℤ} : ∀ ds : List ℤ, d ∈ ds → (probe S i p x y d).val ≤ (best S i p x y ds).val
  | e :: ds, h => by
    simp only [best, val_bind, val_pure]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_best ds h).trans (le_max_right _ _)

/-- **A reading is right.** -/
theorem read_val (H : Plane src Z) (B : Built n src Z S L) (hi : i < src.length) (hv : srcAt src i ≤ v) (hn : v.1 ≤ n) :
    (read S i v).val = score Z (srcAt src i) v := by
  have low := H.low _ (srcAt_mem hi)
  have v1 : (srcAt src i).1 ≤ v.1 := hv.1
  simp only [read, val_bind, B.source, B.top]
  refine le_antisymm (best_le (score_nonneg _ _ _) _ fun d _ => ?_) ?_
  · rcases probe_cases B hi (2 * v.1) (2 * v.2) d with h | ⟨s, -, h1, h2, h3, h4, h5⟩
    · rw [h]; exact score_nonneg _ _ _
    · rw [h5]
      have := sc_mono H.sorted h4 (v := dbl v) ⟨show s.pos ≤ 2 * v.1 by omega, h3⟩
      rwa [show sc Z (srcAt src i) (dbl v) = score Z (srcAt src i) v by rw [sc, half_dbl]] at this
  · obtain ⟨t, t1, t2, t3, t4⟩ := score_last H.sorted hv
    have a1 : t.1 ≤ v.1 := t3.1
    have a2 : t.2 ≤ v.2 := t3.2
    have a3 : (srcAt src i).1 ≤ t.1 := t2.1
    have a4 : (srcAt src i).2 ≤ t.2 := t2.2
    obtain ⟨d, d1, d2, d3, d4⟩ := climb_meet (lo := -1) (hi := 2 * n + 1) (x := 2 * t.1) (y := 2 * v.1) (by omega) (by omega) (by omega)
    obtain ⟨s, s1, s2⟩ := B.row t (t1.imp (fun h => by rw [h]; exact srcAt_mem hi) id) d d1
    have e1 : s.pos = d := congrArg Prod.fst s2
    have e2 : s.key = 2 * t.2 := congrArg Prod.snd s2
    have ts : dbl t ≤ s.at := ⟨show 2 * t.1 ≤ s.pos by omega, e2.ge⟩
    have ps : dbl (srcAt src i) ≤ dbl t := ⟨show 2 * _ ≤ 2 * _ by omega, show 2 * _ ≤ 2 * _ by omega⟩
    calc score Z (srcAt src i) v = sc Z (srcAt src i) (dbl t) := by rw [← t4, sc, half_dbl]
      _ ≤ sc Z (srcAt src i) s.at := sc_mono H.sorted ps ts
      _ ≤ _ := probe_ge H B hi d4 s1 e1 (by omega) (ps.trans ts)
      _ ≤ _ := le_best _ d2

/-! ### Sizes -/

theorem length_le_of_box {l : List ℤ} (h : l.Nodup) (hb : ∀ x ∈ l, 0 ≤ x ∧ x ≤ n) : l.length ≤ n + 1 := by
  rw [← List.toFinset_card_of_nodup h]
  refine (Finset.card_le_card (t := Finset.Icc (0 : ℤ) n) fun x hx => Finset.mem_Icc.2 (hb x (List.mem_toFinset.1 hx))).trans ?_
  simp

/-- The bounds, with `L = lg n`. -/
theorem snapGood_unit (n : ℕ) (src : List Point) (Z : Grid) (H : Plane src Z) (hb : ∀ z ∈ Z ++ src, 0 ≤ z.1 ∧ z.1 ≤ n ∧ 0 ≤ z.2 ∧ z.2 ≤ n) :
    let l := lg n + 1
    let l' := (lg 24 + 3) * lg n
    (build n src Z).cost ≤ (2 * (l + 2) ^ 2 + 2 * l * (5 * l' + 5 * l + 4) + 40) * (Z.length + src.length + 1) ∧
    ∀ (i : ℕ) (p v : Point), src[i]? = some p → p ≤ v → v.1 ≤ n →
      (read (build n src Z).val i v).val = score Z p v ∧ (read (build n src Z).val i v).cost ≤ l * (l + 2) + 2 + l * (l + l' + 3) := by
  intro l l'
  have g := K3.lt_two_pow_lg n
  have hl : 2 * n + 4 < 2 ^ l := by rw [pow_succ]; omega
  have k1 : Z.length ≤ n + 1 := by
    simpa using length_le_of_box H.keys fun x hx => by
      obtain ⟨z, z1, rfl⟩ := List.mem_map.1 hx; have := hb z (by simp [z1]); omega
  have k2 : src.length ≤ n + 1 := by
    simpa using length_le_of_box (l := src.map Prod.snd) (List.pairwise_map.2 (H.anti.imp fun h => h.2.ne)) fun x hx => by
      obtain ⟨z, z1, rfl⟩ := List.mem_map.1 hx; have := hb z (by simp [z1]); omega
  have hln : l ≤ n + 3 := by
    have : lg n ≤ n + 2 := by
      have := Nat.log_lt_self 2 (x := n + 2) (by omega)
      unfold lg; omega
    omega
  have h3 : lg ((src.length + 2 * Z.length) * l) ≤ l' := by
    refine K3.lg_poly_le (a := 15) (b := 2) (c := 9) ?_
    calc (src.length + 2 * Z.length) * l ≤ (3 * (n + 1)) * (n + 3) := Nat.mul_le_mul (by omega) hln
      _ ≤ 15 * n ^ 2 + 9 := by nlinarith [Nat.zero_le n, Nat.le_self_pow (n := 2) (by norm_num) n]
  refine ⟨build_cost_le (by omega) (by omega) h3, fun i p v hp hv hn => ?_⟩
  obtain ⟨L, B⟩ := build_spec H hb
  have hi := (List.getElem?_eq_some_iff.1 hp).1
  have e := srcAt_eq hp
  refine ⟨e ▸ read_val H B hi (e ▸ hv) hn, read_cost_le (by rw [B.top]; omega) ?_ (fun i t => ?_) i v⟩
  · refine (K3.lg_mono ?_).trans h3
    obtain ⟨-, c2⟩ := gather_cost (k := l) (top := 2 * n + 1) (by omega) (terminals src Z).val
    rw [(terminals_cost src Z).2] at c2
    simpa [build, msort_length] using c2
  · have := ask_cost (src.map fun p : Point => ((2 * p.1, 2 * p.2) : Point)).toArray l 0 src.length
      (links (msort spotLe (gather (2 * n + 1) (terminals src Z).val).val.length (gather (2 * n + 1) (terminals src Z).val).val).1.toArray 0 (-2, -2)
        (msort spotLe (gather (2 * n + 1) (terminals src Z).val).val.length (gather (2 * n + 1) (terminals src Z).val).val).1).val i t (by omega)
    simpa [build] using this

end K4

def snapGood : {P // SnapGood snapOps P} := by
  obtain ⟨P, hP⟩ : {P : Price // ∀ n κ,
      2 * (lg n + 1 + 2) ^ 2 + 2 * (lg n + 1) * (5 * ((lg 24 + 3) * lg n) + 5 * (lg n + 1) + 4) + 40 ≤ P.unit n κ ∧
      (lg n + 1) * (lg n + 1 + 2) + 2 + (lg n + 1) * (lg n + 1 + (lg 24 + 3) * lg n + 3) ≤ P.unit n κ} :=
    K3.Cheap.both (by cheap) (by cheap)
  refine ⟨P, fun n src Z h1 h2 h3 h4 h5 => ?_⟩
  have H : K4.Plane src Z := ⟨h1, h2, h3, fun p hp => by have := h4 p (by simp [hp]); omega, h5⟩
  obtain ⟨a, b⟩ := K4.snapGood_unit n src Z H h4
  refine ⟨a.trans (Nat.mul_le_mul_right _ (hP n 0).1), fun i p v e1 e2 e3 _ => ?_⟩
  obtain ⟨c, d⟩ := b i p v e1 e2 e3
  exact ⟨c, d.trans (hP n 0).2⟩

end DynLIS.CubeBlock
