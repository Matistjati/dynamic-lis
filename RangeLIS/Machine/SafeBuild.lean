import RangeLIS.Machine.SafeKerSnap
import RangeLIS.Machine.SafeBuildNum

/-!
# Word-size conditions (6): a snapshot is made

`build_safe`: the program that makes the snapshot of `n` cells never makes a number above `(n + 1) (Φ + 2)`, `Φ = Phi 149 n`. `buildK_safe` is the same for a given
fan-out `K ≥ 1`: `4 n + 4` and `2 n + 1 + K`. The lemmas before it follow the procedures of `AlgDefsBuild.lean`: `leafPre_safe`, `leaves_safe`, `sealKids_safe`,
`nodePre_safe`, `levels_safe` (`levelDom`: all heights, by induction on the height), `mkRoot_safe`, `heightS_safe`. In each `m` bounds the number of letters of the words
together. About the values of the array nothing is asked.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg RangeLIS.Corridor.Alg.W8 C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n m c : ℕ} {C : Type}

theorem leafPre_safe (hn : n + 1 ≤ 2 ^ (σ.L - 1)) {w : Word} (h : w.length + 2 ≤ 2 ^ (σ.L - 1)) : leafPre.Safe σ n w := by
  refine ⟨kerBuild_safe h, flipS_safe hn, ?_⟩
  rintro _ rfl; exact kerBuild_safe (by rw [flipS_length]; exact h)

theorem leaves_safe (hn : n + 1 ≤ 2 ^ (σ.L - 1)) {ps : List Pt} (h : ∀ p ∈ ps, p.1 + 1 ≤ 2 ^ (σ.L - 1)) : leaves.Safe σ n ps := by
  have b := σ.big
  have h0 : leafPre.Safe σ n [] := leafPre_safe hn (by rw [List.length_nil]; omega)
  have h1 (x : ℕ) : leafPre.Safe σ n [x] := leafPre_safe hn (by rw [List.length_singleton]; omega)
  refine ⟨fun n' ps => n' = n ∧ ∀ p ∈ ps, p.1 + 1 ≤ 2 ^ (σ.L - 1), ⟨rfl, h⟩, ?_⟩
  rintro _ ps ⟨rfl, h⟩
  refine ⟨fun _ => h0, fun _ _ _ => h0, ?_, fun _ _ _ => h1 _, ?_⟩
  · rintro p ps rfl; exact Setting.nat (h p List.mem_cons_self)
  · rintro p ps rfl; exact ⟨rfl, fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- `c`: a bound for the number of leaves. -/
theorem sealKids_safe (hn : n + 1 ≤ 2 ^ (σ.L - 1)) (hm : 2 * m + 4 ≤ 2 ^ (σ.L - 1)) (hc : c ≤ 2 ^ (σ.L - 1)) {bs : List (Alg.Pre C)} {p : Word}
    (h : p.length + keysOf bs ≤ m) (h' : leavesOf bs ≤ c) : sealKids.Safe σ C n bs p := by
  refine ⟨fun n' bs p => n' = n ∧ p.length + keysOf bs ≤ m ∧ leavesOf bs ≤ c, ⟨rfl, h, h'⟩, ?_⟩
  rintro _ bs p ⟨rfl, h, h'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro b bs rfl _ rfl
    rw [keysOf_cons] at h
    simp only [leavesOf, List.map_cons, List.sum_cons] at h'
    exact ⟨rfl, by rw [val_appendL, List.length_append]; omega, by unfold leavesOf; omega⟩
  · rintro b bs rfl _ _ _ rfl
    rw [keysOf_cons] at h
    exact splitBuild_safe (by rw [sealKids_length]; omega)
  · intros; exact flipS_safe hn
  · intros; exact flipS_safe hn
  · rintro b bs rfl _ rfl _ rfl
    rw [keysOf_cons] at h
    exact splitBuild_safe (by rw [flipS_length, flipS_length]; omega)
  · rintro b bs rfl _ _ _ rfl
    simp only [leavesOf, List.map_cons, List.sum_cons] at h'
    rw [cnt_sealKids, leavesOf]
    exact Setting.nat (by omega)

theorem nodePre_safe (hn : n + 1 ≤ 2 ^ (σ.L - 1)) (hm : 2 * m + 4 ≤ 2 ^ (σ.L - 1)) (hc : c ≤ 2 ^ (σ.L - 1)) {bs : List (Alg.Pre C)}
    (h : keysOf bs ≤ m) (h' : leavesOf bs ≤ c) : nodePre.Safe σ C n bs := by
  refine ⟨sealKids_safe hn hm hc (by simpa using h) h', ?_, ?_, ?_⟩
  · rintro _ rfl; exact kerBuild_safe (by rw [sealKids_length]; omega)
  · rintro _ rfl; exact flipS_safe hn
  · rintro _ rfl _ rfl; exact kerBuild_safe (by rw [flipS_length, sealKids_length]; omega)

/-- **All heights.** `l`: the leaves. -/
theorem levels_safe {K : ℕ} (hK : 1 ≤ K) (hn : n + 1 ≤ 2 ^ (σ.L - 1)) (hm : 2 * m + 4 ≤ 2 ^ (σ.L - 1)) (hc : c ≤ 2 ^ (σ.L - 1))
    {l : List (Alg.Pre LeafBody)} (h : keysOf l ≤ m) (h' : leavesOf l ≤ c) (hl : l.length ≤ 2 ^ (σ.L - 1)) : ∀ j, levelDom σ n K j l
  | 0 => trivial
  | j + 1 => by
    refine ⟨levels_safe hK hn hm hc h h' hl j, lenL_safe σ ((length_level_le hK n l j).trans hl), traverseL_safe σ fun bs hbs => ?_⟩
    obtain ⟨p1, p2⟩ := piece_le (show bs ∈ cutL n K j l from hbs)
    rw [flatten_cutL hK] at p1 p2
    rw [show keysOf (level n K j l).val = keysOf l from congrArg List.length (words_level hK n l j)] at p1
    rw [leavesOf_level hK] at p2
    exact nodePre_safe hn hm hc (p1.trans h) (p2.trans h')

theorem mkRoot_safe (hn : n + 1 ≤ 2 ^ (σ.L - 1)) {b : Alg.Pre C} (h : 2 * b.word.length + 4 ≤ 2 ^ (σ.L - 1)) : mkRoot.Safe σ C n b := by
  refine ⟨splitBuild_safe (by simpa using h), flipS_safe hn, ?_⟩
  rintro _ rfl; exact splitBuild_safe (by rw [flipS_length]; simpa using h)

theorem heightS_safe {K fuel k : ℕ} (hK : 1 ≤ K) (h : k + K ≤ 2 ^ (σ.L - 1)) (hf : fuel ≤ 2 ^ (σ.L - 1)) : heightS.Safe σ K fuel k := by
  refine ⟨fun K' fuel k => K' = K ∧ k + K ≤ 2 ^ (σ.L - 1) ∧ fuel ≤ 2 ^ (σ.L - 1), ⟨rfl, h, hf⟩, ?_⟩
  rintro K' fuel k ⟨e, h, hf⟩
  subst e
  refine ⟨?_, ?_, ?_⟩
  · rintro f rfl hk
    have : (k + K' - 1) / K' ≤ k := Nat.div_le_of_le_mul (by
      obtain ⟨q, rfl⟩ : ∃ q, K' = q + 1 := ⟨K' - 1, by omega⟩
      have := Nat.mul_le_mul_left q (show 1 ≤ k by omega)
      rw [Nat.add_mul]; omega)
    exact ⟨rfl, by omega, by omega⟩
  · rintro f rfl hk; exact Setting.nat h
  · rintro f rfl hk _ rfl
    have := heightS_le K' f ((k + K' - 1) / K')
    exact Setting.nat (by omega)

/-- **The snapshot with the fan-out `K`.** -/
theorem buildK_safe {K : ℕ} (hK : 1 ≤ K) {a : _root_.RangeLIS.Arr} (h : 2 * a.length + 4 ≤ 2 ^ (σ.L - 1)) (h' : 2 * a.length + 1 + K ≤ 2 ^ (σ.L - 1)) :
    buildK.Safe σ K a := by
  have hz := size_toArrayL a
  have hs := points_length a
  have hp := msort_perm keyLe (cellPts (toArrayL a).val 0 (toArrayL a).val.size).val.length (cellPts (toArrayL a).val 0 (toArrayL a).val.size).val
  have hl := hp.length_eq.trans_le hs
  have hx : ∀ p ∈ (msort keyLe (cellPts (toArrayL a).val 0 (toArrayL a).val.size).val.length (cellPts (toArrayL a).val 0 (toArrayL a).val.size).val).1,
      p.1 + 1 ≤ 2 ^ (σ.L - 1) := fun p h => by
    have := hp.mem_iff.1 h
    rw [val_toArrayL, cellPts_val, List.size_toArray] at this
    have := (mem_cellList.1 this).1
    omega
  generalize hS : (msort keyLe (cellPts (toArrayL a).val 0 (toArrayL a).val.size).val.length (cellPts (toArrayL a).val 0 (toArrayL a).val.size).val).1 = S at hl hx
  have hm : 2 * a.length + 4 ≤ 2 ^ (σ.L - 1) := h
  have hk (n : ℕ) : keysOf (leaves n S).val ≤ a.length := (keysOf_leaves _ _).trans_le hl
  have hv (n : ℕ) : leavesOf (leaves n S).val ≤ 2 * a.length + 1 := (leavesOf_leaves _ _).trans_le (by omega)
  have hw (n j : ℕ) : keysOf (level n K j (leaves n S).val).val ≤ a.length := (congrArg List.length (words_level hK n _ j)).trans_le (hk n)
  have hc (n j : ℕ) : leavesOf (level n K j (leaves n S).val).val ≤ 2 * a.length + 1 := (leavesOf_level hK _ j).trans_le (hv n)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact cellPts_safe (by omega)
  · rintro _ rfl _ rfl; exact lenL_safe σ (by omega)
  · rintro _ rfl _ rfl _ rfl _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl _ rfl S' e; obtain rfl : S' = S := e.trans hS; exact leaves_safe (by omega) hx
  · rintro _ rfl _ rfl _ rfl; exact Setting.nat (by rw [val_lenL]; omega)
  · rintro _ rfl _ rfl _ rfl; exact Setting.nat (by rw [val_lenL]; omega)
  · rintro _ rfl _ rfl _ rfl; exact Setting.nat (by rw [val_lenL]; omega)
  · rintro _ rfl _ rfl _ rfl; exact Setting.nat (by rw [val_lenL]; omega)
  · rintro _ rfl _ rfl _ rfl; exact heightS_safe hK (by rw [val_lenL]; omega) (by rw [val_lenL]; omega)
  · rintro _ rfl _ rfl _ rfl S' e _ rfl j _; obtain rfl : S' = S := e.trans hS
    exact levels_safe hK (by omega) hm (c := 2 * a.length + 1) (by omega) (hk _) (hv _) (by rw [length_leaves]; omega) j
  · rintro _ rfl _ rfl _ rfl S' e _ rfl j _ _ rfl; obtain rfl : S' = S := e.trans hS
    exact nodePre_safe (by omega) hm (c := 2 * a.length + 1) (by omega) (hw _ j) (hc _ j)
  · rintro _ rfl _ rfl _ rfl S' e _ rfl j _ _ rfl _ rfl; obtain rfl : S' = S := e.trans hS
    refine mkRoot_safe (by omega) ?_
    have := hw (toArrayL a).val.size j
    rw [word_nodePre]
    rw [keysOf] at this
    omega

/-- **A snapshot.** -/
theorem build_safe {a : _root_.RangeLIS.Arr} (h : (a.length + 1) * (Phi 149 a.length + 2) ≤ 2 ^ (σ.L - 1)) : build.Safe σ a := by
  have h1 : 4 ≤ Phi 149 a.length := (Nat.add_le_add_right (two_le_lg a.length) 2).trans (lg_room a.length).1
  have h2 := fanout_le a.length
  have h3 : 2 ≤ (Alg.fanout a.length).val := V7.two_le_fanout a.length
  have h4 : 2 * a.length + 1 + Phi 149 a.length ≤ (a.length + 1) * (Phi 149 a.length + 2) := by nlinarith
  have h5 : 2 * a.length + 4 ≤ (a.length + 1) * (Phi 149 a.length + 2) := by nlinarith
  refine ⟨lenL_safe σ (by omega), ?_, ?_⟩
  · rintro _ rfl; exact fanout_safe (by rw [val_lenL]; omega) (by rw [val_lenL]; omega)
  · rintro _ rfl _ rfl
    exact buildK_safe (by rw [val_lenL]; omega) (by omega) (by rw [val_lenL]; omega)

end RangeLIS.Machine
