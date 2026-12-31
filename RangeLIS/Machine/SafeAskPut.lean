import RangeLIS.Machine.SafeAskNode

/-!
# Word-size conditions of a query (11): the edits in the tree

A query turns its changed cells into edits of leaves (`mkChgs`), sorts them and puts them into the tree (`put`). `edited_safe`: **this is safe** for the snapshot of an array of `n` cells and
changes of different cells of it, if `6 n + 8` fits. The numbers: ranks of keys at most `n`, numbers of leaves at most `2 n + 1` (`Shell.cnt`: the stored number of leaves of a block is right, so
the first leaf of a block plus this number is at most the number of all leaves), at most `2 n` edits, the time of the sort at most `σ.lim` by its certificate.

The theorem does NOT say that the result is right (`editedStmt`) or small (`edited_build_small`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n : ℕ}

/-! ### The edits -/

theorem rankS_safe {keys : Array Key} (h : 2 * keys.size ≤ 2 ^ (σ.L - 1)) (k : Key) : rankS.Safe σ keys k :=
  bsearch_safe σ (D := fun _ => True) h (fun _ _ => trivial) le_rfl

theorem mkChgs_safe (hn : 6 * n + 8 ≤ 2 ^ (σ.L - 1)) (A : Array (Option ℤ)) {keys : Array Key} (hk : keys.size ≤ n) {ch : List (ℕ × Option ℤ)} (hc : ∀ c ∈ ch, c.1 < n) :
    mkChgs.Safe σ A keys ch := by
  refine ⟨fun _ k a => k = keys ∧ ∀ c ∈ a, c.1 < n, ⟨rfl, hc⟩, ?_⟩
  clear hc ch
  rintro A' k a ⟨rfl, h⟩
  have hr : ∀ q, rankS.Safe σ k q := rankS_safe (by omega)
  have hi : ∀ q, (rankS k q).val ≤ n := fun q => (rankS_le k q).trans hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro x xs rfl p y rfl
  · exact ⟨rfl, fun c hc => h c (List.mem_cons_of_mem _ hc)⟩
  · intros; exact hr _
  · rintro - u - _ rfl; exact Setting.nat (by have := hi (key (p, u)); omega)
  · rintro - u - _ rfl; exact Setting.nat (by have := hi (key (p, u)); omega)
  · intros; exact hr _
  · rintro u - _ rfl; exact Setting.nat (by have := hi (key (p, u)); omega)
  · intros; exact Setting.nat (by have : p < n := h (p, y) List.mem_cons_self; omega)
  · intros; exact hr _
  · rintro - - u - _ rfl; exact Setting.nat (by have := hi (key (p, u)); omega)
  · rintro - - u - _ rfl; exact Setting.nat (by have := hi (key (p, u)); omega)

/-! ### Into the tree -/

theorem comeS_length (cs : List Chg) : (comeS cs).val.length ≤ cs.length := by rw [V7.val_comeS]; exact V7.come_length_le cs

theorem putLeaf_safe (hn : 6 * n + 8 ≤ 2 ^ (σ.L - 1)) (b : Leaf) {cs : List Chg} (h : cs.length ≤ 2 * n) : putLeaf.Safe σ n b cs := by
  have h1 := comeS_length cs
  refine ⟨lenL_safe σ (by omega), ?_, ?_, ?_⟩
  · rintro _ rfl; exact kerBuild_safe (by omega)
  · rintro _ rfl; exact flipS_safe (by omega)
  · rintro _ rfl _ rfl; exact kerBuild_safe (by rw [W8.length_flipS]; omega)

/-- **`put` at every height**, for a block of the snapshot whose leaves are among the first `2 n + 1`. -/
theorem putDom_safe (hn : 6 * n + 8 ≤ 2 ^ (σ.L - 1)) : ∀ (j : ℕ) (b : Blk j) (pre post : Word) (o : ℕ) (cs : List Chg), V7.Shell n (V7.leafB j) b pre post →
    V7.BodyOK n j b.body → o + (V7.leafB j b.body).length ≤ 2 * n + 1 → cs.length ≤ 2 * n → putDom σ n j b o cs
  | 0, b, _, _, _, _, _, _, _, hc => putLeaf_safe hn b hc
  | j + 1, b, _, _, o, cs, _, hb, ho, hc => by
    refine ⟨lenL_safe σ (by omega), fun bs o cs => (∃ p, V7.Sib n (V7.leafB j) (V7.BodyOK n j) bs p) ∧ o + (bs.flatMap fun b => V7.leafB j b.body).length ≤ 2 * n + 1 ∧
      cs.length ≤ 2 * n, ⟨⟨_, hb.2⟩, ho, hc⟩, ?_⟩
    clear hb ho hc
    rintro bs o cs ⟨⟨p, hS⟩, ho, hc⟩
    rcases bs with _ | ⟨b, bs⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ _ h <;> exact absurd h.symm (List.cons_ne_nil _ _)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hS
    have hcnt := h1.cnt
    rw [List.flatMap_cons, List.length_append] at ho
    obtain ⟨s1, s2⟩ := cutChgs_sub (o + b.cnt) cs
    have fit : σ.fits ((o + b.cnt : ℕ) : ℤ) := Setting.nat (by omega)
    have next : (∃ p, V7.Sib n (V7.leafB j) (V7.BodyOK n j) bs p) ∧ o + b.cnt + (bs.flatMap fun b => V7.leafB j b.body).length ≤ 2 * n + 1 ∧
      (cutChgs (o + b.cnt) cs).val.2.length ≤ 2 * n := ⟨⟨_, h3⟩, by omega, s2.length_le.trans hc⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro b' bs' e <;> obtain ⟨rfl, rfl⟩ := List.cons.inj e
    · exact fit
    · rintro _ rfl -; exact next
    · intros; exact fit
    · rintro _ rfl -; exact putDom_safe hn j b _ _ o _ h1 h2 (by omega) (s1.length_le.trans hc)
    · rintro _ rfl -; exact next
    · intros; exact fit

/-! ### The snapshot of an array -/

theorem keys_le (a : _root_.RangeLIS.Arr) : (V7.ks a).length ≤ a.length := by
  rw [V7.ks, List.length_map]
  have h : (wordOf a).length ≤ a.length := by
    have := Finset.card_le_card (s := (wordOf a).toFinset) (t := Finset.Icc 1 a.length) fun x hx => Finset.mem_Icc.2 ((V7.grid_wordOf a).2 x (List.mem_toFinset.1 hx))
    rwa [List.toFinset_card_of_nodup (V7.grid_wordOf a).1, Nat.card_Icc, Nat.add_sub_cancel] at this
  rwa [V7.wordOf_srt, List.length_map] at h

/-- **The tree with the edits of a query is made safely.** -/
theorem edited_safe (a : _root_.RangeLIS.Arr) (hn : 6 * a.length + 8 ≤ 2 ^ (σ.L - 1)) {ch : List (ℕ × Option ℤ)} (hd : (ch.map Prod.fst).Nodup) (hc : ∀ c ∈ ch, c.1 < a.length) :
    edited.Safe σ (build a).val ch := by
  have hK : 1 ≤ (fanout a.length).val := by have := V7.two_le_fanout a.length; omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := V7.buildK_spec hK a
  have hs : Words.snap (2 * a.length + 2) (build a).val := build_small a le_rfl
  have e : (build a).val = (buildK (fanout a.length).val a).val := rfl
  rw [e] at hs ⊢
  generalize (buildK (fanout a.length).val a).val = S at *
  have hk : S.keys.size ≤ a.length := by rw [h3, List.size_toArray]; exact keys_le a
  have hl := length_le_of_cells hd hc
  have hm : (mkChgs S.arr S.keys ch).val.length ≤ 2 * ch.length := (mkChgs_small (B := 2 * a.length + 1) S.arr S.keys (by omega) ch fun c h => by have := hc c h; omega).2
  refine ⟨mkChgs_safe hn _ hk hc, ?_, Setting.nat (by have : S.j ≤ 2 * a.length + 2 := hs.2.2.1; omega), ?_⟩
  · rintro _ rfl; exact lenL_safe σ (by omega)
  · rintro _ rfl _ rfl _ rfl
    rw [h1, val_ofPair]
    refine putDom_safe hn _ _ _ _ _ _ h4 h5 ?_ ?_
    · rw [h6, V7.length_gaps, Nat.zero_add]
      have := keys_le a
      rw [V7.ks, List.length_map] at this
      omega
    · rw [(msort_perm chgLe _ _).length_eq]; omega

end RangeLIS.Machine
