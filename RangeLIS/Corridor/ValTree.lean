module

public import RangeLIS.Corridor.ValTreeChg

/-!
# `EditedStmt`

`srtChgs`: the edits by leaf and key. They are `Placed` in the snapshot keys (`placed_srt`), so the keys that are present, leaf by leaf,
increase strictly; they are the keys of the present array (`nowK_eq`). With `put_is` this is the theorem.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

namespace V7

open Steps

/-! ### The present array -/

theorem get_ops_not {q : ℕ} : ∀ (ch : List (ℕ × Option ℤ)) (a : Arr), q ∉ ch.map Prod.fst → get (opsApply a ch) q = get a q
  | [], _, _ => rfl
  | c :: ch, a, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    refine (get_ops_not ch (a.set c.1 c.2) h.2).trans ?_
    rw [get, get, List.getElem?_set_ne fun e => h.1 e.symm]

theorem get_ops_mem {q : ℕ} {v : Option ℤ} : ∀ (ch : List (ℕ × Option ℤ)) (a : Arr), (ch.map Prod.fst).Nodup → (q, v) ∈ ch →
    q < a.length → get (opsApply a ch) q = v
  | c :: ch, a, hn, h, hq => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with rfl | h
    · refine (get_ops_not ch (a.set q v) hn.1).trans ?_
      rw [get, List.getElem?_set_self hq]; rfl
    · exact get_ops_mem ch (a.set c.1 c.2) hn.2 h (by simpa using hq)

/-! ### The sorted edits -/

/-- The edits of a query, by leaf and key. -/
def srtChgs (a : Arr) (ch : List (ℕ × Option ℤ)) : List Chg := (msort chgLe (ch.flatMap (chgOf a)).length (ch.flatMap (chgOf a))).1

theorem srt_perm (a : Arr) (ch : List (ℕ × Option ℤ)) : (srtChgs a ch).Perm (ch.flatMap (chgOf a)) := msort_perm _ _ _

theorem srt_sorted (a : Arr) (ch : List (ℕ × Option ℤ)) :
    (srtChgs a ch).Pairwise fun c c' => c.leaf < c'.leaf ∨ (c.leaf = c'.leaf ∧ c.key ≤ c'.key) := by
  have := KP.msort_pairwise chgLe
    (fun a b c h1 h2 => by
      simp only [chgLe, decide_eq_true_eq] at h1 h2 ⊢
      rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h1'.trans h2'⟩)
    (fun a b => by
      simp only [chgLe, Bool.or_eq_true, decide_eq_true_eq]
      rcases lt_trichotomy a.leaf b.leaf with h | h | h
      · exact Or.inl (Or.inl h)
      · exact (le_total a.key b.key).imp (fun h' => Or.inr ⟨h, h'⟩) fun h' => Or.inr ⟨h.symm, h'⟩
      · exact Or.inr (Or.inl h))
    _ (ch.flatMap (chgOf a)) le_rfl
  exact this.imp fun h => by simpa [chgLe] using h

theorem mem_srtChgs {a : Arr} {ch : List (ℕ × Option ℤ)} {e : Chg} : e ∈ srtChgs a ch ↔ ∃ c ∈ ch, e ∈ chgOf a c := by
  rw [(srt_perm a ch).mem_iff, List.mem_flatMap]

theorem good_srt (a : Arr) (ch : List (ℕ × Option ℤ)) : ∀ e ∈ srtChgs a ch, GoodChg e := fun e he => by
  obtain ⟨c, -, h⟩ := mem_srtChgs.1 he
  exact good_chgOf h

theorem mem_inK_srt {a : Arr} {ch : List (ℕ × Option ℤ)} {k : Key} : k ∈ inK (srtChgs a ch) ↔ ∃ p : Pt, (p.1, some p.2) ∈ ch ∧ key p = k := by
  rw [← mem_inK_chgs (a := a)]
  exact ((srt_perm a ch).filterMap _).mem_iff

/-- A key that comes is in the gap of its rank. -/
theorem mem_inK_at {a : Arr} {ch : List (ℕ × Option ℤ)} {k : Key} {i : ℕ} :
    k ∈ inK (atLeaf (srtChgs a ch) (2 * i)) ↔ k ∈ inK (srtChgs a ch) ∧ rk (ks a) k = i := by
  rw [mem_inK, mem_inK]
  constructor
  · rintro ⟨e, he, hk⟩
    obtain ⟨he, hl⟩ := mem_atLeaf.1 he
    refine ⟨⟨e, he, hk⟩, ?_⟩
    obtain ⟨c, -, h⟩ := mem_srtChgs.1 he
    rcases mem_chgOf.1 h with ⟨u, -, rfl⟩ | ⟨y, -, rfl⟩
    · exact absurd hk (by simp [inKey])
    · have : key (c.1, y) = k := by simpa [inKey] using hk
      subst this
      simp only at hl
      omega
  · rintro ⟨⟨e, he, hk⟩, rfl⟩
    refine ⟨e, mem_atLeaf.2 ⟨he, ?_⟩, hk⟩
    obtain ⟨c, -, h⟩ := mem_srtChgs.1 he
    rcases mem_chgOf.1 h with ⟨u, -, rfl⟩ | ⟨y, -, rfl⟩
    · exact absurd hk (by simp [inKey])
    · have : key (c.1, y) = k := by simpa [inKey] using hk
      subst this
      rfl

/-- An old point is gone if its cell has changed. -/
theorem gone_iff {a : Arr} {ch : List (ℕ × Option ℤ)} {i : ℕ} {p : Pt} (h : (ks a)[i]? = some (key p)) (hp : get a p.1 = some p.2) :
    atLeaf (srtChgs a ch) (2 * i + 1) = [] ↔ p.1 ∉ ch.map Prod.fst := by
  rw [List.eq_nil_iff_forall_not_mem, ← not_exists, not_iff_not, List.mem_map]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨he, hl⟩ := mem_atLeaf.1 he
    obtain ⟨c, hc, h'⟩ := mem_srtChgs.1 he
    refine ⟨c, hc, ?_⟩
    rcases mem_chgOf.1 h' with ⟨u, hu, rfl⟩ | ⟨y, -, rfl⟩
    · have h1 : rk (ks a) (key (c.1, u)) = i := by simp only at hl; omega
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (mem_ks.2 ⟨(c.1, u), hu, rfl⟩ : key (c.1, u) ∈ ks a)
      have h2 := rk_mem (ks_lt a) hj
      rw [← h2, h1, h] at hj
      exact by rw [key_inj (Option.some.inj hj)]
    · simp only at hl; omega
  · rintro ⟨c, hc, e⟩
    refine ⟨⟨2 * rk (ks a) (key (c.1, p.2)) + 1, key (c.1, p.2), none⟩, mem_atLeaf.2 ⟨mem_srtChgs.2 ⟨c, hc, mem_chgOf.2 (Or.inl
      ⟨p.2, by rw [e]; exact hp, rfl⟩)⟩, ?_⟩⟩
    have : key (c.1, p.2) = key p := by rw [e]
    simp only [this, rk_mem (ks_lt a) h]

theorem placed_srt (a : Arr) {ch : List (ℕ × Option ℤ)} (hn : (ch.map Prod.fst).Nodup) : Placed 0 (ks a) (srtChgs a ch) where
  sorted e := by
    have h1 : (inK (atLeaf (srtChgs a ch) e)).Nodup :=
      (((srt_perm a ch).filterMap _).nodup_iff.2 (nodup_inK a hn)).sublist (List.filter_sublist.filterMap _)
    have h2 : (atLeaf (srtChgs a ch) e).Pairwise fun c c' => c.key ≤ c'.key := by
      refine List.Pairwise.imp_of_mem (fun {c c'} hc hc' h => ?_) ((srt_sorted a ch).filter _)
      have h3 := (mem_atLeaf.1 hc).2
      have h4 := (mem_atLeaf.1 hc').2
      rcases h with h | h
      · omega
      · exact h.2
    have h3 : (inK (atLeaf (srtChgs a ch) e)).Pairwise (· ≤ ·) := by
      refine List.Pairwise.filterMap (R := fun c c' : Chg => c.key ≤ c'.key) _ (fun c c' h k hk k' hk' => ?_) h2
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hk
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hk'
      exact h
    exact (h3.and h1).imp fun h => lt_of_le_of_ne h.1 h.2
  above t y hy s k hk hs := by
    rw [Nat.zero_add, mem_inK_at] at hy
    exact ((rk_spec (ks_lt a) y).2 s k hk).1 (by omega)
  below t y hy s k hk hs := by
    rw [Nat.zero_add, mem_inK_at] at hy
    exact ((rk_spec (ks_lt a) y).2 s k hk).2 (by omega)
  gone t k hk hy := by
    rw [Nat.zero_add] at hy ⊢
    obtain ⟨p, hp, rfl⟩ := mem_ks.1 (List.mem_of_getElem? hk)
    rw [Ne, gone_iff hk hp, not_not]
    obtain ⟨q, hq, e⟩ := mem_inK_srt.1 (mem_inK_at.1 hy).1
    rw [← key_inj e]
    exact List.mem_map.2 ⟨_, hq, rfl⟩

/-- **The keys that are present, leaf by leaf, are those of the present array in order.** -/
theorem nowK_eq (a : Arr) {ch : List (ℕ × Option ℤ)} (hn : (ch.map Prod.fst).Nodup) (hl : ∀ c ∈ ch, c.1 < a.length) :
    nowK 0 (ks a) (srtChgs a ch) = ks (opsApply a ch) := by
  have : Std.Irrefl (fun x y : Key => x < y) := ⟨fun x => lt_irrefl x⟩
  have : Std.Antisymm (fun x y : Key => x < y) := ⟨fun _ _ h₁ h₂ => absurd h₁ (lt_asymm h₂)⟩
  refine List.Pairwise.eq_of_mem_iff (nowK_lt _ _ (ks_lt a) (placed_srt a hn)) (ks_lt _) fun x => ?_
  rw [mem_nowK, mem_ks]
  simp only [Nat.zero_add]
  constructor
  · rintro (⟨t, -, h⟩ | ⟨t, h1, h2⟩)
    · obtain ⟨p, hp, rfl⟩ := mem_inK_srt.1 (mem_inK_at.1 h).1
      exact ⟨p, get_ops_mem ch a hn hp (hl _ hp), rfl⟩
    · obtain ⟨p, hp, rfl⟩ := mem_ks.1 (List.mem_of_getElem? h1)
      exact ⟨p, (get_ops_not ch a ((gone_iff h1 hp).1 h2)).trans hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    by_cases h : p.1 ∈ ch.map Prod.fst
    · obtain ⟨⟨q, v⟩, hc, e⟩ := List.mem_map.1 h
      simp only at e
      subst e
      rw [get_ops_mem ch a hn hc (hl _ hc)] at hp
      subst hp
      exact Or.inl ⟨_, (rk_spec (ks_lt a) (key p)).1, mem_inK_at.2 ⟨mem_inK_srt.2 ⟨p, hc, rfl⟩, rfl⟩⟩
    · rw [get_ops_not ch a h] at hp
      obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 (mem_ks.2 ⟨p, hp, rfl⟩ : key p ∈ ks a)
      exact Or.inr ⟨t, ht, (gone_iff ht hp).2 h⟩

/-- The present word of the snapshot tree with the edits. -/
theorem newW_eq (a : Arr) {ch : List (ℕ × Option ℤ)} (hn : (ch.map Prod.fst).Nodup) (hl : ∀ c ∈ ch, c.1 < a.length) :
    newW 0 (gaps (srt a)) (srtChgs a ch) = wordOf (opsApply a ch) := by
  have h := newW_gaps (good_srt a ch) (srt a) 0
  have e : (ks (opsApply a ch)).map ht = wordOf (opsApply a ch) := by
    rw [ks, List.map_map, wordOf_srt]
    exact List.map_congr_left fun p _ => ht_key p
  exact h.trans ((congrArg (List.map ht) (nowK_eq a hn hl)).trans e)

/-- Every edit is at a leaf of the tree. -/
theorem leaf_lt (a : Arr) (ch : List (ℕ × Option ℤ)) : ∀ c ∈ srtChgs a ch, c.leaf < (gaps (srt a)).length := fun e he => by
  have hk : (ks a).length = (srt a).length := List.length_map _
  rw [length_gaps, ← hk]
  obtain ⟨c, -, h⟩ := mem_srtChgs.1 he
  rcases mem_chgOf.1 h with ⟨u, hu, rfl⟩ | ⟨y, -, rfl⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (mem_ks.2 ⟨(c.1, u), hu, rfl⟩ : key (c.1, u) ∈ ks a)
    obtain ⟨h1, -⟩ := List.getElem?_eq_some_iff.1 hj
    simp only [rk_mem (ks_lt a) hj]
    omega
  · have := (rk_spec (ks_lt a) (key (c.1, y))).1
    simp only
    omega

end V7

open V7 Steps

/-- **`EditedStmt`.** The snapshot tree with the edits of a query stands for the present array. -/
theorem editedStmt : EditedStmt := fun K a ch hK hn hl => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := buildK_spec (by omega : 1 ≤ K) a
  generalize (buildK K a).val = S at *
  have hlen : (opsApply a ch).length = a.length := length_opsApply a ch
  have e : (edited S ch).val = (put S.n (S.j + 1) S.root 0 (srtChgs a ch)).val := by
    simp only [edited, val_bind, val_lenL, val_ofPair, h2, h3, val_mkChgs]
    rfl
  obtain ⟨v, g1, ⟨g2, g3⟩, -, g5, g6⟩ := put_is h4 h5 (o := 0) (cs := srtChgs a ch)
    ((srt_sorted a ch).imp fun h => by simp only [LeafLe]; omega)
    (fun c hc => ⟨Nat.zero_le _, by rw [h4.cnt, h6, Nat.zero_add]; exact leaf_lt a ch c hc⟩)
    (by rw [h6]; exact fit_gaps (good_srt a ch) (srt a) 0)
    (by rw [h6, newW_eq a hn hl, ← hlen]; exact grid_wordOf _)
  refine ⟨v, by rw [e, h1]; exact g1, g2, g3, by rw [g5, h6, newW_eq a hn hl], ?_, h1⟩
  rw [g6, (srt_perm a ch).length_eq]
  exact length_chgs a ch

end RangeLIS.Corridor.Alg
