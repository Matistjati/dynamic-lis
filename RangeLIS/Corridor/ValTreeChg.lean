module

public import RangeLIS.Corridor.ValTreeKeys
public import RangeLIS.ProductIndex

/-!
# The edits of a query

`val_mkChgs`: every changed cell gives at most two edits (`chgOf`), its old point at the leaf of its key and its new one in the gap where its
key belongs (`rk`: the number of smaller snapshot keys).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V7

open Steps

/-! ### Ranks -/

/-- The number of keys below `k`. -/
def rk (K : List Key) (k : Key) : ℕ := (rankS K.toArray k).val

theorem rk_spec {K : List Key} (hK : K.Pairwise (· < ·)) (k : Key) :
    rk K k ≤ K.length ∧ ∀ i x, K[i]? = some x → (i < rk K k → x < k) ∧ (rk K k ≤ i → k ≤ x) := by
  have hg : ∀ i x, K[i]? = some x → K.toArray.getD i k = x := fun i x h => by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, h]; rfl
  have hm : ∀ i j x y, K[i]? = some x → K[j]? = some y → i ≤ j → x ≤ y := fun i j x y hx hy hij => by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    rcases hij.lt_or_eq with h | rfl
    · exact (List.pairwise_iff_getElem.1 hK i j hi hj h).le
    · exact le_rfl
  have hs := bsearch_spec (fun i => decide (k ≤ K.toArray.getD i k)) (Nat.zero_le K.length) fun i j _ hij hj h => by
    have hi : i < K.length := by omega
    simp only [decide_eq_true_eq, hg i _ (List.getElem?_eq_getElem hi), hg j _ (List.getElem?_eq_getElem hj)] at h ⊢
    exact h.trans (hm i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij)
  have e : rk K k = (bsearch (fun i => decide (k ≤ K.toArray.getD i k)) 0 K.length).1 := rfl
  rw [← e] at hs
  obtain ⟨-, h1, h2, h3⟩ := hs
  refine ⟨h1, fun i x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [hg i x hx] using h3 i (Nat.zero_le _) h
  · obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hx
    have hr : rk K k < K.length := by omega
    have h4 := h2 hr
    rw [decide_eq_true_eq, hg _ _ (List.getElem?_eq_getElem hr)] at h4
    exact h4.trans (hm _ _ _ _ (List.getElem?_eq_getElem hr) hx h)

/-- The rank of a snapshot key is its place. -/
theorem rk_mem {K : List Key} (hK : K.Pairwise (· < ·)) {i : ℕ} {k : Key} (h : K[i]? = some k) : rk K k = i := by
  obtain ⟨h1, h2⟩ := rk_spec hK k
  rcases lt_trichotomy (rk K k) i with h3 | h3 | h3
  · obtain ⟨hi, hik⟩ := List.getElem?_eq_some_iff.1 h
    have hr : rk K k < K.length := by omega
    have h4 := (h2 _ _ (List.getElem?_eq_getElem hr)).2 le_rfl
    have h5 := List.pairwise_iff_getElem.1 hK _ i hr hi h3
    rw [hik] at h5
    exact absurd h5 (not_lt.2 h4)
  · exact h3
  · exact absurd ((h2 i k h).1 h3) (lt_irrefl _)

/-! ### The list of edits -/

/-- The edits of one changed cell. -/
def chgOf (a : Arr) (c : ℕ × Option ℤ) : List Chg :=
  (match get a c.1 with
    | none => []
    | some u => [⟨2 * rk (ks a) (key (c.1, u)) + 1, key (c.1, u), none⟩]) ++
  match c.2 with
    | none => []
    | some y => [⟨2 * rk (ks a) (key (c.1, y)), key (c.1, y), some (c.1 + 1)⟩]

theorem val_mkChgs (a : Arr) : ∀ ch : List (ℕ × Option ℤ), (mkChgs a.toArray (ks a).toArray ch).val = ch.flatMap (chgOf a)
  | [] => rfl
  | (p, v) :: ch => by
    have hg : a.toArray.getD p none = get a p := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      unfold get
      cases a[p]? <;> rfl
    rw [List.flatMap_cons, ← val_mkChgs a ch]
    simp only [mkChgs, val_bind, hg, chgOf]
    cases get a p <;> cases v <;> rfl

theorem length_chgs (a : Arr) (ch : List (ℕ × Option ℤ)) : (ch.flatMap (chgOf a)).length ≤ 2 * ch.length := by
  induction ch with
  | nil => simp
  | cons c ch ih =>
    have : (chgOf a c).length ≤ 2 := by
      rw [chgOf]
      cases get a c.1 <;> cases c.2 <;> simp
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem mem_chgOf {a : Arr} {c : ℕ × Option ℤ} {e : Chg} : e ∈ chgOf a c ↔
    (∃ u, get a c.1 = some u ∧ e = ⟨2 * rk (ks a) (key (c.1, u)) + 1, key (c.1, u), none⟩) ∨
      ∃ y, c.2 = some y ∧ e = ⟨2 * rk (ks a) (key (c.1, y)), key (c.1, y), some (c.1 + 1)⟩ := by
  rw [chgOf, List.mem_append]
  refine or_congr ?_ ?_
  · cases get a c.1 <;> simp
  · cases c.2 <;> simp

theorem good_chgOf {a : Arr} {c : ℕ × Option ℤ} {e : Chg} (h : e ∈ chgOf a c) : GoodChg e := by
  rcases mem_chgOf.1 h with ⟨u, -, rfl⟩ | ⟨y, -, rfl⟩
  · exact Or.inr ⟨rfl, by simp only; omega⟩
  · exact Or.inl ⟨(c.1, y), rfl, rfl, by simp only; omega⟩

theorem inK_chgOf (a : Arr) (c : ℕ × Option ℤ) : inK (chgOf a c) = (c.2.map fun y => key (c.1, y)).toList := by
  rw [chgOf]
  cases get a c.1 <;> cases c.2 <;> rfl

theorem inK_chgs (a : Arr) (ch : List (ℕ × Option ℤ)) :
    inK (ch.flatMap (chgOf a)) = ch.filterMap fun c => c.2.map fun y => key (c.1, y) := by
  induction ch with
  | nil => rfl
  | cons c ch ih =>
    rw [List.flatMap_cons, inK, List.filterMap_append, ← inK, ← inK, ih, inK_chgOf]
    cases h : c.2 <;> simp [h]

theorem nodup_inK (a : Arr) {ch : List (ℕ × Option ℤ)} (h : (ch.map Prod.fst).Nodup) : (inK (ch.flatMap (chgOf a))).Nodup := by
  rw [inK_chgs, List.nodup_iff_pairwise_ne]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h
  refine List.Pairwise.filterMap (R := fun c c' : ℕ × Option ℤ => c.1 ≠ c'.1) (S := fun k k' : Key => k ≠ k') _
    (fun c c' hne k hk k' hk' e => hne ?_) h
  obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  obtain ⟨y', -, rfl⟩ := Option.map_eq_some_iff.1 hk'
  exact (Prod.mk.inj (key_inj e)).1

theorem mem_inK_chgs {a : Arr} {ch : List (ℕ × Option ℤ)} {k : Key} :
    k ∈ inK (ch.flatMap (chgOf a)) ↔ ∃ p : Pt, (p.1, some p.2) ∈ ch ∧ key p = k := by
  rw [inK_chgs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, v⟩, hc, h⟩
    obtain ⟨y, rfl, h⟩ := Option.map_eq_some_iff.1 h
    exact ⟨(q, y), hc, h⟩
  · rintro ⟨p, hc, rfl⟩
    exact ⟨_, hc, rfl⟩

end RangeLIS.Corridor.Alg.V7
