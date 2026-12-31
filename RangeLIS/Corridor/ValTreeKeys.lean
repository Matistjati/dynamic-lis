module

public import RangeLIS.Corridor.ValTreeRoot

/-!
# The keys that are present, leaf by leaf

`nowK i K cs`: the snapshot keys `K` belong to the points `i, i + 1, …`; the keys that come stand in their gaps, a point with an edit is gone.
`newW_gaps`: its heights are the present word. `mem_nowK`: what it contains. `nowK_lt`: it increases strictly, if every key that comes is in
the gap where it belongs and a key that comes again has left its old place.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V7

open Steps

/-- The key of a point that comes. -/
def inKey (c : Chg) : Option Key := c.ins.map fun _ => c.key

/-- The keys that come. -/
def inK (cs : List Chg) : List Key := cs.filterMap inKey

theorem mem_inK {cs : List Chg} {k : Key} : k ∈ inK cs ↔ ∃ c ∈ cs, inKey c = some k := List.mem_filterMap

/-- The height of a key. -/
def ht (k : Key) : ℕ := (-(ofLex k).2).toNat + 1

theorem ht_key (p : Pt) : ht (key p) = p.1 + 1 := by simp [ht, key]

/-- An edit is a point that comes into a gap, or an old point that leaves. -/
def GoodChg (c : Chg) : Prop :=
  (∃ p : Pt, c.ins = some (p.1 + 1) ∧ c.key = key p ∧ c.leaf % 2 = 0) ∨ (c.ins = none ∧ c.leaf % 2 = 1)

def nowK : ℕ → List Key → List Chg → List Key
  | i, [], cs => inK (atLeaf cs (2 * i))
  | i, k :: K, cs => inK (atLeaf cs (2 * i)) ++ ((if (atLeaf cs (2 * i + 1)).isEmpty then [k] else []) ++ nowK (i + 1) K cs)

theorem come_inK {cs : List Chg} (h : ∀ c ∈ cs, GoodChg c) : come cs = (inK cs).map ht := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h1 := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [come, inK] at h1 ⊢
    rcases h c List.mem_cons_self with ⟨p, e1, e2, -⟩ | ⟨e1, -⟩
    · have e3 : inKey c = some (key p) := by rw [inKey, e1, e2]; rfl
      rw [List.filterMap_cons_some e1, List.filterMap_cons_some e3, List.map_cons, h1, ht_key]
    · have e3 : inKey c = none := by rw [inKey, e1]; rfl
      rw [List.filterMap_cons_none e1, List.filterMap_cons_none e3, h1]

theorem leafNow_nil (cs : List Chg) : leafNow [] cs = come cs := by
  rcases cs with _ | ⟨c, cs⟩ <;> rfl

theorem good_at {cs : List Chg} (h : ∀ c ∈ cs, GoodChg c) (e : ℕ) : ∀ c ∈ atLeaf cs e, GoodChg c :=
  fun c hc => h c (mem_atLeaf.1 hc).1

theorem good_point {cs : List Chg} (h : ∀ c ∈ cs, GoodChg c) (i : ℕ) : ∀ c ∈ atLeaf cs (2 * i + 1), c.ins = none := fun c hc => by
  obtain ⟨h1, h2⟩ := mem_atLeaf.1 hc
  rcases h c h1 with ⟨_, _, _, h3⟩ | ⟨h3, _⟩
  · omega
  · exact h3

theorem newW_gaps {cs : List Chg} (h : ∀ c ∈ cs, GoodChg c) : ∀ (ps : List Pt) (i : ℕ),
    newW (2 * i) (gaps ps) cs = (nowK i (ps.map key) cs).map ht
  | [], i => by
    rw [gaps, newW, newW, leafNow_nil, List.append_nil, come_inK (good_at h _)]
    rfl
  | p :: ps, i => by
    rw [gaps, newW, newW, leafNow_nil, come_inK (good_at h _), show 2 * i + 1 + 1 = 2 * (i + 1) by omega, newW_gaps h ps (i + 1)]
    rw [List.map_cons, nowK, List.map_append, List.map_append]
    congr 2
    rw [leafNow]
    split_ifs with h1
    · simp [ht_key]
    · rw [come_eq_nil (good_point h i)]; rfl

theorem fit_gaps {cs : List Chg} (h : ∀ c ∈ cs, GoodChg c) : ∀ (ps : List Pt) (i : ℕ), Fit (2 * i) (gaps ps) cs
  | [], _ => ⟨Or.inl rfl, trivial⟩
  | _ :: ps, i => ⟨Or.inl rfl, Or.inr fun c hc hl => good_point h i c (mem_atLeaf.2 ⟨hc, hl⟩), fit_gaps h ps (i + 1)⟩

theorem mem_nowK {cs : List Chg} {x : Key} : ∀ (K : List Key) (i : ℕ), x ∈ nowK i K cs ↔
    (∃ t ≤ K.length, x ∈ inK (atLeaf cs (2 * (i + t)))) ∨ ∃ t, K[t]? = some x ∧ atLeaf cs (2 * (i + t) + 1) = []
  | [], i => by simp [nowK]
  | k :: K, i => by
    rw [nowK, List.mem_append, List.mem_append, mem_nowK K (i + 1)]
    have e : ∀ t, i + 1 + t = i + (t + 1) := fun t => by omega
    simp only [e]
    constructor
    · rintro (h | h | ⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact Or.inl ⟨0, Nat.zero_le _, h⟩
      · split_ifs at h with h1
        · refine Or.inr ⟨0, ?_, by simpa using h1⟩
          rw [List.mem_singleton.1 h]; rfl
        · exact absurd h List.not_mem_nil
      · exact Or.inl ⟨t + 1, by simpa using ht, h⟩
      · exact Or.inr ⟨t + 1, by simpa using ht, h⟩
    · rintro (⟨_ | t, ht, h⟩ | ⟨_ | t, ht, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨t, by simpa using ht, h⟩))
      · refine Or.inr (Or.inl ?_)
        have h' : atLeaf cs (2 * i + 1) = [] := h
        have hx : k = x := by simpa using ht
        simp [h', hx]
      · exact Or.inr (Or.inr (Or.inr ⟨t, by simpa using ht, h⟩))

/-- The keys that come are in their gaps, and a point whose key comes again is gone. -/
structure Placed (i : ℕ) (K : List Key) (cs : List Chg) : Prop where
  sorted : ∀ e, (inK (atLeaf cs e)).Pairwise (· < ·)
  above : ∀ t y, y ∈ inK (atLeaf cs (2 * (i + t))) → ∀ s k, K[s]? = some k → s < t → k < y
  below : ∀ t y, y ∈ inK (atLeaf cs (2 * (i + t))) → ∀ s k, K[s]? = some k → t ≤ s → y ≤ k
  gone : ∀ t k, K[t]? = some k → k ∈ inK (atLeaf cs (2 * (i + t))) → atLeaf cs (2 * (i + t) + 1) ≠ []

theorem Placed.tail {i : ℕ} {k : Key} {K : List Key} {cs : List Chg} (h : Placed i (k :: K) cs) : Placed (i + 1) K cs := by
  have e : ∀ t, i + 1 + t = i + (t + 1) := fun t => by omega
  refine ⟨h.sorted, fun t y hy s k' hk hs => ?_, fun t y hy s k' hk hs => ?_, fun t k' hk hy => ?_⟩
  · rw [e] at hy; exact h.above (t + 1) y hy (s + 1) k' (by simpa using hk) (by omega)
  · rw [e] at hy; exact h.below (t + 1) y hy (s + 1) k' (by simpa using hk) (by omega)
  · rw [e] at hy ⊢; exact h.gone (t + 1) k' (by simpa using hk) hy

theorem nowK_lt {cs : List Chg} : ∀ (K : List Key) (i : ℕ), K.Pairwise (· < ·) → Placed i K cs → (nowK i K cs).Pairwise (· < ·)
  | [], i, _, h => h.sorted _
  | k :: K, i, hK, h => by
    rw [List.pairwise_cons] at hK
    have h1 := nowK_lt K (i + 1) hK.2 h.tail
    -- everything behind the first point is greater than it
    have h2 : ∀ x ∈ nowK (i + 1) K cs, k < x := fun x hx => by
      rcases (mem_nowK K (i + 1)).1 hx with ⟨t, _, h3⟩ | ⟨t, h3, _⟩
      · exact h.above (t + 1) x (by rwa [show i + (t + 1) = i + 1 + t by omega]) 0 k rfl (by omega)
      · exact hK.1 x (List.mem_of_getElem? h3)
    have h3 : ∀ y ∈ inK (atLeaf cs (2 * i)), y ≤ k := fun y hy => h.below 0 y hy 0 k rfl le_rfl
    rw [nowK, List.pairwise_append, List.pairwise_append]
    refine ⟨h.sorted _, ⟨by split_ifs <;> simp, h1, fun x hx y hy => ?_⟩, fun y hy x hx => ?_⟩
    · split_ifs at hx with h4
      · rw [List.mem_singleton.1 hx]; exact h2 y hy
      · exact absurd hx List.not_mem_nil
    · rcases List.mem_append.1 hx with hx | hx
      · split_ifs at hx with h4
        · rw [List.mem_singleton.1 hx]
          refine lt_of_le_of_ne (h3 y hy) fun e => ?_
          exact h.gone 0 k rfl (e ▸ hy) (by simpa using h4)
        · exact absurd hx List.not_mem_nil
      · exact lt_of_le_of_lt (h3 y hy) (h2 x hx)

end RangeLIS.Corridor.Alg.V7
