module

public import RangeLIS.CubeBlock.SnapLinks

/-!
# Static scores from an antichain of sources: the vertices that are built have the properties used

`links_inv`: the entries made by `links` fit all vertices. `net_of`: the sorted list of the vertices of all terminals is a `Net`. The
argument for `near`: let the terminal `t` be below the vertex `s`, and let `d` be a common ancestor of both positions between them. If `d` is the
position of `s`, then `t` has a vertex on the line of `s`. If not, `d` is an ancestor of the terminal of `s` too, so the row of `s` has a vertex
at `d`, and the west neighbour of `s` is not before it.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open DynLIS WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps

variable {src : List Point} {Z : Grid} {L pre ss : List Spot} {s : Spot} {q : Point} {dn : List (Point × Spot)}

/-- A point or a source has one link for all sources. -/
theorem fit_const (H : Plane src Z) (h0 : s.kind ≠ 0) (r : Ref)
    (h : ∀ i < src.length, dbl (srcAt src i) ≤ s.at → Means (worldOf H) dn r i (sc Z (srcAt src i) s.at)) :
    Fit (worldOf H) 0 src.length dn (q, s) ⟨-2, -2, (none, 0), r⟩ := by
  have hw : ∀ i, isWest Z (srcAt src i) (q, s) = false := fun i => by
    simp only [isWest, decide_eq_false_iff_not]; exact fun h => h0 h.1.1
  have low : ∀ i < src.length, ¬ 2 * (srcAt src i).1 ≤ -2 := fun i hi => by have := H.low _ (srcAt_mem hi); omega
  constructor
  · exact fun i _ _ _ => hw i
  · exact fun i _ hi h1 => absurd h1 (low i hi)
  · exact fun i _ hi h1 => absurd h1 (low i hi)
  · intro i _ _ _ h1
    change isWest Z _ _ = true at h1
    rw [hw] at h1; cases h1
  · exact fun i _ hi ho _ => h i hi ho

theorem fit_link (H : Plane src Z) (N : Net src Z L) (hL : L = pre ++ s :: ss) (hd : dn.map Prod.snd = pre) (hq : Prev pre q) :
    Fit (worldOf H) 0 src.length dn (q, s) (link L.toArray pre.length q s).val := by
  have hs : s ∈ L := by simp [hL]
  rcases N.kinds s hs with h0 | h0 | h0
  · simp only [link, h0, val_bind, val_pure, OfNat.zero_ne_ofNat, zero_ne_one, ↓reduceIte]
    exact fit_plain H N hL hd hq h0
  · simp only [link, h0, val_bind, val_pure, OfNat.one_ne_ofNat, ↓reduceIte]
    refine fit_const H (by omega) _ fun i hi ho => ?_
    obtain ⟨z, z1, z2, s', s1, s2⟩ := N.head s hs h0
    have hz := H.apart z z1 _ (srcAt_mem hi)
    rw [z2, dbl_le, half_dbl] at ho
    obtain ⟨p1, p2⟩ := score_head H.sorted H.keys z1 ho hz.1 hz.2
    have e1 : s.pos = 2 * z.1 := congrArg Prod.fst z2
    have e2 : s.key = 2 * z.2 := congrArg Prod.snd z2
    obtain ⟨q', hq'⟩ := lookup N hL hd s1 s2 (.inl (by simp only [Spot.at]; omega))
    have hh : half s'.at = (z.1 - 1, z.2 - 1) := by rw [s2, half]; simp only [Prod.mk.injEq]; omega
    refine ⟨_, hq', show dbl _ ≤ s'.at from dbl_le.2 (hh ▸ p1), ?_⟩
    change sc Z _ s'.at + 1 = _
    rw [sc, sc, hh, z2, half_dbl, p2]
  · simp only [link, h0, val_pure, ↓reduceIte]
    refine fit_const H (by omega) _ fun i hi ho => ?_
    obtain ⟨p, p1, p2⟩ := N.source s hs h0
    rw [p2, dbl_le, half_dbl] at ho
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 p1
    have hj' := (List.getElem?_eq_some_iff.1 hj).1
    rw [← srcAt_eq hj] at ho
    have o1 : (srcAt src i).1 ≤ (srcAt src j).1 := ho.1
    have o2 : (srcAt src i).2 ≤ (srcAt src j).2 := ho.2
    have e : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · have := srcAt_lt H.anti h hj'; omega
      · exact h
      · have := srcAt_lt H.anti h hi; omega
    change 0 = _
    rw [sc, p2, half_dbl, ← srcAt_eq hj, e, score_self H.sorted]

/-- **The entries fit.** -/
theorem links_inv (H : Plane src Z) (N : Net src Z L) : ∀ (ss pre : List Spot) (dn : List (Point × Spot)) (q : Point), L = pre ++ ss →
    dn.map Prod.snd = pre → Prev pre q → Inv (worldOf H) 0 src.length dn (trail q ss) (links L.toArray pre.length q ss).val
  | [], _, _, _, _, _, _ => trivial
  | s :: ss, pre, dn, q, hL, hd, hq => by
    have ih := links_inv H N ss (pre ++ [s]) (dn ++ [(q, s)]) s.at (by simp [hL]) (by simp [hd]) (.inr ⟨pre, s, rfl, rfl⟩)
    rw [List.length_append, List.length_singleton] at ih
    exact ⟨fit_link H N hL hd hq, ih⟩

/-! ### The terminals -/

theorem mem_terminals {t : Point × ℕ} : t ∈ (terminals src Z).val ↔
    (∃ p ∈ src, t = (dbl p, 2)) ∨ (∃ z ∈ Z, t = (dbl z, 1)) ∨ ∃ z ∈ Z, t = ((2 * z.1 - 1, 2 * z.2 - 1), 0) := by
  simp [terminals, dbl, eq_comm]

theorem terms_of (H : Plane src Z) {n : ℕ} (hb : ∀ z ∈ Z ++ src, 0 ≤ z.1 ∧ z.1 ≤ n ∧ 0 ≤ z.2 ∧ z.2 ≤ n) :
    Terms (2 * n + 1) (terminals src Z).val := by
  constructor
  · intro t ht
    rcases mem_terminals.1 ht with ⟨p, h, rfl⟩ | ⟨p, h, rfl⟩ | ⟨p, h, rfl⟩ <;> have := hb p (by simp [h]) <;> simp only [dbl] <;> omega
  · have e : ((terminals src Z).val.map fun t => t.1.2) =
        src.map (fun p => 2 * p.2) ++ (Z.map (fun z => 2 * z.2) ++ Z.map fun z => 2 * z.2 - 1) := by
      simp [terminals, Function.comp_def]
    have hn : ∀ c : ℤ, (Z.map fun z => 2 * z.2 - c).Nodup := fun c => by
      have := H.keys.map (f := fun x : ℤ => 2 * x - c) (fun a b h => by simp only at h; omega)
      rwa [List.map_map] at this
    rw [e]
    refine List.nodup_append.2 ⟨?_, List.nodup_append.2 ⟨by simpa using hn 0, hn 1, ?_⟩, ?_⟩
    · exact List.pairwise_map.2 (H.anti.imp fun h => by omega)
    · rintro a ha b hb' rfl
      obtain ⟨z, -, h1⟩ := List.mem_map.1 ha
      obtain ⟨z', -, h2⟩ := List.mem_map.1 hb'
      omega
    · rintro a ha b hb' rfl
      obtain ⟨p, p1, p2⟩ := List.mem_map.1 ha
      rcases List.mem_append.1 hb' with h | h <;> obtain ⟨z, z1, z2⟩ := List.mem_map.1 h
      · have := (H.apart z z1 p p1).2; omega
      · omega

theorem net_of (H : Plane src Z) {n : ℕ} (hb : ∀ z ∈ Z ++ src, 0 ≤ z.1 ∧ z.1 ≤ n ∧ 0 ≤ z.2 ∧ z.2 ≤ n) (ho : InOrder L)
    (hm : ∀ s, s ∈ L ↔ s ∈ (gather (2 * n + 1) (terminals src Z).val).val) : Net src Z L := by
  have T := terms_of H hb
  have keys : ∀ t ∈ (terminals src Z).val, -1 ≤ t.1.2 := fun t ht => by
    rcases mem_terminals.1 ht with ⟨p, h, rfl⟩ | ⟨p, h, rfl⟩ | ⟨p, h, rfl⟩ <;> have := hb p (by simp [h]) <;> simp only [dbl] <;> omega
  -- the vertex of a terminal at an ancestor of its position
  have mk : ∀ t ∈ (terminals src Z).val, ∀ d ∈ (climb (-1) (2 * n + 1) t.1.1).val, ∃ s ∈ L, s.at = (d, t.1.2) := fun t ht d hd => by
    obtain ⟨s, h1, h2⟩ := gather_at ht T hd; exact ⟨s, (hm s).2 h1, h2⟩
  constructor
  · exact ho
  · intro s hs
    obtain ⟨t, t1, t2⟩ := mem_gather.1 ((hm s).1 hs)
    obtain ⟨a, b, -⟩ := T.row t1 t2
    have := T.range t t1
    exact ⟨(climb_range this.1 this.2 a).1, b ▸ keys t t1⟩
  · intro s hs
    obtain ⟨t, t1, t2⟩ := mem_gather.1 ((hm s).1 hs)
    obtain ⟨-, -, c, -⟩ := T.row t1 t2
    rcases mem_terminals.1 t1 with ⟨p, h, rfl⟩ | ⟨p, h, rfl⟩ | ⟨p, h, rfl⟩ <;> simp only at c <;> split_ifs at c <;> simp [c]
  · intro s hs h
    obtain ⟨t, t1, t2⟩ := mem_gather.1 ((hm s).1 hs)
    obtain ⟨-, b, c, -⟩ := T.row t1 t2
    rcases mem_terminals.1 t1 with ⟨p, h', rfl⟩ | ⟨p, h', rfl⟩ | ⟨p, h', rfl⟩ <;> simp only at b c <;> split_ifs at c with e <;> try omega
    exact ⟨p, h', Prod.ext e b⟩
  · intro s hs h
    obtain ⟨t, t1, t2⟩ := mem_gather.1 ((hm s).1 hs)
    obtain ⟨-, b, c, -⟩ := T.row t1 t2
    rcases mem_terminals.1 t1 with ⟨p, h', rfl⟩ | ⟨p, h', rfl⟩ | ⟨p, h', rfl⟩ <;> simp only at b c <;> split_ifs at c with e <;> try omega
    have t' : (((2 * p.1 - 1, 2 * p.2 - 1), 0) : Point × ℕ) ∈ (terminals src Z).val := mem_terminals.2 (.inr (.inr ⟨p, h', rfl⟩))
    obtain ⟨r1, r2⟩ := T.range _ t'
    obtain ⟨s', s1, s2⟩ := mk _ t' _ (climb_self r1 r2)
    exact ⟨p, h', Prod.ext e b, s', s1, by rw [s2, e, b]; rfl⟩
  · intro s hs _
    obtain ⟨t, t1, t2⟩ := mem_gather.1 ((hm s).1 hs)
    obtain ⟨-, b, -, d, -, f, -⟩ := T.row t1 t2
    exact ⟨f, d.imp id fun d => b ▸ mk t t1 _ d⟩
  · intro s hs h0 u hu hle
    obtain ⟨t, t1, t2⟩ := mem_gather.1 ((hm s).1 hs)
    obtain ⟨a, b, c, -, -, -, g⟩ := T.row t1 t2
    obtain ⟨r1, r2⟩ := T.range t t1
    obtain ⟨k, k0, u1⟩ : ∃ k : ℕ, k ≠ 0 ∧ (dbl u, k) ∈ (terminals src Z).val := by
      rcases hu with hu | hu
      · exact ⟨2, by omega, mem_terminals.2 (.inl ⟨u, hu, rfl⟩)⟩
      · exact ⟨1, by omega, mem_terminals.2 (.inr (.inl ⟨u, hu, rfl⟩))⟩
    obtain ⟨v1, v2⟩ := T.range _ u1
    have l1 : 2 * u.1 ≤ s.pos := hle.1
    have l2 : 2 * u.2 ≤ s.key := hle.2
    obtain ⟨d, d1, d2, d3, d4⟩ := climb_meet v1 l1 (climb_range r1 r2 a).2
    rcases d4.lt_or_eq with d4 | rfl
    · exact .inl (d3.trans (g d (climb_trans r1 r2 a d2) d4))
    rcases l2.lt_or_eq with l2 | l2
    · obtain ⟨s', s1, s2⟩ := mk _ u1 _ d1
      have e1 : s'.pos = s.pos := congrArg Prod.fst s2
      have e2 : s'.key = 2 * u.2 := congrArg Prod.snd s2
      exact .inr ⟨s', s1, e1, e2.ge, e2 ▸ l2⟩
    · have e : (dbl u, k) = t := T.eq u1 t1 (l2.trans b)
      subst e
      rcases l1.lt_or_eq with l1 | l1
      · exact .inl (g _ (climb_self v1 v2) l1)
      · rw [h0, ite_eq_left (show s.pos = (dbl u, k).1.1 from l1.symm)] at c; exact absurd c.symm k0

end DynLIS.CubeBlock.K4
