module

public import DynLIS.Window

/-!
# Monge and point-change properties of LIS rectangles

The score is defined with the repository's brute-force strict LIS. Coordinates
are arbitrary integers. The list is ordered strictly by position. No hypothesis
of distinct keys is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace WaveLIS

open DynLIS

abbrev Point := ℤ × ℤ
abbrev Sorted (X : List Point) := X.Pairwise (fun p q => p.1 < q.1)

/-- The northwest order, weak in both coordinates. -/
def NW (a b : Point) : Prop := b.1 ≤ a.1 ∧ a.2 ≤ b.2

/-- Only the points in the half-open rectangle `(p,q]` can contribute. -/
def interior (p q r : Point) : Bool :=
  decide (p.1 < r.1 ∧ p.2 < r.2 ∧ r.1 ≤ q.1 ∧ r.2 ≤ q.2)

def score (X : List Point) (p q : Point) : ℤ :=
  (lis ((X.filter (interior p q)).map Prod.snd) : ℤ)

def Fits (X : List Point) (p q : Point) (C : List Point) : Prop :=
  IsChain C ∧ ∀ z ∈ C, z ∈ X ∧ Dom p z ∧ z ≤ q

def Split (C : List Point) (u : Point) : Prop :=
  ∀ r ∈ C, r ≤ u ∨ Dom u r

variable {X C D : List Point} {p q r u v z : Point}

private theorem mem_interior :
    z ∈ X.filter (interior p q) ↔ z ∈ X ∧ Dom p z ∧ z ≤ q := by
  simp only [List.mem_filter, interior, decide_eq_true_eq, Dom, Prod.le_def, and_assoc]

theorem realize (hX : Sorted X) (p q : Point) :
    ∃ C, Fits X p q C ∧ score X p q = C.length := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis ((X.filter (interior p q)).map Prod.snd)
  obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.1 hs
  refine ⟨t, ⟨?_, fun z hz => mem_interior.mp (ht.subset hz)⟩, ?_⟩
  · exact ((hX.filter _).sublist ht).and (hinc.of_map Prod.snd (fun _ _ h => h))
  · simpa [score] using congrArg (fun n : ℕ => (n : ℤ)) hlen.symm

theorem fits_le (hX : Sorted X) (h : Fits X p q C) :
    (C.length : ℤ) ≤ score X p q := by
  have sub : C.Sublist (X.filter (interior p q)) :=
    sublist_of_subset_sorted (hX.filter _) (h.1.imp (fun a => a.1))
      (fun z hz => mem_interior.mpr (h.2 z hz))
  have le := le_lis (sub.map Prod.snd) (h.1.map Prod.snd (fun _ _ a => a.2))
  simpa [score] using le

theorem score_join (hX : Sorted X) (hpu : p ≤ u) (huq : u ≤ q) :
    score X p u + score X u q ≤ score X p q := by
  obtain ⟨C, hC, eC⟩ := realize hX p u
  obtain ⟨D, hD, eD⟩ := realize hX u q
  have fit : Fits X p q (C ++ D) := by
    refine ⟨List.pairwise_append.mpr ⟨hC.1, hD.1, ?_⟩, ?_⟩
    · intro a ha b hb
      have l := (hC.2 a ha).2.2
      have r := (hD.2 b hb).2.1
      exact ⟨lt_of_le_of_lt l.1 r.1, lt_of_le_of_lt l.2 r.2⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨hm, hp, hu⟩ := hC.2 a ha
        exact ⟨hm, hp, hu.trans huq⟩
      · obtain ⟨hm, hu, hq⟩ := hD.2 a ha
        exact ⟨hm, ⟨lt_of_le_of_lt hpu.1 hu.1, lt_of_le_of_lt hpu.2 hu.2⟩, hq⟩
  simpa [eC, eD] using fits_le hX fit

theorem score_split (hX : Sorted X) (h : Fits X p q C) (cut : Split C u) :
    (C.length : ℤ) ≤ score X p u + score X u q := by
  let f := fun a : Point => decide (a.1 ≤ u.1)
  have f₁ : Fits X p u (C.filter f) := by
    refine ⟨h.1.filter _, ?_⟩
    intro a ha
    obtain ⟨hm, hx⟩ := List.mem_filter.mp ha
    refine ⟨(h.2 a hm).1, (h.2 a hm).2.1, ?_⟩
    exact (cut a hm).resolve_right (fun k => (not_lt.mpr (of_decide_eq_true hx)) k.1)
  have f₂ : Fits X u q (C.filter (!f ·)) := by
    refine ⟨h.1.filter _, ?_⟩
    intro a ha
    obtain ⟨hm, hx⟩ := List.mem_filter.mp ha
    refine ⟨(h.2 a hm).1, ?_, (h.2 a hm).2.2⟩
    exact (cut a hm).resolve_left (fun k => by simp [f, k.1] at hx)
  have he := List.length_eq_length_filter_add (l := C) f
  have h₁ := fits_le hX f₁
  have h₂ := fits_le hX f₂
  omega

/-- Last score's height at or before x, or the starting height when none. -/
def level (D : List Point) (b x : ℤ) : ℤ :=
  ((D.filter (fun a => a.1 ≤ x)).map Prod.snd).foldr max b

private theorem le_level {b x : ℤ} (ha : r ∈ D) (hx : r.1 ≤ x) :
    r.2 ≤ level D b x :=
  le_foldr_max_int (List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, decide_eq_true hx⟩))

private theorem level_le {b x y : ℤ} (hb : b ≤ y)
    (hy : ∀ a ∈ D, a.1 ≤ x → a.2 ≤ y) : level D b x ≤ y := by
  apply foldr_max_le _ _ _ hb
  intro c hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hm, hx⟩ := List.mem_filter.mp ha
  exact hy a hm (of_decide_eq_true hx)

/-- Two chains on crossed feasible pairs have a common splitting vertex.
At the first x where the second chain passes below all remaining points of
the first chain, the height of the second chain splits both of them. -/
theorem shared_split (hC : Fits X p v C) (hD : Fits X u q D)
    (hs : NW p u) (ht : NW q v) (hpv : p ≤ v) (huq : u ≤ q) :
    ∃ z, p ≤ z ∧ u ≤ z ∧ z ≤ q ∧ z ≤ v ∧ Split C z ∧ Split D z := by
  classical
  let h := level D u.2
  have mn (x : ℤ) : u.2 ≤ h x := lo_le_foldr_max _ _
  have mx (x : ℤ) : h x ≤ q.2 :=
    level_le huq.2 (fun a ha _ => (hD.2 a ha).2.2.2)
  let ok (x : ℤ) := ∀ a ∈ C, x < a.1 → h x < a.2
  let I := (Finset.Icc p.1 v.1).filter ok
  have ne : I.Nonempty :=
    ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpv.1, le_rfl⟩,
      fun a ha hx => False.elim ((not_lt.mpr (hC.2 a ha).2.2.1) hx)⟩⟩
  let x := I.min' ne
  obtain ⟨xi, good⟩ := Finset.mem_filter.mp (I.min'_mem ne)
  have hx : p.1 ≤ x ∧ x ≤ v.1 := Finset.mem_Icc.mp xi
  refine ⟨(x, h x), ⟨hx.1, hs.2.trans (mn x)⟩, ⟨hs.1.trans hx.1, mn x⟩,
    ⟨hx.2.trans ht.1, mx x⟩, ⟨hx.2, (mx x).trans ht.2⟩, ?_, ?_⟩
  · intro a ha
    rcases lt_or_ge x a.1 with hax | hax
    · exact Or.inr ⟨hax, good a ha hax⟩
    left
    refine ⟨hax, ?_⟩
    have ha₁ := (hC.2 a ha).2.1.1
    have bad : ¬ ok (x - 1) := by
      intro yes
      have m : x - 1 ∈ I := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, yes⟩
      have : x ≤ x - 1 := I.min'_le _ m
      omega
    unfold ok at bad
    push Not at bad
    obtain ⟨b, hb, hb₁, hb₂⟩ := bad
    have mono : h (x - 1) ≤ h x :=
      level_le (mn x) (fun d hd hdx => le_level hd (by omega))
    have ab : a.2 ≤ b.2 := by
      rcases pairwise_total hC.1 ha hb with rfl | k | k
      · exact le_rfl
      · exact k.2.le
      · have := k.1
        omega
    exact ab.trans (hb₂.trans mono)
  · intro a ha
    rcases le_or_gt a.1 x with hax | hax
    · exact Or.inl ⟨hax, le_level ha hax⟩
    right
    refine ⟨hax, ?_⟩
    change h x < a.2
    apply Int.lt_of_le_sub_one
    apply level_le (by have := (hD.2 a ha).2.1.2; omega)
    intro b hb hbx
    have lt : b.2 < a.2 :=
      (dom_of_lt true hD.1 hb ha (by simpa [coord] using hbx.trans_lt hax)).2
    omega

/-- Anti-Monge for arbitrary antitone endpoints, including coincident cuts. -/
theorem grid_monge (hX : Sorted X) (hs : NW p u) (ht : NW q v)
    (hpv : p ≤ v) (huq : u ≤ q) :
    p ≤ q ∧ u ≤ v ∧
    score X p v + score X u q ≤ score X p q + score X u v := by
  obtain ⟨C, hC, eC⟩ := realize hX p v
  obtain ⟨D, hD, eD⟩ := realize hX u q
  obtain ⟨z, hp, hu, hq, hv, c, d⟩ := shared_split hC hD hs ht hpv huq
  refine ⟨hp.trans hq, hu.trans hv, ?_⟩
  have l := score_split hX hC c
  have r := score_split hX hD d
  have a := score_join hX hp hq
  have b := score_join hX hu hv
  omega

/-! ## Deletion of a single scoring point -/

theorem sorted_erase (hX : Sorted X) (z : Point) : Sorted (X.erase z) :=
  hX.sublist List.erase_sublist

private theorem nodup_of_sorted (hX : Sorted X) : X.Nodup :=
  hX.imp (fun {_ _} lt eq => lt.ne (congrArg Prod.fst eq))

theorem score_erase_le (hX : Sorted X) (z p q : Point) :
    score (X.erase z) p q ≤ score X p q := by
  obtain ⟨C, hC, e⟩ := realize (sorted_erase hX z) p q
  rw [e]
  apply fits_le hX
  exact ⟨hC.1, fun a ha =>
    ⟨List.erase_subset (hC.2 a ha).1, (hC.2 a ha).2⟩⟩

theorem score_erase_unit (hX : Sorted X) (z p q : Point) :
    score X p q ≤ score (X.erase z) p q + 1 := by
  obtain ⟨C, hC, e⟩ := realize hX p q
  have nd : C.Nodup := nodup_of_sorted (hC.1.imp (fun h => h.1))
  have fit : Fits (X.erase z) p q (C.erase z) := by
    refine ⟨hC.1.sublist List.erase_sublist, ?_⟩
    intro a ha
    obtain ⟨hne, hm⟩ := nd.mem_erase_iff.mp ha
    obtain ⟨hx, h⟩ := hC.2 a hm
    exact ⟨(nodup_of_sorted hX).mem_erase_iff.mpr ⟨hne, hx⟩, h⟩
  have b := fits_le (sorted_erase hX z) fit
  by_cases hz : z ∈ C
  · rw [List.length_erase_of_mem hz] at b
    omega
  · rw [List.erase_of_not_mem hz] at b
    omega

def Changed (X : List Point) (z p q : Point) : Prop :=
  score (X.erase z) p q < score X p q

private theorem essential (hX : Sorted X) (h : Changed X z p q)
    (hC : Fits X p q C) (e : score X p q = C.length) : z ∈ C := by
  by_contra hn
  have f : Fits (X.erase z) p q C := by
    refine ⟨hC.1, ?_⟩
    intro a ha
    have hz : a ≠ z := fun e => hn (e ▸ ha)
    exact ⟨(nodup_of_sorted hX).mem_erase_iff.mpr ⟨hz, (hC.2 a ha).1⟩, (hC.2 a ha).2⟩
  exact (not_lt.mpr (fits_le (sorted_erase hX z) f)) (e ▸ h)

theorem changed_dom (hX : Sorted X) (h : Changed X z p q) : Dom p z ∧ z ≤ q := by
  obtain ⟨C, hC, e⟩ := realize hX p q
  exact (hC.2 z (essential hX h hC e)).2

/-- A boundary of the southwest rectangle through z, excluding z itself. -/
def Gate (z u : Point) : Prop :=
  (u.1 = z.1 ∧ u.2 < z.2) ∨ (u.2 = z.2 ∧ u.1 < z.1)

theorem gate_le (g : Gate z u) : u ≤ z := by
  rcases g with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨a.le, b.le⟩
  · exact ⟨b.le, a.le⟩

/-- Every avoiding chain crosses a proper gate. The last point in the
southwest rectangle may already be on the boundary. -/
private theorem avoiding_gate (hp : Dom p z) (hC : Fits X p q C) (hz : z ∉ C) :
    ∃ u, Gate z u ∧ p ≤ u ∧ Split C u := by
  let L := C.filter (fun a => decide (a ≤ z))
  let x := (L.map Prod.fst).foldr max p.1
  have last : ∃ t, p ≤ t ∧ t ≤ z ∧ t ≠ z ∧ (t = p ∨ t ∈ C) ∧
      ∀ a ∈ C, a ≤ z → a ≤ t := by
    have hm : ∀ a ∈ C, a ≤ z → a.1 ≤ x := fun a ha he =>
      le_foldr_max_int (List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, decide_eq_true he⟩))
    rcases foldr_max_mem_or (L.map Prod.fst) p.1 with h | h
    · refine ⟨p, le_rfl, ⟨hp.1.le, hp.2.le⟩, fun e => hp.1.ne (congrArg Prod.fst e),
        Or.inl rfl, ?_⟩
      intro a ha he
      exact False.elim ((not_le.mpr (hC.2 a ha).2.1.1) ((hm a ha he).trans h.le))
    · obtain ⟨t, ht, et⟩ := List.mem_map.mp h
      obtain ⟨tc, tle⟩ := List.mem_filter.mp ht
      have pt := (hC.2 t tc).2.1
      refine ⟨t, ⟨pt.1.le, pt.2.le⟩, of_decide_eq_true tle, fun e => hz (e ▸ tc),
        Or.inr tc, ?_⟩
      intro a ha he
      rcases pairwise_total hC.1 ha tc with rfl | d | d
      · exact le_rfl
      · exact ⟨d.1.le, d.2.le⟩
      · exact False.elim ((not_le.mpr d.1) ((hm a ha he).trans et.ge))
  obtain ⟨t, pt, tz, tn, mem, before⟩ := last
  have after : ∀ a ∈ C, ¬ a ≤ z → Dom t a := by
    intro a ha na
    rcases mem with rfl | ht
    · exact (hC.2 a ha).2.1
    rcases pairwise_total hC.1 ht ha with rfl | d | d
    · exact False.elim (na tz)
    · exact d
    · exact False.elim (na (le_trans (show a ≤ t from ⟨d.1.le, d.2.le⟩) tz))
  by_cases gt : Gate z t
  · refine ⟨t, gt, pt, ?_⟩
    intro a ha
    exact (em (a ≤ z)).imp (before a ha) (after a ha)
  have tx : t.1 < z.1 := by
    by_contra h
    have e := le_antisymm tz.1 (le_of_not_gt h)
    exact tn (Prod.ext e (le_antisymm tz.2 (le_of_not_gt (fun b => gt (Or.inl ⟨e,b⟩)))))
  have ty : t.2 < z.2 := lt_of_le_of_ne tz.2 (fun e => gt (Or.inr ⟨e,tx⟩))
  by_cases across : ∀ a ∈ C, ¬ a ≤ z → z.1 < a.1
  · refine ⟨(z.1, t.2), Or.inl ⟨rfl, ty⟩, ⟨pt.1.trans tz.1, pt.2⟩, ?_⟩
    intro a ha
    by_cases h : a ≤ z
    · exact Or.inl ⟨h.1, (before a ha h).2⟩
    · exact Or.inr ⟨across a ha h, (after a ha h).2⟩
  push Not at across
  obtain ⟨b, hb, bno, bx⟩ := across
  refine ⟨(t.1, z.2), Or.inr ⟨rfl, tx⟩, ⟨pt.1, pt.2.trans tz.2⟩, ?_⟩
  intro a ha
  by_cases h : a ≤ z
  · exact Or.inl ⟨(before a ha h).1, h.2⟩
  right
  refine ⟨(after a ha h).1, ?_⟩
  have by' : z.2 < b.2 := lt_of_not_ge (fun y => bno ⟨bx, y⟩)
  rcases pairwise_total hC.1 ha hb with rfl | ab | ba
  · exact by'
  · exact lt_of_not_ge (fun y => h ⟨ab.1.le.trans bx, y⟩)
  · exact by'.trans ba.2

private theorem equal_off_rect (hX : Sorted X) (off : ¬ (Dom p z ∧ z ≤ q)) :
    score (X.erase z) p q = score X p q :=
  le_antisymm (score_erase_le hX z p q) (le_of_not_gt (fun h => off (changed_dom hX h)))

/-- The diagonal changes an entry precisely when the route through its
head strictly beats every feasible alternative on the proper gate. -/
theorem gate_criterion (hX : Sorted X) (hp : Dom p z) (hq : z ≤ q) :
    Changed X z p q ↔ ∀ u, Gate z u → p ≤ u →
      score X p u + score X u q < score X p z + score X z q := by
  constructor
  · intro h u g hu
    have left : ¬(Dom p z ∧ z ≤ u) := by
      intro he
      rcases g with ⟨_, hy⟩ | ⟨_, hx⟩
      · exact not_le.mpr hy he.2.2
      · exact not_le.mpr hx he.2.1
    have right : ¬(Dom u z ∧ z ≤ q) := by
      intro he
      rcases g with ⟨hx, _⟩ | ⟨hy, _⟩
      · exact he.1.1.ne hx
      · exact he.1.2.ne hy
    rw [← equal_off_rect hX left, ← equal_off_rect hX right]
    have low := score_join (sorted_erase hX z) hu ((gate_le g).trans hq)
    obtain ⟨C, hC, e⟩ := realize hX p q
    have hz := essential hX h hC e
    have sp : Split C z := by
      intro a ha
      rcases pairwise_total hC.1 ha hz with rfl | d | d
      · exact Or.inl le_rfl
      · exact Or.inl ⟨d.1.le, d.2.le⟩
      · exact Or.inr d
    have high := score_split hX hC sp
    unfold Changed at h
    omega
  · intro strict
    have hl := sorted_erase hX z
    obtain ⟨C, hC, e⟩ := realize hl p q
    have hn : z ∉ C := fun h =>
      (((nodup_of_sorted hX).mem_erase_iff.mp (hC.2 z h).1).1 rfl)
    obtain ⟨u, g, hu, sp⟩ := avoiding_gate hp hC hn
    have low := score_split hl hC sp
    have s := strict u g hu
    have a := score_erase_le hX z p u
    have b := score_erase_le hX z u q
    have high := score_join hX (show p ≤ z from ⟨hp.1.le, hp.2.le⟩) hq
    unfold Changed
    omega

/-- Two aligned changed entries force the entire rectangle between them to
change. This gives horizontal and vertical convexity as well as the reverse
order of endpoints among the nonempty column masks. -/
theorem point_box (hX : Sorted X) {a b c d : Point}
    (h₁ : Changed X z a b) (h₂ : Changed X z c d)
    (ap : NW a p) (pc : NW p c) (bq : NW b q) (qd : NW q d) :
    Changed X z p q := by
  obtain ⟨az, zb⟩ := changed_dom hX h₁
  obtain ⟨cz, zd⟩ := changed_dom hX h₂
  have pz : Dom p z := ⟨lt_of_le_of_lt ap.1 az.1, lt_of_le_of_lt pc.2 cz.2⟩
  have zq : z ≤ q := ⟨zd.1.trans qd.1, zb.2.trans bq.2⟩
  apply (gate_criterion hX pz zq).mpr
  intro u g pu
  have uq := (gate_le g).trans zq
  rcases g with g | g
  · have uz : NW u z := ⟨g.1.ge, g.2.le⟩
    obtain ⟨au, _, l⟩ := grid_monge hX ap uz (show a ≤ z from ⟨az.1.le, az.2.le⟩) pu
    have r := (grid_monge hX uz bq uq zb).2.2
    have s := (gate_criterion hX az zb).mp h₁ u (Or.inl g) au
    omega
  · have zu : NW z u := ⟨g.2.le, g.1.ge⟩
    obtain ⟨_, cu, l⟩ := grid_monge hX pc zu pu (show c ≤ z from ⟨cz.1.le, cz.2.le⟩)
    have r := (grid_monge hX zu qd zd uq).2.2
    have s := (gate_criterion hX cz zd).mp h₂ u (Or.inr g) cu
    omega

/-- Along a chosen attaining chain, use the height of the last scored point
through x, or the starting height. -/
def witness (C : List Point) (p : Point) (x : ℤ) : Point := (x, level C p.2 x)

theorem split_vertical (hX : Sorted X) (hC : Fits X p q C)
    (e : score X p q = C.length) (pq : p ≤ q)
    (x : ℤ) (lx : p.1 ≤ x) (rx : x ≤ q.1) :
    let z := witness C p x
    p ≤ z ∧ z ≤ q ∧ score X p q = score X p z + score X z q := by
  intro z
  have pz : p ≤ z := ⟨lx, lo_le_foldr_max _ _⟩
  have zq : z ≤ q := ⟨rx, level_le pq.2 (fun a ha _ => (hC.2 a ha).2.2.2)⟩
  have sp : Split C z := by
    intro a ha
    rcases le_or_gt a.1 x with hax | hax
    · exact Or.inl ⟨hax, le_level ha hax⟩
    right
    refine ⟨hax, ?_⟩
    change level C p.2 x < a.2
    apply Int.lt_of_le_sub_one
    apply level_le (by have := (hC.2 a ha).2.1.2; omega)
    intro b hb hbx
    have lt : b.2 < a.2 :=
      (dom_of_lt true hC.1 hb ha (by simpa [coord] using hbx.trans_lt hax)).2
    omega
  exact ⟨pz, zq, le_antisymm (e.trans_le (score_split hX hC sp)) (score_join hX pz zq)⟩

/-- Raising the lower key by one loses at most one point of a strict chain,
including when many input keys are equal. -/
theorem key_step (hX : Sorted X) (x y : ℤ) (q : Point) :
    score X (x,y+1) q ≤ score X (x,y) q ∧
    score X (x,y) q ≤ score X (x,y+1) q + 1 := by
  constructor
  · obtain ⟨C, hC, e⟩ := realize hX (x,y+1) q
    rw [e]
    apply fits_le hX
    refine ⟨hC.1, ?_⟩
    intro a ha
    obtain ⟨hm, ⟨hx, hy⟩, hq⟩ := hC.2 a ha
    exact ⟨hm, ⟨hx, lt_trans (show y < y+1 by omega) hy⟩, hq⟩
  · obtain ⟨C, hC, e⟩ := realize hX (x,y) q
    have fit : Fits X (x,y+1) q C.tail := by
      cases C with
      | nil => exact ⟨.nil, by simp⟩
      | cons a C =>
        obtain ⟨ao, rest⟩ := List.pairwise_cons.mp hC.1
        refine ⟨rest, ?_⟩
        intro b hb
        obtain ⟨hm, ⟨hx, _⟩, hq⟩ := hC.2 b (List.mem_cons_of_mem _ hb)
        have h₁ : y < a.2 := (hC.2 a (List.mem_cons_self ..)).2.1.2
        have h₂ : a.2 < b.2 := (ao b hb).2
        exact ⟨hm, ⟨hx, show y+1 < b.2 by omega⟩, hq⟩
    have b := fits_le hX fit
    rw [List.length_tail] at b
    omega

end WaveLIS
