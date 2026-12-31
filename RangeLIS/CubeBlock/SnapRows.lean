module

public import RangeLIS.CubeBlock.SnapGrid

/-!
# Static scores from an antichain of sources: the vertices

`climb lo hi x` lists the ancestors of `x` in a binary tree over the integers `lo ≤ x < hi`. Two facts are used: `x ≤ y` have a common
ancestor between them (`climb_meet`), and an ancestor of an ancestor is an ancestor (`climb_trans`). `gather` makes the vertices of all
terminals (`mem_gather`, `mem_row`); no two of them are at the same place when the terminals have different keys (`gather_nodup`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open DynLIS WaveLIS CubeOuter RangeLIS RangeLIS.Steps

/-! ### Ancestors -/

variable {lo hi x y d : ℤ}

/-- The recursion of `climb` on values. -/
theorem climb_val (lo hi x : ℤ) : (climb lo hi x).val = if lo < hi then
    if x = (lo + hi) / 2 then [x] else if x < (lo + hi) / 2 then (climb lo ((lo + hi) / 2) x).val ++ [(lo + hi) / 2]
    else (lo + hi) / 2 :: (climb ((lo + hi) / 2 + 1) hi x).val else [] := by
  rw [climb]; split_ifs <;> simp [*]

theorem climb_facts (k : ℕ) : ∀ lo hi x : ℤ, (hi - lo).toNat ≤ k → lo ≤ x → x < hi →
    x ∈ (climb lo hi x).val ∧ (∀ d ∈ (climb lo hi x).val, lo ≤ d ∧ d < hi) ∧ (climb lo hi x).val.Pairwise (· < ·) := by
  induction k with
  | zero => intro lo hi x h h1 h2; omega
  | succ k ih =>
    intro lo hi x h h1 h2
    rw [climb_val, ite_eq_left (by omega)]
    split_ifs with e1 e2
    · simp; omega
    · obtain ⟨a, b, c⟩ := ih lo ((lo + hi) / 2) x (by omega) h1 e2
      refine ⟨by simp [a], fun d hd => ?_, ?_⟩
      · rcases List.mem_append.1 hd with hd | hd
        · have := b d hd; omega
        · rw [List.mem_singleton.1 hd]; omega
      · exact List.pairwise_append.2 ⟨c, by simp, fun d hd e he => by rw [List.mem_singleton.1 he]; exact (b d hd).2⟩
    · obtain ⟨a, b, c⟩ := ih ((lo + hi) / 2 + 1) hi x (by omega) (by omega) h2
      refine ⟨by simp [a], fun d hd => ?_, ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · omega
        · have := b d hd; omega
      · exact List.pairwise_cons.2 ⟨fun d hd => by have := b d hd; omega, c⟩

theorem climb_self (h1 : lo ≤ x) (h2 : x < hi) : x ∈ (climb lo hi x).val := (climb_facts _ lo hi x le_rfl h1 h2).1

theorem climb_range (h1 : lo ≤ x) (h2 : x < hi) (h : d ∈ (climb lo hi x).val) : lo ≤ d ∧ d < hi := (climb_facts _ lo hi x le_rfl h1 h2).2.1 d h

theorem climb_sorted (h1 : lo ≤ x) (h2 : x < hi) : (climb lo hi x).val.Pairwise (· < ·) := (climb_facts _ lo hi x le_rfl h1 h2).2.2

theorem climb_trans_aux (k : ℕ) : ∀ lo hi x y d : ℤ, (hi - lo).toNat ≤ k → lo ≤ x → x < hi → y ∈ (climb lo hi x).val →
    d ∈ (climb lo hi y).val → d ∈ (climb lo hi x).val := by
  induction k with
  | zero => intro lo hi x y d h h1 h2; omega
  | succ k ih =>
    intro lo hi x y d h h1 h2 hy hd
    have hl : lo < hi := by omega
    rw [climb_val, ite_eq_left hl] at hy hd ⊢
    split_ifs at hy hd ⊢ with e1 e2 e3 e4 e5 e6 e7 e8 <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy hd ⊢
    all_goals try omega
    · rcases hd with hd | hd
      · rcases hy with hy | hy
        · exact .inl (ih lo _ x y d (by omega) h1 (by omega) hy hd)
        · omega
      · exact .inr hd
    · rcases hy with hy | hy
      · have := climb_range h1 (by omega) hy; omega
      · omega
    · rcases hy with hy | hy
      · omega
      · have := climb_range (by omega) h2 hy; omega
    · rcases hd with hd | hd
      · exact .inl hd
      · rcases hy with hy | hy
        · omega
        · exact .inr (ih _ hi x y d (by omega) (by omega) h2 hy hd)

/-- An ancestor of an ancestor is an ancestor. -/
theorem climb_trans (h1 : lo ≤ x) (h2 : x < hi) (hy : y ∈ (climb lo hi x).val) (hd : d ∈ (climb lo hi y).val) : d ∈ (climb lo hi x).val :=
  climb_trans_aux _ lo hi x y d le_rfl h1 h2 hy hd

theorem climb_meet_aux (k : ℕ) : ∀ lo hi x y : ℤ, (hi - lo).toNat ≤ k → lo ≤ x → x ≤ y → y < hi →
    ∃ d ∈ (climb lo hi x).val, d ∈ (climb lo hi y).val ∧ x ≤ d ∧ d ≤ y := by
  induction k with
  | zero => intro lo hi x y h h1 h2; omega
  | succ k ih =>
    intro lo hi x y h h1 h2 h3
    have hm : ∀ z, (lo + hi) / 2 ∈ (climb lo hi z).val := fun z => by
      rw [climb_val, ite_eq_left (by omega)]; split_ifs with a b
      · simp [a]
      all_goals simp
    by_cases a : x ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ y
    · exact ⟨_, hm x, hm y, a.1, a.2⟩
    · by_cases b : y < (lo + hi) / 2
      · obtain ⟨d, d1, d2, d3⟩ := ih lo ((lo + hi) / 2) x y (by omega) h1 h2 b
        refine ⟨d, ?_, ?_, d3⟩ <;> rw [climb_val, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] <;> simp [d1, d2]
      · obtain ⟨d, d1, d2, d3⟩ := ih ((lo + hi) / 2 + 1) hi x y (by omega) (by omega) h2 h3
        refine ⟨d, ?_, ?_, d3⟩ <;> rw [climb_val, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] <;> simp [d1, d2]

/-- Two integers have a common ancestor between them. -/
theorem climb_meet (h1 : lo ≤ x) (h2 : x ≤ y) (h3 : y < hi) : ∃ d ∈ (climb lo hi x).val, d ∈ (climb lo hi y).val ∧ x ≤ d ∧ d ≤ y :=
  climb_meet_aux _ lo hi x y le_rfl h1 h2 h3

/-! ### Rows -/

def Spot.at (s : Spot) : Point := (s.pos, s.key)

theorem row_pos (x y : ℤ) (k : ℕ) : ∀ (ds : List ℤ) (w : ℤ), (row x y k w ds).val.map Spot.pos = ds
  | [], _ => rfl
  | d :: ds, w => by simp [row, row_pos x y k ds d]

/-- A vertex of a row: its west neighbour is the last vertex of the row before it. -/
theorem mem_row {k : ℕ} {s : Spot} : ∀ (ds : List ℤ) (w : ℤ), (∀ d ∈ ds, w < d) → ds.Pairwise (· < ·) → s ∈ (row x y k w ds).val →
    s.pos ∈ ds ∧ s.key = y ∧ s.kind = (if s.pos = x then k else 0) ∧ (s.west = w ∨ s.west ∈ ds) ∧ w ≤ s.west ∧ s.west < s.pos ∧
      ∀ d ∈ ds, d < s.pos → d ≤ s.west
  | [], _, _, _, h => by simp [row] at h
  | d :: ds, w, hw, hs, h => by
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 hs
    simp only [row, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨by simp, rfl, rfl, .inl rfl, le_rfl, hw d (by simp), fun e he hlt => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd hlt (lt_irrefl _)
      · exact absurd hlt (not_lt.2 (s1 e he).le)
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := mem_row ds d s1 s2 h
      refine ⟨by simp [a1], a2, a3, .inr ?_, (hw d (by simp)).le.trans a5, a6, fun e he hlt => ?_⟩
      · rcases a4 with a4 | a4 <;> simp [a4]
      · rcases List.mem_cons.1 he with rfl | he
        · exact a5
        · exact a7 e he hlt

/-! ### All vertices -/

variable {top : ℤ} {ts : List (Point × ℕ)} {s : Spot}

theorem mem_gather : s ∈ (gather top ts).val ↔ ∃ t ∈ ts, s ∈ (row t.1.1 t.1.2 t.2 (-2) (climb (-1) top t.1.1).val).val := by
  induction ts with
  | nil => simp [gather]
  | cons t ts ih => simp [gather, ih]

/-- The positions of the terminals are in the tree, and their keys are different. -/
structure Terms (top : ℤ) (ts : List (Point × ℕ)) : Prop where
  range : ∀ t ∈ ts, -1 ≤ t.1.1 ∧ t.1.1 < top
  keys : (ts.map fun t => t.1.2).Nodup

theorem Terms.eq (h : Terms top ts) {t t' : Point × ℕ} (ht : t ∈ ts) (ht' : t' ∈ ts) (e : t.1.2 = t'.1.2) : t = t' :=
  List.inj_on_of_nodup_map h.keys ht ht' e

theorem Terms.row (h : Terms top ts) {t : Point × ℕ} (ht : t ∈ ts) (hs : s ∈ (row t.1.1 t.1.2 t.2 (-2) (climb (-1) top t.1.1).val).val) :
    s.pos ∈ (climb (-1) top t.1.1).val ∧ s.key = t.1.2 ∧ s.kind = (if s.pos = t.1.1 then t.2 else 0) ∧
      (s.west = -2 ∨ s.west ∈ (climb (-1) top t.1.1).val) ∧ -2 ≤ s.west ∧ s.west < s.pos ∧
      ∀ d ∈ (climb (-1) top t.1.1).val, d < s.pos → d ≤ s.west := by
  obtain ⟨h1, h2⟩ := h.range t ht
  exact mem_row _ _ (fun d hd => by have := climb_range h1 h2 hd; omega) (climb_sorted h1 h2) hs

/-- There is a vertex in the row of `t` at each ancestor of its position. -/
theorem gather_at {t : Point × ℕ} (ht : t ∈ ts) (h : Terms top ts) (hd : d ∈ (climb (-1) top t.1.1).val) :
    ∃ s ∈ (gather top ts).val, s.at = (d, t.1.2) := by
  rw [← row_pos t.1.1 t.1.2 t.2 (climb (-1) top t.1.1).val (-2)] at hd
  obtain ⟨s, h1, h2⟩ := List.mem_map.1 hd
  exact ⟨s, mem_gather.2 ⟨t, ht, h1⟩, Prod.ext h2 (h.row ht h1).2.1⟩

theorem gather_nodup (h : Terms top ts) : ((gather top ts).val.map Spot.at).Nodup := by
  induction ts with
  | nil => simp [gather]
  | cons t ts ih =>
    obtain ⟨k1, k2⟩ := List.nodup_cons.1 (List.map_cons ▸ h.keys)
    have h' : Terms top ts := ⟨fun t ht => h.range t (by simp [ht]), k2⟩
    obtain ⟨h1, h2⟩ := h.range t (by simp)
    simp only [gather, val_bind, val_appendL, List.map_append]
    refine List.nodup_append.2 ⟨?_, ih h', ?_⟩
    · refine List.Nodup.of_map Prod.fst ?_
      rw [List.map_map]
      change ((row _ _ _ _ _).val.map Spot.pos).Nodup
      rw [row_pos]; exact (climb_sorted h1 h2).imp fun h => h.ne
    · rintro a ha b hb rfl
      obtain ⟨s, s1, rfl⟩ := List.mem_map.1 ha
      obtain ⟨s', s2, e⟩ := List.mem_map.1 hb
      obtain ⟨t', t1, t2⟩ := mem_gather.1 s2
      have e1 := (h.row (by simp) s1).2.1
      have e2 := (h'.row t1 t2).2.1
      have e3 : s'.key = s.key := congrArg Prod.snd e
      exact k1 (List.mem_map.2 ⟨t', t1, by rw [← e2, e3, e1]⟩)

end DynLIS.CubeBlock.K4
