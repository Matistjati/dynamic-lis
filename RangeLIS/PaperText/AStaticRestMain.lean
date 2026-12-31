import RangeLIS.PaperText.AStaticRestRec

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Appendix C of paper 1: the stored tree and "Reading"

`Rec` is what is stored; `static_rest` says that reading it gives `ch(p_i, u)` for `u ∈ V`, that the recursion has depth `≤ ⌈log₂ r⌉`, and that all lists of
free vertices together have at most `|V| (⌈log₂ r⌉ + 1)` elements. `static_reading` is the reading at any vertex. The time is not here (`D*.lean`).
-/

namespace RangeLIS.PaperText

/-- What is stored at the nodes of the recursion: the list `F` of free vertices; the contracted links `c` with their lengths; at an inner node the first source `i₀` of the
second half and the two halves; at a leaf the scores `val` of its free vertices. -/
inductive Rec where
  | leaf (F : Finset Pt) (c : Pt → Pt × ℕ) (val : Pt → ℤ) : Rec
  | node (F : Finset Pt) (c : Pt → Pt × ℕ) (i₀ : ℕ) (first second : Rec) : Rec

namespace Rec

/-- The number of levels below the root of the recursion. -/
def depth : Rec → ℕ
  | leaf .. => 0
  | node _ _ _ a b => max a.depth b.depth + 1

/-- The number of all free vertices of all nodes. (A child needs its links `c` only for the free vertices of its parent: `Contract` says that the reading comes to it with one
of them.) -/
def size : Rec → ℕ
  | leaf F _ _ => F.card
  | node F _ _ a b => F.card + a.size + b.size

open Classical in
/-- "Reading": "If `u` is a pivot, then `u = p_i` and `σ_i(u) = 0`. … Otherwise we go down the recursion to the leaf of `i`. At each level the vertex is free, or it is replaced by
the end of its contracted link, and we add the length." (A point is replaced by `u - (1,1)` with the length `1` in the first link.) -/
noncomputable def read (piv : Finset Pt) : Rec → ℕ → Pt → ℤ
  | leaf _ c val, _, u => (c u).2 + if (c u).1 ∈ piv then 0 else val (c u).1
  | node _ c i₀ a b, i, u => (c u).2 + if (c u).1 ∈ piv then 0 else if i < i₀ then a.read piv i (c u).1 else b.read piv i (c u).1

end Rec

variable {P piv : Finset Pt} {T : STree} {r : ℕ} {p : ℕ → Pt} {We So : Pt → Option Pt}

namespace Setup
variable (D : Setup P piv T r p We So)
include D

open Classical in
/-- "The link is fixed for the second half, and `u` is free in the first half only", and the other way round. -/
theorem children {lo n : ℕ} {F : Finset Pt} {dir : Pt → Bool} (hN : NodeOK P piv T r p We So lo n F dir) (h2 : 2 ≤ n) :
    NodeOK P piv T r p We So lo (n / 2) (F.filter (GoesFirst P p We So (lo + n / 2)))
      (fun u => if u ∈ F ∧ ¬ GoesFirst P p We So (lo + n / 2) u then false else dir u) ∧
    NodeOK P piv T r p We So (lo + n / 2) (n - n / 2) (F.filter fun u => ¬ GoesFirst P p We So (lo + n / 2) u)
      (fun u => if u ∈ F ∧ GoesFirst P p We So (lo + n / 2) u then true else dir u) := by
  have hle := hN.le
  have h₀ : lo + n / 2 < r := by omega
  refine ⟨⟨by omega, by omega, fun u hu hP hpiv hF i a1 a2 a3 => ?_⟩, ⟨by omega, by omega, fun u hu hP hpiv hF i a1 a2 a3 => ?_⟩⟩ <;>
    obtain ⟨g1, g2, g3⟩ := D.one_half u h₀
  · by_cases hu' : u ∈ F
    · have hn : ¬ GoesFirst P p We So (lo + n / 2) u := fun h => hF (Finset.mem_filter.2 ⟨hu', h⟩)
      rw [ite_eq_left ⟨hu', hn⟩]
      refine iff_of_false (by simp) ?_
      by_cases hp : p (lo + n / 2) ≤ u
      · exact g2 hp (fun h => hn (Or.inl ⟨hp, h⟩)) i (by omega) a3
      · rcases g3 hp with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd a3 (h i (by omega))
        · refine absurd (Or.inr ⟨hp, fun h' => ?_⟩) hn
          have a4 : (p i).1 ≤ u.1 ∧ (p i).2 ≤ u.2 := a3
          have := D.order' (show i ≤ lo + n / 2 by omega) h₀
          omega
    · rw [ite_eq_right (fun h => hu' h.1)]
      exact hN.fixed u hu hP hpiv hu' i a1 (by omega) a3
  · by_cases hu' : u ∈ F
    · have hy : GoesFirst P p We So (lo + n / 2) u := by
        by_contra h; exact hF (Finset.mem_filter.2 ⟨hu', h⟩)
      rw [ite_eq_left ⟨hu', hy⟩]
      refine iff_of_true rfl ?_
      rcases hy with ⟨hp, h⟩ | ⟨hp, h⟩
      · exact g1 hp h i a1 (by omega) a3
      · rcases g3 hp with ⟨h', -⟩ | ⟨-, h'⟩
        · exact absurd h' h
        · exact absurd a3 (h' i a1 (by omega))
    · rw [ite_eq_right (fun h => hu' h.1)]
      exact hN.fixed u hu hP hpiv hu' i (by omega) (by omega) a3

/-- The recursion from any node. -/
theorem rec_exists : ∀ (n lo : ℕ) (F : Finset Pt) (dir : Pt → Bool), NodeOK P piv T r p We So lo n F dir →
    ∃ R : Rec, R.depth ≤ Nat.clog 2 n ∧ R.size ≤ F.card * (Nat.clog 2 n + 1) ∧
      ∀ i, lo ≤ i → i < lo + n → ∀ u ∈ V P piv T, p i ≤ u → R.read piv i u = ch P (p i) u := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo F dir hN
    obtain ⟨c, hc⟩ := D.exists_contract hN
    have stop : ∀ i, lo ≤ i → i < lo + n → ∀ u ∈ V P piv T, p i ≤ u → (c u).1 ∈ piv → ch P (p i) u = (c u).2 := fun i h1 h2 u hu hp hpiv => by
      obtain ⟨-, a2, -, -, a5⟩ := hc i h1 h2 u hu hp
      obtain ⟨j, hj, e⟩ := (D.mem_piv _).1 hpiv
      have : (c u).1 = p i := by rw [← e, D.anti (h2.trans_le hN.le) hj (e ▸ a2)]
      rw [a5, this, ch_self, zero_add]
    rcases Nat.lt_or_ge n 2 with h | h
    · have hn1 : n = 1 := by have := hN.pos; omega
      subst hn1
      refine ⟨.leaf F c (fun v => ch P (p lo) v), Nat.zero_le _, Nat.le_mul_of_pos_right _ (Nat.succ_pos _), fun i h1 h2 u hu hp => ?_⟩
      obtain rfl : i = lo := by omega
      simp only [Rec.read]
      split_ifs with hs
      · rw [stop i h1 h2 u hu hp hs, add_zero]
      · rw [(hc i h1 h2 u hu hp).2.2.2.2, add_comm]
    · obtain ⟨n1, n2⟩ := D.children hN h
      obtain ⟨R₁, d1, s1, r1⟩ := ih (n / 2) (by omega) _ _ _ n1
      obtain ⟨R₂, d2, s2, r2⟩ := ih (n - n / 2) (by omega) _ _ _ n2
      have hk : Nat.clog 2 n = Nat.clog 2 (n - n / 2) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) h, show (n + 2 - 1) / 2 = n - n / 2 by omega]
      have hk' : Nat.clog 2 (n / 2) ≤ Nat.clog 2 (n - n / 2) := Nat.clog_mono_right 2 (by omega)
      refine ⟨.node F c (lo + n / 2) R₁ R₂, ?_, ?_, fun i h1 h2 u hu hp => ?_⟩
      · simp only [Rec.depth]; omega
      · simp only [Rec.size]
        have e := Finset.card_filter_add_card_filter_not (s := F) (GoesFirst P p We So (lo + n / 2))
        have s1' := s1.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk'))
        rw [hk, ← e]
        rw [Nat.succ_eq_add_one] at s1'
        nlinarith
      · obtain ⟨a1, a2, -, -, a5⟩ := hc i h1 h2 u hu hp
        simp only [Rec.read]
        split_ifs with hs hi
        · rw [stop i h1 h2 u hu hp hs, add_zero]
        · rw [r1 i h1 hi _ a1 a2, a5, add_comm]
        · rw [r2 i (by omega) (by omega) _ a1 a2, a5, add_comm]

/-- **The recursion and the reading** ("Recursion over the sources", "Reading"). "At the top these are all elements of `V` that are neither pivots nor points." "A vertex is free in one
node of each level. There are `O(log r)` levels". There is a stored tree `R` of depth `≤ ⌈log₂ r⌉` with at most `|V| (⌈log₂ r⌉ + 1)` free vertices in all its nodes, such that the
reading gives `ch(p_i, u)` for every source `i` and every `u ∈ V` with `u ≥ p_i`. By `V_card`, `|V| ≤ (2m + r) · height`.
Difference: only what is stored and read, not the time; "nowhere" is a contracted link that is not used. New proof, as in the text. -/
theorem static_rest (hr : 1 ≤ r) : ∃ R : Rec, R.depth ≤ Nat.clog 2 r ∧ R.size ≤ (V P piv T).ncard * (Nat.clog 2 r + 1) ∧
    ∀ i < r, ∀ u ∈ V P piv T, p i ≤ u → R.read piv i u = ch P (p i) u := by
  classical
  have hf := V_finite P piv T
  let F : Finset Pt := hf.toFinset.filter fun u => u ∉ P ∧ u ∉ piv
  obtain ⟨R, h1, h2, h3⟩ := D.rec_exists r 0 F (fun _ => false) ⟨hr, by omega, fun u hu hP hpiv hF => absurd (Finset.mem_filter.2 ⟨hf.mem_toFinset.2 hu, hP, hpiv⟩) hF⟩
  refine ⟨R, h1, h2.trans (Nat.mul_le_mul_right _ ?_), fun i hi u hu hp => h3 i (Nat.zero_le _) (by omega) u hu hp⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact Finset.card_filter_le _ _

/-- "For other vertices we read `O(log(n+U))` elements of `V` by the last claim of `lem:grid`": `ch(p_i, u)` is the largest value that is read at the vertices `(j', k)`, one for each `j' ≤ u₁`
in `anc(u₁)` for which there is a key `k`, and only those with `p_i ≤ (j', k)` are read. There are at most as many as the tree is high (`STree.anc_length`). -/
theorem static_reading {R : Rec} (hR : ∀ i < r, ∀ u ∈ V P piv T, p i ≤ u → R.read piv i u = ch P (p i) u) {i : ℕ} (hi : i < r) (u : Pt) (hu : T.Mem u.1) (hp : p i ≤ u) :
    (T.anc u.1).length ≤ T.height ∧
    IsGreatest {v | ∃ j' ∈ T.anc u.1, j' ≤ u.1 ∧ ∃ k, IsGreatest {k | (j', k) ∈ V P piv T ∧ k ≤ u.2} k ∧ p i ≤ (j', k) ∧ R.read piv i (j', k) = v} (ch P (p i) u) := by
  have hg := (lem_grid D.points D.search D.even D.odd (fun a ha b hb hab => by
    obtain ⟨j, hj, rfl⟩ := (D.mem_piv a).1 ha
    obtain ⟨j', hj', rfl⟩ := (D.mem_piv b).1 hb
    rw [D.anti hj hj' hab]) D.pos (p i) ((D.mem_piv _).2 ⟨i, hi, rfl⟩)).2 u hp hu
  refine ⟨STree.anc_length _ _, ?_, ?_⟩
  · obtain ⟨j', h1, h2, k, h3, h4⟩ := hg.1
    have h5 : p i ≤ (j', k) := by
      by_contra h5
      rw [sig_eq hp] at h4
      unfold sig at h4
      rw [ite_eq_right h5] at h4
      exact absurd h4.symm WithBot.coe_ne_bot
    refine ⟨j', h1, h2, k, h3, h5, ?_⟩
    rw [sig_eq hp, sig_eq h5, WithBot.coe_inj] at h4
    rw [hR i hi _ h3.1.1 h5, h4]
  · rintro v ⟨j', h1, h2, k, h3, h5, rfl⟩
    rw [hR i hi _ h3.1.1 h5]
    exact ch_mono P h5 (show j' ≤ u.1 ∧ k ≤ u.2 from ⟨h2, h3.1.2⟩)

end Setup

/-- "We take a balanced binary search tree over all possible positions": for the `n` positions `lo, …, lo+n-1` there is one of height `≤ ⌈log₂(n+1)⌉`. -/
theorem exists_balanced : ∀ (n : ℕ) (lo : ℤ), ∃ T : STree, T.IsSearch ∧ (∀ j, T.Mem j ↔ lo ≤ j ∧ j < lo + n) ∧ T.height ≤ Nat.clog 2 (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact ⟨.nil, trivial, fun j => by simp only [STree.Mem, false_iff]; push_cast; omega, Nat.zero_le _⟩
    · obtain ⟨l, l1, l2, l3⟩ := ih (n / 2) (by omega) lo
      obtain ⟨t, t1, t2, t3⟩ := ih (n - 1 - n / 2) (by omega) (lo + (n / 2 : ℕ) + 1)
      refine ⟨.node l (lo + (n / 2 : ℕ)) t, ⟨fun j hj => ((l2 j).1 hj).2, fun j hj => by have := ((t2 j).1 hj).1; omega, l1, t1⟩, fun j => ?_, ?_⟩
      · simp only [STree.Mem, l2, t2]; omega
      · have e : Nat.clog 2 (n + 1) = Nat.clog 2 (n / 2 + 1) + 1 := by
          rw [Nat.clog_of_two_le (by norm_num) (by omega), show (n + 1 + 2 - 1) / 2 = n / 2 + 1 by omega]
        have := Nat.clog_mono_right 2 (show n - 1 - n / 2 + 1 ≤ n / 2 + 1 by omega)
        simp only [STree.height]; omega

/-- `W(u)` and `Σ(u)` can always be chosen. -/
theorem exists_setup (h1 : PointSet P) (h2 : T.IsSearch) (h3 : ∀ c ∈ P, Even c.1 ∧ Even c.2) (h4 : ∀ c ∈ piv, Odd c.1 ∧ Odd c.2)
    (h5 : ∀ u, IsTerminal P piv u → T.Mem u.1) (h6 : ∀ u, u ∈ piv ↔ ∃ i < r, p i = u)
    (h7 : ∀ i i', i < i' → i' < r → (p i').1 < (p i).1 ∧ (p i).2 < (p i').2) : ∃ We So, Setup P piv T r p We So :=
  ⟨fun u => (exists_west P piv T u).choose, fun u => (exists_south P piv T u).choose, h1, h2, h3, h4, h5, h6, h7,
    fun u => (exists_west P piv T u).choose_spec, fun u => (exists_south P piv T u).choose_spec⟩

/-- The setting is possible: one point `(2,2)`, two pivots `(3,1)` and `(1,3)`, and a search tree over the positions `1, 2, 3`. -/
example : ∃ We So, Setup {(2, 2)} {(3, 1), (1, 3)} (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2
    (fun i => if i = 0 then (3, 1) else (1, 3)) We So := by
  refine exists_setup ⟨by simp, by simp⟩ ?_ (by simp) (by simp; decide) ?_ (fun u => ?_) fun i i' h h' => ?_
  · simp only [STree.IsSearch, STree.Mem, false_or, or_false, false_implies, implies_true, and_true]
    exact ⟨fun j h => by omega, fun j h => by omega⟩
  · rintro u (h | h | ⟨c, hc, h⟩)
    · rcases Finset.mem_insert.1 h with rfl | h
      · simp [STree.Mem]
      · rw [Finset.mem_singleton.1 h]; simp [STree.Mem]
    · rw [Finset.mem_singleton.1 h]; simp [STree.Mem]
    · rw [Finset.mem_singleton.1 hc] at h; rw [h]; simp [STree.Mem]
  · constructor
    · intro h
      rcases Finset.mem_insert.1 h with rfl | h
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by rw [Finset.mem_singleton.1 h]; simp⟩
    · rintro ⟨i, hi, rfl⟩
      split_ifs <;> simp
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by omega
    simp

end RangeLIS.PaperText
