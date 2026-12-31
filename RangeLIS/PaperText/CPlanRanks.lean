import RangeLIS.PaperText.CPlanLists

/-! # The plan of a copy, 3: ranks and layers

Section 8 of paper 1, "The build of a copy": "the ranks are computed point by point, in the order of the positions, in `Õ(m_W+1)` time [Fredman]". `rankL` is this pass: the tree holds the tails
(`O2.push` of the library is one step of patience sorting). Section 5 of paper 1: "In a window `W` of scale `D` the number `χ_q` selects the points of `P₀` with its rank. If there are more than
`m_W/D` of them, we drop them." `P_D` is "the power of two in `[800D,1600D)`". -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS.CubeOuter RangeLIS.SqrtAlg

variable {M Y N : ℕ}

/-- The points with their ranks, the last position first. `t`: the tails of the keys before. -/
def rankL : Ordnode ℤ → List (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ) → Steps (List ((ℕ × ℕ) × ℕ))
  | _, [], acc => do tick; return acc
  | t, p :: ps, acc => do
    tick
    let q ← rankS ((p.2 : ℤ) - 1) t
    let t' ← O2.push (p.2 : ℤ) t
    rankL t' ps ((p, q + 1) :: acc)

theorem rankL_spec : ∀ (ps pre : List (ℕ × ℕ)) (t : Ordnode ℤ) (acc : List ((ℕ × ℕ) × ℕ)), ByPos (pre ++ ps) → O2.Tails t (pre.map fun c => (c.2 : ℤ)) → pre.length + ps.length ≤ N →
    (rankL t ps acc).val = (ps.map fun p => (p, rank (pre ++ ps).toFinset p)).reverse ++ acc ∧ (rankL t ps acc).cost ≤ 27 * lg N * ps.length + 1 := by
  intro ps; induction ps with
  | nil => intro pre t acc _ _ _; simp [rankL]
  | cons p ps ih =>
    intro pre t acc h ht hN
    rw [List.length_cons] at hN
    have h0 := DynLIS.CubeBlock.K3.two_le_lg N
    obtain ⟨v, w⟩ := ih (pre ++ [p]) (O2.push (p.2 : ℤ) t).val ((p, (rankS ((p.2 : ℤ) - 1) t).val + 1) :: acc) (by simpa using h) (by simpa using ht.push (p.2 : ℤ))
      (by simp only [List.length_append, List.length_singleton]; omega)
    have c1 := ht.push_cost (N := N) (by simp only [List.length_map]; omega) (p.2 : ℤ)
    have c2 := ht.rank_cost (N := N) (by simp only [List.length_map]; omega) ((p.2 : ℤ) - 1)
    simp only [rankL, val_bind, cost_bind, cost_tick]
    constructor
    · rw [v, ht.rank, ← rank_lis h, List.append_assoc, List.singleton_append]; simp
    · rw [List.length_cons, Nat.mul_succ]; omega

/-- A power of two that is at least `x`, by doubling. -/
def powS (x : ℕ) : ℕ → ℕ → Steps ℕ
  | 0, p => do tick; return p
  | f+1, p => do
    tick
    if x ≤ p then return p else powS x f (2 * p)

theorem powS_spec (x : ℕ) : ∀ f i, i ≤ Nat.clog 2 x → Nat.clog 2 x ≤ i + f → (powS x f (2 ^ i)).val = 2 ^ Nat.clog 2 x ∧ (powS x f (2 ^ i)).cost ≤ Nat.clog 2 x - i + 1 := by
  intro f; induction f with
  | zero => intro i h1 h2; have : i = Nat.clog 2 x := by omega
            subst this; simp [powS]
  | succ f ih =>
    intro i h1 h2
    simp only [powS, val_bind, cost_bind, cost_tick]
    split_ifs with h
    · have : i = Nat.clog 2 x := le_antisymm h1 (Nat.clog_le_of_le_pow h)
      subst this; simp
    · have h3 : i < Nat.clog 2 x := by
        by_contra h4; exact h ((Nat.le_pow_clog (by norm_num) x).trans (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h4)))
      obtain ⟨a, b⟩ := ih (i+1) h3 (by omega)
      rw [← pow_succ']; exact ⟨a, by omega⟩

theorem PD_double {D : ℕ} (hD : 1 ≤ D) : PD (2 * D) = 2 * PD D := by
  unfold PD
  rw [show 800 * (2 * D) = 2 * (800 * D) by ring, ← pow_succ']; congr 1
  have h1 : 2 ^ Nat.clog 2 (800 * D) ≥ 800 * D := Nat.le_pow_clog (by norm_num) _
  apply le_antisymm
  · refine Nat.clog_le_of_le_pow ?_; rw [pow_succ']; omega
  · have h2 : 2 * (800 * D) ≤ 2 ^ Nat.clog 2 (2 * (800 * D)) := Nat.le_pow_clog (by norm_num) _
    rcases e : Nat.clog 2 (2 * (800 * D)) with _ | k
    · rw [e] at h2; omega
    · rw [e, pow_succ'] at h2; exact Nat.succ_le_succ (Nat.clog_le_of_le_pow (by omega))

/-- One layer: the points of rank `1 + (x mod P_D)`, by increasing key; none if there are more than `m/D`. -/
def pickL (D pd m : ℕ) (rs : List ((ℕ × ℕ) × ℕ)) (x : ℕ) : Steps (List (ℕ × ℕ)) := do
  let R ← filterL (fun e => decide (e.2 = 1 + x % pd)) rs
  let r ← lenL R
  if m < r * D then return [] else mapL Prod.fst R

/-- **The layer of the text.** Its pivots come by increasing key and decreasing position, and there are at most `m_W/D`. -/
theorem pickL_spec {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) {W : ℕ × ℕ} {L : List (ℕ × ℕ)} (hL : ByPos L) (e : L.toFinset = inWin P W) (D x : ℕ) :
    let rs := (L.map fun p => (p, rank L.toFinset p)).reverse
    let R := (pickL D (PD D) L.length rs x).val
    R.toFinset = layer P W D x ∧ R.Pairwise (fun a b => a.2 < b.2 ∧ b.1 < a.1) ∧ R.length * D ≤ #(inWin P W) ∧ (pickL D (PD D) L.length rs x).cost ≤ 3 * L.length + 3 := by
  classical
  intro rs R
  have hP' : IsPts M Y (inWin P W) := hP.mono (filter_subset _ _)
  have hn : L.length = #(inWin P W) := by rw [← e, List.toFinset_card_of_nodup hL.nodup]
  let R1 := rs.filter fun e => decide (e.2 = 1 + x % PD D)
  have m1 : ∀ p r, (p, r) ∈ R1 ↔ p ∈ inWin P W ∧ rank (inWin P W) p = r ∧ r = 1 + x % PD D := fun p r => by
    simp only [R1, rs, List.mem_filter, List.mem_reverse, List.mem_map, decide_eq_true_eq, Prod.mk.injEq, e]
    constructor
    · rintro ⟨⟨a, ha, rfl, rfl⟩, h2⟩; exact ⟨by rw [← e]; exact List.mem_toFinset.2 ha, rfl, h2⟩
    · rintro ⟨h1, rfl, h2⟩; exact ⟨⟨p, List.mem_toFinset.1 (by rw [e]; exact h1), rfl, rfl⟩, h2⟩
  have m2 : ∀ p, p ∈ R1.map Prod.fst ↔ p ∈ ranked P W D x := fun p => by
    unfold ranked; rw [mem_filter, List.mem_map]
    constructor
    · rintro ⟨⟨a, r⟩, ha, rfl⟩; obtain ⟨h1, h2, h3⟩ := (m1 a r).1 ha; exact ⟨h1, h2.trans h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨(p, _), (m1 p _).2 ⟨h1, rfl, h2⟩, rfl⟩
  have m3 : (R1.map Prod.fst).Pairwise fun a b => b.1 < a.1 := by
    refine List.pairwise_map.2 (List.Pairwise.filter _ ?_)
    exact List.pairwise_reverse.2 (List.pairwise_map.2 hL)
  have m4 : (R1.map Prod.fst).Pairwise fun a b => a.2 < b.2 ∧ b.1 < a.1 := by
    refine m3.imp_of_mem fun {a b} ha hb h => ⟨?_, h⟩
    obtain ⟨a1, a2⟩ := mem_filter.1 ((m2 a).1 ha); obtain ⟨b1, b2⟩ := mem_filter.1 ((m2 b).1 hb)
    rcases lt_trichotomy a.2 b.2 with h3 | h3 | h3
    · exact h3
    · rw [hP'.inj_key a a1 b b1 h3] at h; exact absurd h (lt_irrefl _)
    · have := rank_antichain hP' b1 a1 (b2.trans a2.symm) h3; omega
  have m5 : (R1.map Prod.fst).toFinset = ranked P W D x := by ext p; rw [List.mem_toFinset, m2]
  have m6 : R1.length = #(ranked P W D x) := by
    rw [← m5, List.toFinset_card_of_nodup (m4.imp fun h e => by subst e; exact lt_irrefl _ h.1), List.length_map]
  have m7 : R1.length ≤ L.length := (List.length_filter_le _ _).trans (by simp [rs])
  have hv : R = if L.length < R1.length * D then [] else R1.map Prod.fst := by
    change (pickL D (PD D) L.length rs x).val = _
    unfold pickL; simp only [val_bind, val_filterL, val_lenL]
    change (if L.length < R1.length * D then (pure [] : Steps (List (ℕ × ℕ))) else mapL Prod.fst R1).val = _
    by_cases h : L.length < R1.length * D
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  have hc : (pickL D (PD D) L.length rs x).cost ≤ 3 * L.length + 3 := by
    have e1 : rs.length = L.length := by simp [rs]
    unfold pickL; simp only [val_bind, cost_bind, cost_filterL, val_filterL, cost_lenL, val_lenL]
    change rs.length + 1 + (R1.length + 1 + (if L.length < R1.length * D then (pure [] : Steps (List (ℕ × ℕ))) else mapL Prod.fst R1).cost) ≤ _
    by_cases h : L.length < R1.length * D
    · rw [ite_eq_left h, cost_pure]; omega
    · rw [ite_eq_right h, cost_mapL]; omega
  refine ⟨?_, ?_, ?_, hc⟩
  · rw [hv]; unfold layer; rw [m6, hn]; split_ifs
    · rfl
    · exact m5
  · rw [hv]; split_ifs
    · exact List.Pairwise.nil
    · exact m4
  · rw [hv, ← hn]; split_ifs with h
    · simp
    · rw [List.length_map]; exact not_lt.1 h

end RangeLIS.PaperText.Cube
