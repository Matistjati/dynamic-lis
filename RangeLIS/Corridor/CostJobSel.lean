module

public import RangeLIS.Corridor.CostJobBase
public import RangeLIS.Corridor.ValJobSel

/-!
# The steps of the tree over the runs of a weighted box, and of the change of weights

`σ` bounds a question to the selector (`Cheap`), `H` the depth of the tree over the runs. `mkSel_cost`: a tree over `m + 1` runs has `m`
switches, each found by one binary search over starts. `best_cost`: a visit enters only nodes that contain an end of the interval, and
every node passes each end to at most one child (as `swVisit_cost`). `convGo_cost`: two searches for every run of the request, one for
every run of the answer.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace W1

/-- Every question to the selector costs at most `σ`. -/
def Cheap (S : Split) (σ : ℕ) : Prop := ∀ x y lo hi, (splitBest S x y lo hi).cost ≤ σ

/-- The levels below the root. -/
def selDepth : Sel → ℕ
  | .one _ => 0
  | .two _ _ _ a b => max (selDepth a) (selDepth b) + 1

theorem pick_cost : ∀ (t : Sel) (i : ℕ), (t.pick i).cost ≤ selDepth t + 1
  | .one _, _ => by simp [Sel.pick, selDepth]
  | .two cut lo hi a b, i => by
    have h1 := pick_cost a i
    have h2 := pick_cost b i
    simp only [Sel.pick, cost_bind, cost_tick, cost_ite, selDepth]
    split_ifs <;> omega

variable {S : Split} {σ H n : ℕ}

theorem runBest_cost (hS : Cheap S σ) (y i : ℕ) (r : Run) (lo hi : ℕ) : (runBest S y i r lo hi).cost ≤ σ + 1 := by
  have := hS i y (max lo r.lo) (min hi r.hi)
  simp only [runBest, cost_bind, cost_tick, cost_pure]
  omega

theorem selBeats_cost (hS : Cheap S σ) {a b : Sel} (ha : selDepth a ≤ H) (hb : selDepth b ≤ H) (y i : ℕ) :
    (selBeats S y a b i).cost ≤ 2 * σ + 2 * H + 5 := by
  have h1 := pick_cost a i
  have h2 := pick_cost b i
  have h3 := runBest_cost hS y i (a.pick i).val (a.pick i).val.lo (a.pick i).val.hi
  have h4 := runBest_cost hS y i (b.pick i).val (b.pick i).val.lo (b.pick i).val.hi
  simp only [selBeats, cost_bind, cost_tick, cost_pure]
  omega

theorem mkSel_cost (hS : Cheap S σ) (y : ℕ) : ∀ (f : ℕ) (rs : List Run) (m : ℕ), f ≤ H → rs.length = m + 1 → m + 1 ≤ 2 ^ f →
    (∀ r ∈ rs, r.hi ≤ n) →
    (mkSel S y (f + 1) rs).cost ≤ m * (lg n * (2 * σ + 2 * H + 6) + 7) + 2 * (m + 1) * f + 1 ∧
      selDepth (mkSel S y (f + 1) rs).val ≤ f ∧ (mkSel S y (f + 1) rs).val.hi ≤ n := by
  intro f
  induction f with
  | zero =>
    intro rs m _ h1 h2 h3
    match rs, h1, h3 with
    | [r], _, h3 => exact ⟨by simp [mkSel], le_rfl, h3 r List.mem_cons_self⟩
    | r :: s :: l, h1, _ => simp only [List.length_cons, pow_zero] at h1 h2; omega
  | succ f ih =>
    intro rs m hf h1 h2 h3
    match rs, h1, h3 with
    | [r], _, h3 => exact ⟨by simp [mkSel], Nat.zero_le _, h3 r List.mem_cons_self⟩
    | r :: s :: l, h1, h3 =>
      rw [pow_succ] at h2
      generalize hrs : r :: s :: l = rs at h1 h3
      have hm : 1 ≤ m := by rw [← hrs] at h1; simp only [List.length_cons] at h1; omega
      obtain ⟨p, hp⟩ : ∃ p, (m + 1) / 2 = p + 1 := ⟨(m + 1) / 2 - 1, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, m + 1 - (m + 1) / 2 = q + 1 := ⟨m - (m + 1) / 2, by omega⟩
      obtain ⟨a1, a2, a3⟩ := ih (rs.take (p + 1)) p (by omega) (by rw [List.length_take]; omega) (by omega)
        fun c hc => h3 c (List.mem_of_mem_take hc)
      obtain ⟨b1, b2, b3⟩ := ih (rs.drop (p + 1)) q (by omega) (by rw [List.length_drop]; omega) (by omega)
        fun c hc => h3 c (List.mem_of_mem_drop hc)
      have hs := searchS_cost (P := selBeats S y (mkSel S y (f + 1) (rs.take (p + 1))).val (mkSel S y (f + 1) (rs.drop (p + 1))).val)
        (lo := 0) (hi := (mkSel S y (f + 1) (rs.take (p + 1))).val.hi + 1) (n := n) (by omega)
        fun i _ _ => selBeats_cost hS (a2.trans (by omega : f ≤ H)) (b2.trans (by omega : f ≤ H)) y i
      rw [← hrs, mkSel, hrs]
      simp only [cost_bind, cost_tick, cost_lenL, cost_takeL, cost_dropL, cost_pure, val_bind, val_lenL, val_takeL, val_dropL,
        val_pure, h1, hp]
      refine ⟨?_, by simp only [selDepth]; omega, b3⟩
      rw [show 2 * σ + 2 * H + 5 + 1 = 2 * σ + 2 * H + 6 by omega] at hs
      generalize lg n * (2 * σ + 2 * H + 6) = X at *
      have e : m * (X + 7) + 2 * (m + 1) * (f + 1) =
          p * (X + 7) + q * (X + 7) + (X + 7) + 2 * (p + 1) * f + 2 * (q + 1) * f + 2 * (m + 1) := by
        rw [show m = p + q + 1 by omega]; ring
      omega

/-! ### The visit -/

theorem borders_split' (s e : ℕ) {a m b : ℕ} (h1 : a ≤ m) (h2 : m < b) : borders s e a m + borders s e (m + 1) b ≤ borders s e a b := by
  unfold borders
  split_ifs <;> omega

theorem best_cost {δ : ℕ → ℤ} {R : List Run} {F : ℕ → ℕ → ℤ} {y y' : ℕ} (hS : Cheap S σ) (i lo hi : ℕ) : ∀ (t : Sel) (L U : ℕ),
    V1.SelOK δ R F y' t L U → selDepth t ≤ H →
    (t.best S y i lo hi).cost ≤ borders lo (hi + 1) L U * selDepth t * (H + σ + 4) + (H + σ + 3)
  | .one r, L, U, _, _ => by
    have := runBest_cost hS y i r lo hi
    simp only [Sel.best, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs <;> omega
  | .two cut l h' a b, L, U, h, hd => by
    obtain ⟨rfl, rfl, ⟨m, m1, m2, ha, hb⟩, -⟩ := h
    have h1 := pick_cost (.two cut l h' a b) i
    have h2 := runBest_cost hS y i ((Sel.two cut l h' a b).pick i).val lo hi
    simp only [Sel.best, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs with c1 c2
    · omega
    · omega
    · simp only [selDepth] at hd ⊢
      have a1 := best_cost (y := y) hS i lo hi a _ _ ha (by omega)
      have b1 := best_cost (y := y) hS i lo hi b _ _ hb (by omega)
      have hn : 1 ≤ borders lo (hi + 1) l h' := by unfold borders; split_ifs <;> omega
      have g1 : borders lo (hi + 1) l m * selDepth a * (H + σ + 4) ≤
          borders lo (hi + 1) l m * max (selDepth a) (selDepth b) * (H + σ + 4) := by gcongr; omega
      have g2 : borders lo (hi + 1) (m + 1) h' * selDepth b * (H + σ + 4) ≤
          borders lo (hi + 1) (m + 1) h' * max (selDepth a) (selDepth b) * (H + σ + 4) := by gcongr; omega
      have := descend hn (borders_split' lo (hi + 1) m1 m2) (le_refl (max (selDepth a) (selDepth b) + 1))
        (a1.trans (Nat.add_le_add_right g1 _)) (b1.trans (Nat.add_le_add_right g2 _))
      omega

/-! ### The change of weights -/

theorem convVal_cost (hS : Cheap S σ) (y : ℕ) (h : Run) (i : ℕ) : (convVal S y h i).cost ≤ 2 * σ + 2 := by
  have h1 := runBest_cost hS y i h h.lo h.hi
  have h2 := hS i y i y
  simp only [convVal, cost_bind, cost_tick, cost_pure]
  omega

theorem convGo_cost (hS : Cheap S σ) (J : Job) (hd : selDepth J.sel ≤ H) (hx : J.box.x1 ≤ n) : ∀ (hs : List Run) (l : ℕ),
    (convGo S J hs l).cost ≤ hs.length * (lg n * (H + 2) + lg n * (σ + 1) + 7) +
      (convGo S J hs l).val.length * ((lg n + 1) * (2 * σ + 3) + 2) + 1
  | [], _ => by simp [convGo]
  | h :: hs, l => by
    simp only [convGo, cost_bind, cost_tick, cost_appendL, val_bind, val_appendL, List.length_append, List.length_cons]
    have s1 := searchS_cost (P := fun i => do let r ← J.sel.pick i; return decide (h.lo < r.lo)) (lo := l) (hi := J.box.x1 + 1)
      (n := n) (c := H + 1) (by omega) fun i _ _ => by
        have := pick_cost J.sel i
        simp only [cost_bind, cost_pure]; omega
    have e1 := searchS_val_le (fun i => do let r ← J.sel.pick i; return decide (h.lo < r.lo)) l (J.box.x1 + 1)
    generalize TreeAlg.searchS (fun i => do let r ← J.sel.pick i; return decide (h.lo < r.lo)) l (J.box.x1 + 1) = e at s1 e1 ⊢
    have s2 := searchS_cost (P := fun i => do let f ← splitBest S i J.y i J.y; return decide (h.lo ≤ f.2)) (lo := l) (hi := e.val)
      (n := n) (c := σ) (by omega) fun i _ _ => by
        have := hS i J.y i J.y
        simp only [cost_bind, cost_pure]; omega
    have e2 := searchS_val_le (fun i => do let f ← splitBest S i J.y i J.y; return decide (h.lo ≤ f.2)) l e.val
    generalize TreeAlg.searchS (fun i => do let f ← splitBest S i J.y i J.y; return decide (h.lo ≤ f.2)) l e.val = m at s2 e2 ⊢
    have r1 := monoRuns_cost (n := n) (hi := m.val) (convVal_cost hS J.y h) (by omega) (m.val - l) l
    have r2 := monoRuns_cost (n := n) (hi := e.val) (convVal_cost hS J.y h) (by omega) (e.val - m.val) m.val
    have r3 := convGo_cost hS J hd hx hs e.val
    generalize monoRuns (convVal S J.y h) (m.val - l) l m.val = u at r1 ⊢
    generalize monoRuns (convVal S J.y h) (e.val - m.val) m.val e.val = v at r2 ⊢
    generalize convGo S J hs e.val = r at r3 ⊢
    rw [show 2 * σ + 2 + 1 = 2 * σ + 3 by omega] at r1 r2
    rw [show H + 1 + 1 = H + 2 by omega] at s1
    generalize (lg n + 1) * (2 * σ + 3) = Z at *
    generalize lg n * (H + 2) = X at *
    generalize lg n * (σ + 1) = Y at *
    have d1 : (hs.length + 1) * (X + Y + 7) = hs.length * (X + Y + 7) + (X + Y + 7) := by ring
    have d2 : (u.val.length + (v.val.length + r.val.length)) * (Z + 2) = u.val.length * (Z + 1) + u.val.length +
      (v.val.length * (Z + 1) + v.val.length) + r.val.length * (Z + 2) := by ring
    omega

end W1

end RangeLIS.Corridor.Alg
