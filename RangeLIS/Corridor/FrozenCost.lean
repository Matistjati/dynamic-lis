module

public import RangeLIS.Corridor.FrozenKer
public import RangeLIS.TreeAlgStoreBuild

/-!
# Corridors, static structures: the steps of the switch trees

For kernels that answer in at most `K` steps (`Asks`), trees of depth at most `H` and at most `N` candidates. `Lk K H N` bounds the
steps of making one node (`swLink_cost`): a binary search over the starts, with two descents and four kernel questions per
test. `swBuild` makes `b − a` nodes. `swRepair` and `swVisit` enter only nodes that contain a border; every node passes each
border to at most one child (`borders_split`), so each border costs one node per level.
-/

@[expose] public section

namespace RangeLIS.Corridor

open Steps SqrtAlg

/-- Every question to the kernel costs at most `K` steps. -/
def Asks (A : Ker) (K : ℕ) : Prop := ∀ x z, (kerAt A x z).cost ≤ K

/-- The number of levels below the root. -/
def depth : SwTree → ℕ
  | .leaf => 0
  | .node _ l r => max (depth l) (depth r) + 1

theorem swArg_cost : ∀ (t : SwTree) (a b i : ℕ), (swArg t a b i).cost ≤ depth t + 1
  | .leaf, _, _, _ => by simp [swArg, depth]
  | .node cut l r, a, b, i => by
    have h1 := swArg_cost l a ((a + b) / 2) i
    have h2 := swArg_cost r ((a + b) / 2 + 1) b i
    simp only [swArg, cost_bind, cost_tick, cost_ite, depth]
    split_ifs <;> omega

section

variable {cs : Array ℕ} {A B : Ker} {K H N : ℕ}

theorem swScore_cost (hA : Asks A K) (hB : Asks B K) (i k j : ℕ) : (swScore cs A B i k j).cost ≤ 2 * K + 1 := by
  have h1 := hA (cs.getD i 0) (cs.getD k 0)
  have h2 := hB (cs.getD k 0) (cs.getD j 0)
  simp only [swScore, cost_bind, cost_tick, cost_pure]
  omega

theorem swBeats_cost (hA : Asks A K) (hB : Asks B K) {l r : SwTree} (hl : depth l ≤ H) (hr : depth r ≤ H)
    (a m b j i : ℕ) : (swBeats cs A B l r a m b j i).cost ≤ 4 * K + 2 * H + 5 := by
  have h1 := swArg_cost l a m i
  have h2 := swArg_cost r (m + 1) b i
  have h3 := swScore_cost (cs := cs) hA hB i (swArg l a m i).val j
  have h4 := swScore_cost (cs := cs) hA hB i (swArg r (m + 1) b i).val j
  simp only [swBeats, cost_bind, cost_tick, cost_pure]
  omega

/-- The steps of making one node. -/
def Lk (K H N : ℕ) : ℕ := (Nat.log 2 N + 1) * (4 * K + 2 * H + 6) + 2

theorem swLink_cost (hA : Asks A K) (hB : Asks B K) {l r : SwTree} (hl : depth l ≤ H) (hr : depth r ≤ H) {a : ℕ}
    (ha : a + 1 ≤ N) (b j : ℕ) : (swLink cs A B l r a b j).cost ≤ Lk K H N := by
  have h : (TreeAlg.searchS (swBeats cs A B l r a ((a + b) / 2) b j) 0 (a + 1)).cost ≤
      (Nat.log 2 N + 1) * (4 * K + 2 * H + 6) + 1 :=
    (TreeAlg.searchS_spec (swBeats cs A B l r a ((a + b) / 2) b j) 0 (a + 1) (4 * K + 2 * H + 5) N
      (fun i _ _ => swBeats_cost hA hB hl hr a _ b j i) (by omega)).2
  simp only [swLink, cost_bind, cost_tick, cost_pure]
  unfold Lk
  omega

theorem swLink_depth (l r : SwTree) (a b j : ℕ) :
    depth (swLink cs A B l r a b j).val = max (depth l) (depth r) + 1 := rfl

theorem swBuild_cost (hA : Asks A K) (hB : Asks B K) (j : ℕ) : ∀ (h a b : ℕ), b - a < 2 ^ h → h ≤ H → a ≤ b → b < N →
    (swBuild cs A B j a b).cost ≤ (b - a) * (Lk K H N + 2) + 1 ∧ depth (swBuild cs A B j a b).val ≤ h := by
  intro h
  induction h with
  | zero =>
    intro a b h1 _ h2 _
    rw [pow_zero] at h1
    rw [swBuild]
    simp only [show ¬ a < b by omega, ↓reduceIte, cost_bind, cost_tick, cost_pure, val_bind, val_pure, depth]
    omega
  | succ h ih =>
    intro a b h1 hH h2 h3
    rw [pow_succ] at h1
    rw [swBuild]
    by_cases hab : a < b
    · obtain ⟨a1, a2⟩ := ih a ((a + b) / 2) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨b1, b2⟩ := ih ((a + b) / 2 + 1) b (by omega) (by omega) (by omega) h3
      have h4 := swLink_cost (cs := cs) hA hB (a2.trans (by omega : h ≤ H)) (b2.trans (by omega : h ≤ H))
        (show a + 1 ≤ N by omega) b j
      simp only [hab, ↓reduceIte, cost_bind, cost_tick, val_bind]
      constructor
      · obtain ⟨p, hp⟩ : ∃ p, (a + b) / 2 - a = p := ⟨_, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q, b - ((a + b) / 2 + 1) = q := ⟨_, rfl⟩
        rw [hp] at a1
        rw [hq] at b1
        rw [show b - a = p + q + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      · rw [swLink_depth]; omega
    · simp only [hab, ↓reduceIte, cost_bind, cost_tick, cost_pure, val_bind, val_pure, depth]
      omega

/-! ### Nodes with a border -/

/-- How many of the two borders `s`, `e` lie inside the node over `a, …, b`. -/
def borders (s e a b : ℕ) : ℕ := (if a < s ∧ s ≤ b then 1 else 0) + if a < e ∧ e ≤ b then 1 else 0

theorem borders_split (s e a b : ℕ) :
    borders s e a ((a + b) / 2) + borders s e ((a + b) / 2 + 1) b ≤ borders s e a b := by
  unfold borders
  split_ifs <;> omega

theorem borders_le (s e a b : ℕ) : borders s e a b ≤ 2 := by
  unfold borders
  split_ifs <;> omega

/-- The counting step of both descents: a node with a border, its two children, and `c` steps at the node. -/
theorem descend {n n₁ n₂ h h' D c c₁ c₂ : ℕ} (hn : 1 ≤ n) (hs : n₁ + n₂ ≤ n) (hh : h' + 1 ≤ h)
    (h1 : c₁ ≤ n₁ * h' * D + c) (h2 : c₂ ≤ n₂ * h' * D + c) : c₁ + c₂ + D ≤ n * h * D + 2 * c := by
  have e1 : (n₁ + n₂) * h' * D ≤ n * h' * D := by gcongr
  have e2 : n * (h' + 1) * D ≤ n * h * D := by gcongr
  have e3 : 1 * D ≤ n * D := by gcongr
  have e4 : (n₁ + n₂) * h' * D = n₁ * h' * D + n₂ * h' * D := by ring
  have e5 : n * (h' + 1) * D = n * h' * D + n * D := by ring
  omega

theorem swRepair_cost (hA : Asks A K) (hB : Asks B K) (j s e : ℕ) : ∀ (t : SwTree) (a b : ℕ), depth t ≤ H → b < N →
    (swRepair cs A B j s e t a b).cost ≤ borders s e a b * depth t * (Lk K H N + 2) + 1 ∧
      depth (swRepair cs A B j s e t a b).val = depth t
  | .leaf, a, b, _, _ => by simp [swRepair, depth]
  | .node cut l r, a, b, hd, hb => by
    simp only [depth] at hd
    simp only [swRepair, cost_bind, cost_tick, cost_ite, cost_pure, val_bind, val_ite, val_pure]
    split_ifs with hs
    · obtain ⟨a1, a2⟩ := swRepair_cost hA hB j s e l a ((a + b) / 2) (by omega) (by omega)
      obtain ⟨b1, b2⟩ := swRepair_cost hA hB j s e r ((a + b) / 2 + 1) b (by omega) hb
      have h4 := swLink_cost (cs := cs) hA hB (a2.le.trans (by omega : depth l ≤ H)) (b2.le.trans (by omega : depth r ≤ H))
        (show a + 1 ≤ N by omega) b j
      refine ⟨?_, by rw [swLink_depth, a2, b2]; rfl⟩
      have hn : 1 ≤ borders s e a b := by unfold borders; split_ifs <;> omega
      have g1 : borders s e a ((a + b) / 2) * depth l * (Lk K H N + 2) ≤
          borders s e a ((a + b) / 2) * max (depth l) (depth r) * (Lk K H N + 2) := by gcongr; omega
      have g2 : borders s e ((a + b) / 2 + 1) b * depth r * (Lk K H N + 2) ≤
          borders s e ((a + b) / 2 + 1) b * max (depth l) (depth r) * (Lk K H N + 2) := by gcongr; omega
      have := descend (c := 1) hn (borders_split s e a b) (le_refl (max (depth l) (depth r) + 1))
        (a1.trans (Nat.add_le_add_right g1 1)) (b1.trans (Nat.add_le_add_right g2 1))
      simp only [depth]
      omega
    · exact ⟨by omega, rfl⟩

end

end RangeLIS.Corridor
