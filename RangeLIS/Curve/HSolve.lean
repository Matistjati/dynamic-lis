import RangeLIS.Curve.HLevels

/-!
# Letter H, proofs 22: the whole procedure

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps

variable {ι σ : Type} [DecidableEq ι] {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {A v : ι → ℕ} {pr t L D miss : ℕ}

/-- The size of the whole input: requests, layers, flags and budgets. -/
def Group.sizeAll (G : Group ι) (F : ℕ) (A v : ι → ℕ) : ℕ := 1 + G.b.toNat + F + sumL G.vis fun c => 1 + A c + v c

/-- A limit for the price of one depth. -/
def depthK (t L D pr M : ℕ) : ℕ := 4500 * ((t + 1) ^ 2 * (L + 1) ^ 2 * (D + 1) * pr * M)

theorem levels_spec (h : G.Ok t) (hE : E.Good G I F pr) (hB : G.Budget A v) (hp : 1 ≤ pr) (hD : G.Dense D miss) {fuel : ℕ} (hfu : t * L < fuel) (hb : G.b < 2 ^ D)
    (hL : ∀ c ∈ G.vis, (G.box c).p1 - (G.box c).p0 + 2 ≤ 2 ^ L ∧ 100 * (D + 1) * (A c + 1) ≤ 2 ^ L) :
    ∀ (n d : ℕ) (Ns : List (Node ι σ)), d + n = D → Inv G I A d Ns →
    let r := levels E G.box G.j L G.dl G.dh fuel n Ns
    (∀ a ∈ r.val, G.Right D miss a ∧ ∃ N ∈ Ns, N.lo ≤ a.i ∧ a.i < N.hi) ∧ (∀ N ∈ Ns, ∀ i, N.lo ≤ i → i < N.hi → ∃ a ∈ r.val, a.i = i) ∧ r.val.length = sumL Ns Node.size ∧
    r.cost ≤ (n + 1) * (depthK t L D pr (G.sizeAll F A v) + 2 * G.sizeAll F A v)
  | 0, d, Ns, e, hI => by
    have n0 : Ns = [] := by
      rcases Ns with - | ⟨N, Ns⟩
      · rfl
      · exfalso
        have a := hI.size N List.mem_cons_self
        have g := (hI.ok N List.mem_cons_self).rng
        have e : d = D := by omega
        subst e
        have : (1 : ℤ) * 2 ^ d ≤ (N.hi - N.lo) * 2 ^ d := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        omega
    subst n0
    have : 1 ≤ G.sizeAll F A v := by unfold Group.sizeAll; omega
    simp only [levels, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    exact ⟨by simp, by simp, rfl, by omega⟩
  | n + 1, d, Ns, e, hI => by
    have m1 : 1 ≤ G.sizeAll F A v := by unfold Group.sizeAll; omega
    have pos : 1 ≤ (n + 1 + 1) * (depthK t L D pr (G.sizeAll F A v) + 2 * G.sizeAll F A v) := Nat.mul_pos (by omega) (by omega)
    unfold levels
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    split_ifs with k
    · rw [List.isEmpty_iff] at k
      subst k
      exact ⟨by simp, by simp, rfl, by omega⟩
    · obtain ⟨rs, r1, r2, r3⟩ := level_spec h hE hB hp hD (by omega : d ≤ D) hfu hI.ok hI.ord (hI.fuel h hB (by omega) hL)
      obtain ⟨a1, a2, a3, a4⟩ := levels_spec h hE hB hp hD hfu hb hL n (d + 1) _ (by omega) (hI.next h hB r1)
      simp only [val_appendL, cost_appendL, r2]
      have kc := kids_count r1
      refine ⟨fun a ha => ?_, fun N hN i i1 i2 => ?_, ?_, ?_⟩
      · rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨r, q1, rfl⟩ := List.mem_map.1 ha
          obtain ⟨N, n1, n2⟩ := forall_right r1 r q1
          have m := Node.mid_rng (hI.ok N n1)
          exact ⟨n2.right, N, n1, by rw [n2.i]; exact m.1, by rw [n2.i]; exact m.2⟩
        · obtain ⟨b1, K, b2, b3, b4⟩ := a1 a ha
          obtain ⟨N, n1, r, -, n2, n3⟩ := kids_mem r1 K b2
          have g := (n3.kids K n2).2.1
          exact ⟨b1, N, n1, by omega, by omega⟩
      · obtain ⟨r, q1, q2⟩ := forall_left r1 N hN
        rcases q2.cover i i1 i2 with rfl | ⟨K, k1, k2, k3⟩
        · exact ⟨r.1, List.mem_append_left _ (List.mem_map_of_mem q1), q2.i⟩
        · obtain ⟨a, b1, b2⟩ := a2 K (List.mem_flatten.2 ⟨r.2, List.mem_map_of_mem q1, k1⟩) i k2 k3
          exact ⟨a, List.mem_append_right _ b1, b2⟩
      · rw [List.length_append, List.length_map, a3]; exact kc
      · -- the cost of this depth
        obtain ⟨s1, s2⟩ := hI.mass h hB
        have rl : rs.length = Ns.length := r1.length_eq.symm
        set M := G.sizeAll F A v with hM
        have Me : M = 1 + G.b.toNat + (G.vis.length + F + sumL G.vis A + sumL G.vis v) := by
          rw [hM]; unfold Group.sizeAll; rw [sumL_add, sumL_add, sumL_const, Nat.mul_one]; omega
        have q : 1 + Ns.length + sumL Ns (Node.mass G) + F + sumL G.vis v ≤ 9 * ((t + 1) * (D + 1) * M) := by
          have c1 : 9 * (d + 1) * sumL G.vis A ≤ 9 * (D + 1) * sumL G.vis A := Nat.mul_le_mul_right _ (by omega)
          have c2 : 9 * ((t + 1) * (D + 1) * M) = 9 * (t * (D + 1) * M) + 9 * (D * M) + 9 * M := by ring
          have c3 : t * G.b.toNat ≤ t * (D + 1) * M := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) (by omega)
          have c4 : 9 * (D + 1) * sumL G.vis A = 9 * (D * sumL G.vis A) + 9 * sumL G.vis A := by ring
          have c5 : D * sumL G.vis A ≤ D * M := Nat.mul_le_mul_left _ (by omega)
          omega
        have w : (level E G.box G.j L G.dl G.dh fuel Ns).cost ≤ depthK t L D pr M := by
          refine r3.trans ?_
          refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q))).trans (le_of_eq ?_)
          unfold depthK; ring
        have e1 : (n + 1 + 1) * (depthK t L D pr M + 2 * M) = (n + 1) * (depthK t L D pr M + 2 * M) + depthK t L D pr M + 2 * M := by ring
        rw [List.length_map, e1]
        have a4' : (levels E G.box G.j L G.dl G.dh fuel n (rs.map Prod.snd).flatten).cost ≤ (n + 1) * (depthK t L D pr M + 2 * M) := a4
        omega

/-- The first block. -/
theorem inv_start (h : G.Ok t) (b0 : 0 < G.b) : Inv G I A 0 [(⟨0, G.b, G.d, G.e, (G.vis.filter fun c => (G.box c).p0 ≤ (G.box c).p1).map fun c => ⟨c, none, none, none⟩⟩ : Node ι σ)] where
  ok N hN := by
    rw [List.mem_singleton] at hN
    subst hN
    refine ⟨⟨le_rfl, b0, le_rfl⟩, ⟨le_rfl, le_rfl⟩, fun i x _ _ hx => hx.1.1, fun Y hY => ?_, ?_, [], le_rfl, by simp, fun i x c _ _ _ hc _ hp _ => ?_⟩
    · obtain ⟨c, c1, rfl⟩ := List.mem_map.1 hY
      obtain ⟨c2, c3⟩ := List.mem_filter.1 c1
      have r := h.range c c2
      exact ⟨c2, of_decide_eq_true c3, by show max 0 (G.box c).a < min G.b (G.box c).e; omega, fun m hm => (by cases hm), fun m hm => (by cases hm), trivial⟩
    · rw [List.map_map]
      have : ∀ l : List ι, l.map (Lay.c ∘ fun c => (⟨c, none, none, none⟩ : Lay ι σ)) = l := fun l => List.map_id l
      rw [this]
      exact h.nodup.filter _
    · exact ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hc, decide_eq_true hp⟩), rfl⟩
  ord := List.pairwise_singleton _ _
  pot c hc := by
    rw [sumL_cons, sumL_nil]
    unfold sumC
    rw [sumL_map, sumL_congr (g := fun _ => 0) fun c' _ => ?_, sumL_const]
    · simp
    · show (if c' = c then potOf G c' none none (none : Option (Kept σ)) else 0) = 0
      split_ifs <;> rfl
  size N hN := by rw [List.mem_singleton] at hN; subst hN; show (G.b - 0) * 2 ^ 0 ≤ G.b; omega
  tot := by rw [sumL_cons, sumL_nil]; show (G.b - 0).toNat + 0 ≤ _; omega

theorem solve_spec (h : G.Ok t) (hE : E.Good G I F pr) (hB : G.Budget A v) (hp : 1 ≤ pr) (hD : G.Dense D miss) (hb : G.b < 2 ^ D)
    (hL : ∀ c ∈ G.vis, (G.box c).p1 - (G.box c).p0 + 2 ≤ 2 ^ L ∧ 100 * (D + 1) * (A c + 1) ≤ 2 ^ L) :
    let r := solve E G.box G.j L G.dl G.dh G.d G.e G.b G.vis D (t * (L + 2) + 1)
    (∀ a ∈ r.val, 0 ≤ a.i ∧ a.i < G.b ∧ G.Right D miss a) ∧ (∀ i, 0 ≤ i → i < G.b → ∃ a ∈ r.val, a.i = i) ∧ (r.val.length : ℤ) = max 0 G.b ∧
    r.cost ≤ 20000 * pr * (t + 1) ^ 3 * (L + 1) ^ 3 * (D + 1) ^ 3 * G.sizeAll F A v := by
  have fu : t * L < t * (L + 2) + 1 := by have : t * (L + 2) = t * L + 2 * t := by ring
                                          omega
  set M := G.sizeAll F A v with hM
  have Me : M = 1 + G.b.toNat + (G.vis.length + F + sumL G.vis A + sumL G.vis v) := by
    rw [hM]; unfold Group.sizeAll; rw [sumL_add, sumL_add, sumL_const, Nat.mul_one]; omega
  have big : (D + 1) * (depthK t L D pr M + 2 * M) + 2 * M ≤ 20000 * pr * (t + 1) ^ 3 * (L + 1) ^ 3 * (D + 1) ^ 3 * M := by
    have g : ∀ x : ℕ, x ≤ pr * (t + 1) ^ 3 * (L + 1) ^ 3 * (D + 1) ^ 3 → x * M ≤ pr * (t + 1) ^ 3 * (L + 1) ^ 3 * (D + 1) ^ 3 * M := fun x hx => Nat.mul_le_mul_right _ hx
    have one : ∀ x : ℕ, 1 ≤ x + 1 := fun x => by omega
    have p3 : ∀ x k : ℕ, k ≤ 3 → (x + 1) ^ k ≤ (x + 1) ^ 3 := fun x k hk => Nat.pow_le_pow_right (one x) hk
    have g1 := g ((D + 1) * ((t + 1) ^ 2 * (L + 1) ^ 2 * (D + 1) * pr)) (by
      calc (D + 1) * ((t + 1) ^ 2 * (L + 1) ^ 2 * (D + 1) * pr) = pr * (t + 1) ^ 2 * (L + 1) ^ 2 * (D + 1) ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (p3 t 2 (by omega))) (p3 L 2 (by omega))) (p3 D 2 (by omega)))
    have g2 := g (D + 1) (by
      calc D + 1 = 1 * (0 + 1) ^ 0 * (0 + 1) ^ 0 * (D + 1) ^ 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by simpa using Nat.one_le_pow 3 _ (one t))) (by simpa using Nat.one_le_pow 3 _ (one L))) (p3 D 1 (by omega)))
    have g3 : M ≤ (D + 1) * M := Nat.le_mul_of_pos_left _ (by omega)
    set Z := pr * (t + 1) ^ 3 * (L + 1) ^ 3 * (D + 1) ^ 3 * M with hZ
    have e1 : (D + 1) * (depthK t L D pr M + 2 * M) = 4500 * ((D + 1) * ((t + 1) ^ 2 * (L + 1) ^ 2 * (D + 1) * pr) * M) + 2 * ((D + 1) * M) := by unfold depthK; ring
    have e2 : 20000 * pr * (t + 1) ^ 3 * (L + 1) ^ 3 * (D + 1) ^ 3 * M = 20000 * Z := by rw [hZ]; ring
    rw [e1, e2]
    omega
  have fl : (G.vis.filter fun c => (G.box c).p0 ≤ (G.box c).p1).length ≤ G.vis.length := List.length_filter_le _ _
  unfold solve
  simp only [val_bind, cost_bind, val_filterL, cost_filterL, val_mapL, cost_mapL, val_ite, cost_ite, val_pure, cost_pure]
  by_cases b0 : 0 < G.b
  · rw [if_pos b0, if_pos b0]
    obtain ⟨a1, a2, a3, a4⟩ := levels_spec h hE hB hp hD fu hb hL D 0 _ (by omega) (inv_start (I := I) (A := A) h b0)
    refine ⟨fun a ha => ?_, fun i i1 i2 => a2 _ (List.mem_singleton_self _) i i1 i2, ?_, ?_⟩
    · obtain ⟨b1, N, b2, b3, b4⟩ := a1 a ha
      rw [List.mem_singleton] at b2
      subst b2
      exact ⟨b3, b4, b1⟩
    · rw [a3, sumL_cons, sumL_nil]; show (((G.b - 0).toNat + 0 : ℕ) : ℤ) = _; omega
    · rw [← hM] at a4
      have : 1 ≤ G.b.toNat := by omega
      omega
  · rw [if_neg b0, if_neg b0]
    exact ⟨by simp, fun i i1 i2 => absurd (lt_of_le_of_lt i1 i2) b0, by simp; omega, by
      have : M ≤ (D + 1) * (depthK t L D pr M + 2 * M) := by
        have : 1 * M ≤ (D + 1) * (depthK t L D pr M + 2 * M) := Nat.mul_le_mul (by omega) (by omega)
        omega
      omega⟩

end RangeLIS.Curve.High
