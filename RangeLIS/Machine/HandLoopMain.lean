import RangeLIS.Machine.HandLoopSpace

/-!
# Memory of the loop: all turns

**`loop_space`**: the program `prog` on `(f, (s, zs))`, on the heap machine. If the function `f` works on its own as `Push` says, then during the whole loop at most `S + F + Z + 2 own` pairs are in use:
`S` for one turn, `F` for what `f` reaches, `Z` for the elements, `own` a constant. There is no term with the number of turns: old states are not kept.
**`loop_under`** is the same with any stack under it. **`starts`**: at the start of each turn the machine has its program, `(f, count, elements that remain, state)` and the old stack in its registers, and
nothing else can be reached (`Start.within`).

NOT said here: what `S` is for a real function `f`, and that the elements take little memory (`Z` is a hypothesis).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Loop

open RangeLIS.Machine.Under RangeLIS.Machine.Sim
open Final (Word Heap Within)
open Final.Word Shape

variable {M : Final.Machine} {h₀ : Heap} {cw fw k₀ : Word} {zs : List V} {Inv Mid : ℕ → Heap → Word → Prop} {cost T₁ T₂ : ℕ → ℕ} {S B : ℕ} {ds : List Word}

/-- At the start of a turn: the registers and the words of the caller reach the state (`S`), the function, the elements and the words of the caller (`B`), and a constant. -/
theorem Start.within {k c : ℕ} {h : Heap} {p a l w : Word} (s : Start h₀ fw zs Inv S B ds k c h p a l w) (hk₀ : k₀ ∈ ds) : Within h (p :: a :: k₀ :: ds) (S + B + own) := by
  have := ((s.others.append s.state).is s.val (by simp [turnArg, Shape.Of])).tree s.code
  exact (this.sub (es := p :: a :: k₀ :: ds) (by simp +contextual [hk₀]) le_rfl).within.mono (fun _ h => h) (by own_omega)

/-- **Every turn starts small**: from the start of the first turn the machine comes to the start of turn `k`, with the same stack `k₀`. -/
theorem starts (P : Push M h₀ cw fw zs Inv Mid cost T₁ T₂ S) (hc : Rep h₀ cw call) (hk₀ : k₀ ∈ ds) {h : Heap} {p a l w : Word} (s : Start h₀ fw zs Inv S B ds 0 0 h p a l w) :
    ∀ k ≤ zs.length, ∑ i ∈ Finset.range k, (cost i + 1) < 2 ^ M.L → ∃ t ≤ ∑ i ∈ Finset.range k, (T₁ i + T₂ i + 270), ∃ h' p' a' l' w',
      Lead M ds (S + B + own) t ⟨h, true, p, a, k₀⟩ ⟨h', true, p', a', k₀⟩ ∧ Start h₀ fw zs Inv S B ds k (∑ i ∈ Finset.range k, (cost i + 1)) h' p' a' l' w'
  | 0, _, _ => ⟨0, by simp, h, p, a, l, w, ⟨rfl, fun i hi u hu => by cases Nat.le_zero.1 hi; cases hu; exact (s.within hk₀).mono (by simp +contextual) le_rfl⟩, by simpa using s⟩
  | k + 1, hk, le => by
    rw [Finset.sum_range_succ] at le
    obtain ⟨t, b, h', p', a', l', w', L, s'⟩ := starts P hc hk₀ s k (by omega) (by omega)
    obtain ⟨t', b', h'', p'', a'', l'', w'', L', s''⟩ := turn_lead P hc hk₀ (show k < zs.length by omega) s' (by omega)
    refine ⟨t + t', by rw [Finset.sum_range_succ]; omega, h'', p'', a'', l'', w'', L.trans L', ?_⟩
    rw [show ∑ i ∈ Finset.range (k + 1), (cost i + 1) = ∑ i ∈ Finset.range k, (cost i + 1) + 1 + cost k by rw [Finset.sum_range_succ]; omega]
    exact s''

/-- From the start of turn `k` to the end, by induction on the number `j` of turns that remain. -/
theorem turns_lead (P : Push M h₀ cw fw zs Inv Mid cost T₁ T₂ S) (hc : Rep h₀ cw call) (hk₀ : k₀ ∈ ds) : ∀ (j k c : ℕ) {h : Heap} {p a l w : Word}, k + j = zs.length →
    Start h₀ fw zs Inv S B ds k c h p a l w → c + 1 + ∑ i ∈ Finset.range j, (cost (k + i) + 1) < 2 ^ M.L →
    ∃ t ≤ ∑ i ∈ Finset.range j, (T₁ (k + i) + T₂ (k + i) + 270) + 70, ∃ h' c' r w', Lead M ds (S + B + own) t ⟨h, true, p, a, k₀⟩ ⟨h', false, c', r, k₀⟩ ∧
      h'.at r = some (w', num (c + 1 + ∑ i ∈ Finset.range j, (cost (k + i) + 1) : ℕ)) ∧ Inv zs.length h' w'
  | 0, k, c, h, p, a, l, w, e, s, le => by
    obtain ⟨e₁, hp, ha, hl, rw₁, rb, iv⟩ := s
    obtain rfl : k = zs.length := e
    rw [List.drop_length] at hl
    obtain rfl : l = num 0 := hl
    have le' : c + 1 < 2 ^ M.L := by simpa using le
    obtain ⟨m, b, h', r, c', s₁, u, v, r1, rfl, rfl⟩ := last (M := M) le' h p a k₀ hp ha
    have x := steps_ext m s₁
    refine ⟨m, by simpa using b, h', c', r, u, ?_, by simpa using r1, P.inv_keeps _ h h' _ ((rw₁.keeps (by simp)).ext x) iv⟩
    have := ((rb.append rw₁).is ha (by simp [turnArg, Shape.Of])).tree hp
    refine ((this.sub (es := p :: a :: k₀ :: ds) (by simp +contextual [hk₀]) le_rfl).lead s₁).mono ?_
    own_omega
  | j + 1, k, c, h, p, a, l, w, e, s, le => by
    rw [Finset.sum_range_succ'] at le
    have shift : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range j, f (k + (i + 1)) = ∑ i ∈ Finset.range j, f (k + 1 + i) := fun f => Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i]
    rw [shift fun i => cost i + 1] at le
    simp only [Nat.add_zero] at le
    obtain ⟨t, b, h', p', a', l', w', L, s'⟩ := turn_lead P hc hk₀ (show k < zs.length by omega) s (by omega)
    obtain ⟨t', b', h'', c', r, w'', L', r1, iv⟩ := turns_lead P hc hk₀ j (k + 1) (c + 1 + cost k) (by omega) s' (by omega)
    refine ⟨t + t', ?_, h'', c', r, w'', L.trans L', ?_, iv⟩
    · rw [Finset.sum_range_succ', shift fun i => T₁ i + T₂ i + 270]
      simp only [Nat.add_zero]
      omega
    · rw [r1, Finset.sum_range_succ', shift fun i => cost i + 1]
      simp only [Nat.add_zero]
      congr 4
      omega

variable {h : Heap} {pw sw zw x y : Word} {F Z : ℕ}

/-- **The loop with a stack under it**: `k₀` is the stack, `ds` the words that the caller keeps, with at most `D` pairs. -/
theorem loop_under {D : ℕ} (P : Push M h cw fw zs Inv Mid cost T₁ T₂ S) (hp : Rep h pw prog) (hc : Rep h cw call) (hx : h.at x = some (fw, y)) (hy : h.at y = some (sw, zw))
    (hz : Rep h zw (codes zs)) (rf : Reaches h [fw] F) (rz : Reaches h [zw] Z) (rs : Reaches h [sw] S) (rd : Reaches h ds D) (hk₀ : k₀ ∈ ds) (iv : Inv 0 h sw)
    (le : zs.length + 1 + ∑ k ∈ Finset.range zs.length, cost k < 2 ^ M.L) :
    ∃ t ≤ ∑ k ∈ Finset.range zs.length, (T₁ k + T₂ k + 270) + 130, ∃ h' c' r w', Lead M ds (S + (F + Z + D) + own) t ⟨h, true, pw, x, k₀⟩ ⟨h', false, c', r, k₀⟩ ∧
      h'.at r = some (w', num (zs.length + 1 + ∑ k ∈ Finset.range zs.length, cost k : ℕ)) ∧ Inv zs.length h' w' := by
  have rb : Reaches h (fw :: zw :: ds) (F + Z + D) := ((rf.append rz).append rd).sub (by simp) le_rfl
  have hx' : Is h x (two (word fw) (two (word sw) (word zw))) := ⟨_, _, hx, rfl, _, _, hy, rfl, rfl⟩
  obtain ⟨m, b, h₁, p₁, a, k, s₁, hp₁, ha, rfl⟩ := first (M := M) (K := word k₀) h pw x k₀ hp hx' rfl
  have e := steps_ext m s₁
  have L₁ : Lead M ds (S + (F + Z + D) + own) m ⟨h, true, pw, x, k⟩ ⟨h₁, true, p₁, a, k⟩ := by
    have := ((rb.append rs).is hx' (by simp [Shape.Of])).tree hp
    refine ((this.sub (es := pw :: x :: k :: ds) (by simp +contextual [hk₀]) le_rfl).lead s₁).mono ?_
    own_omega
  have sum : ∑ i ∈ Finset.range zs.length, (cost (0 + i) + 1) = zs.length + ∑ k ∈ Finset.range zs.length, cost k := by
    simp only [Nat.zero_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  obtain ⟨t, b', h', c', r, w', L₂, r1, iv'⟩ := turns_lead P hc hk₀ zs.length 0 0 (Nat.zero_add _)
    ⟨e, hp₁, ha, (hz.mono e : Rep h₁ zw (codes (zs.drop 0))), rs.ext e, rb.ext e, P.inv_keeps 0 h h₁ sw ((rs.keeps (by simp)).ext e) iv⟩ (by rw [sum]; omega)
  refine ⟨m + t, ?_, h', c', r, w', L₁.trans L₂, ?_, iv'⟩
  · simp only [Nat.zero_add] at b'
    omega
  · rw [r1, sum]
    congr 4
    omega

/-- **The loop.** `T₁ k`, `T₂ k`: the steps of the two calls in turn `k`. -/
theorem loop_space (P : Push M h cw fw zs Inv Mid cost T₁ T₂ S) (hp : Rep h pw prog) (hc : Rep h cw call) (hx : h.at x = some (fw, y)) (hy : h.at y = some (sw, zw))
    (hz : Rep h zw (codes zs)) (rf : Reaches h [fw] F) (rz : Reaches h [zw] Z) (rs : Reaches h [sw] S) (iv : Inv 0 h sw)
    (le : zs.length + 1 + ∑ k ∈ Finset.range zs.length, cost k < 2 ^ M.L) :
    ∃ h' r w', Final.Runs M (S + F + Z + 2 * own) (∑ k ∈ Finset.range zs.length, (T₁ k + T₂ k + 270) + 130) h pw x h' r ∧ Ext h h' ∧
      h'.at r = some (w', num (zs.length + 1 + ∑ k ∈ Finset.range zs.length, cost k : ℕ)) ∧ Inv zs.length h' w' := by
  have rd : Reaches h [pw, num 0] (V.pairs prog) := by
    obtain ⟨G, h1, h2, h3⟩ := reaches_of (Rep.within prog pw hp) (by simpa using Keeps.of_ext hp (Ext.refl h))
    exact ⟨G, h1, h2, by simpa using ⟨h3 pw (by simp), InS.num 0⟩⟩
  obtain ⟨t, b, h', c', r, w', L, r1, iv'⟩ := loop_under P hp hc hx hy hz rf rz rs rd (k₀ := num 0) (by simp) iv le
  refine ⟨h', r, w', ⟨⟨c', 0, ?_⟩, fun i _ u hu => ?_⟩, steps_ext t L.1, r1, iv'⟩
  · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le b
    rw [e, steps_add, L.1]
    exact steps_stay d
  · have : Within u.heap (u.code :: u.val :: u.stack :: [pw, num 0]) (S + (F + Z + V.pairs prog) + own) := by
      obtain l | l := Nat.le_total i t
      · exact L.2 i l u hu
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
        rw [steps_add, L.1] at hu
        cases (steps_stay d).symm.trans hu
        exact L.2 t le_rfl _ L.1
    exact this.mono (by simp +contextual) (by own_omega)

end RangeLIS.Machine.Loop
