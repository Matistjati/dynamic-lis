import RangeLIS.PaperText.MStaticPass

set_option linter.style.longLine false

/-!
# Appendix C of paper 1, 4: "Recursion over the sources", the whole recursion, and "Reading" at an element of `V`

`top_right`: the invariant at the top. `recursion_right`: it holds in every node, and every node stores what the text says (`AllNodes`). `level_size`, `levels_le`, `recursion_time`: the
paragraph "Time". `ask_right`: the first part of "Reading".
-/

namespace RangeLIS.PaperText.Cube.Static

open RangeLIS.PaperText DynLIS WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K4 RangeLIS.Steps

variable {n : ℕ} {src : List Point} {Z : DirectLIS.Grid} {H : Plane src Z}

/-! ### The top -/

/-- What `link` makes for the element `u` satisfies the invariant for all sources. -/
theorem link_has (hb : Box n src Z) {pre ss : List Spot} {s : Spot} {q : Point} {dn : List Elt} (hL : arrayOf n src Z = pre ++ s :: ss) (hd : dn.map Prod.snd = pre) (hq : Prev pre q) :
    Has n H 0 src.length dn (q, s) (link (arrayOf n src Z).toArray pre.length q s).val := by
  have N := net H hb
  have hs : s ∈ arrayOf n src Z := by rw [hL]; simp
  obtain ⟨f0, f1, f2⟩ := first_references (arrayOf n src Z).toArray pre.length q s
  have look : ∀ v ∈ Grid n src Z, Lt2 v s.at → ∃ q', dn[(find (arrayOf n src Z).toArray v.1 v.2).val - 1]? = some q' ∧ q'.2.at = v := fun v hv hlt => by
    obtain ⟨s', s1, s2⟩ := (mem_grid H hb v).1 hv
    obtain ⟨q', hq'⟩ := lookup N hL hd s1 s2 hlt
    exact ⟨_, hq', s2⟩
  refine ⟨⟨pre, ss, hL, hq⟩, ?_, ?_, fun h0 i _ _ w w1 w2 => ?_, fun h0 i _ _ w w1 w2 => ?_, fun h0 i _ hi ho => ?_⟩
  · rcases N.kinds s hs with h | h | h
    · rw [f0 h]; simp [h]
    · rw [f1 h]; simp [h]
    · rw [f2 h]; simp [h]
  · rcases N.kinds s hs with h | h | h
    · rw [f0 h]; simp [h]
    · rw [f1 h]; simp [h]
    · rw [f2 h]; simp [h]
  · have hww : s.west ≠ -2 := fun h => (west_right H hb hs).2 h w w1
    obtain rfl := w1.eq ((west_right H hb hs).1 hww)
    obtain ⟨q', a, b⟩ := look _ w1.1 (.inl w1.2.2.1)
    rw [f0 h0]
    exact ⟨q', a, by change K4.dbl _ ≤ q'.2.at; rw [b]; exact w2, by change sc Z _ q'.2.at + 0 = _; rw [b, add_zero]⟩
  · have h1 : q.1 = s.pos := by
      by_contra h; exact (south_right H hb hL hq).2 h w w1
    obtain rfl := w1.eq ((south_right H hb hL hq).1 h1)
    obtain ⟨s', s1, s2, -⟩ := south_get N hL hq h1
    rw [← hd] at s1
    obtain ⟨q', hq'⟩ := get_of_snd s1
    have b : s'.at = w := s2.trans (Prod.ext h1.symm rfl)
    rw [f0 h0]
    rw [hd] at hq'
    exact ⟨_, hq', by change K4.dbl _ ≤ s'.at; rw [b]; exact w2, by change sc Z _ s'.at + 0 = _; rw [b, add_zero]⟩
  · rcases N.kinds s hs with h | h | h
    · exact absurd h h0
    · obtain ⟨p1, p2, p3⟩ := at_point H hb hs h hi ho
      obtain ⟨q', a, b⟩ := look _ p1 (.inl (by dsimp only [Spot.at]; omega))
      rw [f1 h]
      exact ⟨q', a, by change K4.dbl _ ≤ q'.2.at; rw [b]; exact p2, by change sc Z _ q'.2.at + 1 = _; rw [b]; exact p3.symm⟩
    · rw [f2 h]; exact (at_pivot H hb hs h hi ho).2.symm

theorem links_node (hb : Box n src Z) : ∀ (ss pre : List Spot) (dn : List Elt) (q : Point), arrayOf n src Z = pre ++ ss → dn.map Prod.snd = pre → Prev pre q →
    Node n H 0 src.length dn (trail q ss) (links (arrayOf n src Z).toArray pre.length q ss).val
  | [], _, _, _, _, _, _ => trivial
  | s :: ss, pre, dn, q, hL, hd, hq => by
    have ih := links_node hb ss (pre ++ [s]) (dn ++ [(q, s)]) s.at (by simp [hL]) (by simp [hd]) (.inr ⟨pre, s, rfl, rfl⟩)
    rw [List.length_append, List.length_singleton] at ih
    exact ⟨link_has hb hL hd hq, ih⟩

/-- "At the top `I` contains all sources, and `F = V`." -/
theorem top_right (hb : Box n src Z) : Node n H 0 src.length [] (trail (-2, -2) (arrayOf n src Z)) (links (arrayOf n src Z).toArray 0 (-2, -2) (arrayOf n src Z)).val :=
  links_node hb _ [] [] _ rfl rfl (.inl ⟨rfl, rfl⟩)

/-! ### All nodes -/

/-- "Let `i₀` be the middle source of `I`. … The node stores `s`, `e⁻` and `e⁺` in an array. Then the recursion goes on with `F⁻` and the sources of `I` before `i₀`, and with `F⁺` and those after
`i₀`, until there is no source left." The array is right (`K4.Done`) for the list `F` of the node. -/
def AllNodes (H : Plane src Z) : ℕ → ℕ → List Elt → Halves → Prop
  | a, b, _, .nil => ¬ a < b
  | a, b, F, .node m arr lo hi => a < b ∧ m = (a + b) / 2 ∧ arr.size = F.length ∧ Done (worldOf H) a m b F arr ∧
      AllNodes H a m (lefts (worldOf H) m F) lo ∧ AllNodes H (m + 1) b (rights (worldOf H) m F) hi

theorem pass_size (p : Point) : ∀ (es : List K4.Entry) (j nl nr : ℕ) (arr : Array Cell), (K4.pass p es j nl nr arr).val.2.2.size = arr.size
  | [], _, _, _, _ => rfl
  | e :: es, j, nl, nr, arr => by
    obtain ⟨h1, h2⟩ := one_step p e es j nl nr arr
    cases h : fromWest p arr e
    · rw [h2 h]; dsimp only; rw [pass_size p es]; simp
    · rw [h1 h]; dsimp only; rw [pass_size p es]; simp

theorem Node.length {a b : ℕ} : ∀ (vs : List Elt) (es : List K4.Entry) (dn : List Elt), Node n H a b dn vs es → es.length = vs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: vs, _ :: es, _, h => by rw [List.length_cons, List.length_cons, Node.length vs es _ h.2]

/-- **Every node of the recursion is right.** -/
theorem recursion_right (hb : Box n src Z) (P : Array Point) (hP : ∀ i, P.getD i (0, 0) = K4.dbl (srcAt src i)) : ∀ (k a b : ℕ) (F : List Elt) (es : List K4.Entry), b - a ≤ k → b ≤ src.length →
    Node n H a b [] F es → AllNodes H a b F (halve P a b es).val := by
  intro k
  induction k with
  | zero =>
    intro a b F es h _ _
    rw [halve]; simp only [show ¬ a < b by omega, ↓reduceDIte, val_bind, val_pure]; exact show ¬ a < b by omega
  | succ k ih =>
    intro a b F es h hbk hN
    rw [halve]
    by_cases hab : a < b
    · simp only [hab, ↓reduceDIte, val_bind, val_pure, val_lenL, val_replicateL, val_toArrayL, hP]
      have h3 : a ≤ (a + b) / 2 := by omega
      have h4 : (a + b) / 2 < b := by omega
      obtain ⟨p1, p2, p3⟩ := node_right hb h3 h4 hbk F es [] (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : Cell)).toArray hN
        (fun t u h => by simp at h) (by simp)
      simp only [lefts, rights, List.filter_nil, List.length_nil, List.nil_append] at p1 p2 p3
      refine ⟨hab, rfl, ?_, p3, ih _ _ _ _ (by omega) (by omega) p1, ih _ _ _ _ (by omega) hbk p2⟩
      rw [pass_size]; simpa using Node.length F es [] hN
    · simp only [hab, ↓reduceDIte, val_bind, val_pure]; exact hab

/-! ### Time -/

/-- The elements in all lists of the level `k` together. -/
def levelSize : Halves → ℕ → ℕ
  | .nil, _ => 0
  | .node _ arr _ _, 0 => arr.size
  | .node _ _ lo hi, k + 1 => levelSize lo k + levelSize hi k

def levels : Halves → ℕ
  | .nil => 0
  | .node _ _ lo hi => max (levels lo) (levels hi) + 1

def nodes : Halves → ℕ
  | .nil => 0
  | .node _ _ lo hi => nodes lo + nodes hi + 1

/-- "So the lists of one level have at most `|V|` elements together". -/
theorem level_size (H : Plane src Z) : ∀ (T : Halves) (a b : ℕ) (F : List Elt) (k : ℕ), AllNodes H a b F T → levelSize T k ≤ F.length
  | .nil, _, _, _, _, _ => Nat.zero_le _
  | .node _ _ _ _, _, _, _, 0, h => h.2.2.1.le
  | .node m _ lo hi, a, b, F, k + 1, ⟨_, _, _, _, h1, h2⟩ => by
    have a1 := level_size H lo _ _ _ k h1
    have a2 := level_size H hi _ _ _ k h2
    have a3 : (lefts (worldOf H) m F).length + (rights (worldOf H) m F).length = F.length := (List.length_eq_length_filter_add _).symm
    simp only [levelSize]; omega

/-- "The middle source is in neither half. So there are `r` nodes with sources on at most `⌊log₂ r⌋+1` levels." -/
theorem levels_le (H : Plane src Z) : ∀ (T : Halves) (a b : ℕ) (F : List Elt), AllNodes H a b F T → nodes T = b - a ∧ ∀ k, b - a < 2 ^ k → levels T ≤ k
  | .nil, a, b, _, h => ⟨by have : ¬ a < b := h; simp only [nodes]; omega, fun _ _ => Nat.zero_le _⟩
  | .node m _ lo hi, a, b, F, ⟨h0, h1, _, _, h2, h3⟩ => by
    obtain ⟨a1, a2⟩ := levels_le H lo _ _ _ h2
    obtain ⟨b1, b2⟩ := levels_le H hi _ _ _ h3
    refine ⟨by simp only [nodes]; omega, fun k hk => ?_⟩
    rcases k with _ | k
    · rw [pow_zero] at hk; omega
    · rw [pow_succ] at hk
      have := a2 k (by omega); have := b2 k (by omega)
      simp only [levels]; omega

/-- "and the recursion takes `O(|V| log(r+1) + r)` time". -/
theorem recursion_time (P : Array Point) (es : List K4.Entry) :
    (halve P 0 P.size es).cost ≤ 5 * (es.length * (Nat.log 2 P.size + 1)) + 5 * (2 * P.size + 1) := by
  simpa using halve_cost P (Nat.log 2 P.size + 1) 0 P.size es (by simpa using Nat.lt_pow_succ_log_self Nat.one_lt_two P.size)

/-! ### Reading at an element of `V` -/

/-- "In a node with the middle source `i₀` and with a reference `(v,λ)`, we are finished if `i = i₀`: then `σ_i(u) = s(v)+λ`. If `i ≠ i₀`, we continue the reference into the list for the half that
contains `i`, and go there. If we get to `∅`, then `σ_i(u) = λ`." The program adds the numbers on the way back. -/
theorem ask_text (m : ℕ) (arr : Array Cell) (lo hi : Halves) (i v : ℕ) :
    (i = m → (ask (.node m arr lo hi) i v).val = valAt arr (some v, 0)) ∧
    (i < m → (ask (.node m arr lo hi) i v).val = match (loAt arr (some v, 0)) with | (none, lam) => lam | (some w, lam) => (ask lo i w).val + lam) ∧
    (m < i → (ask (.node m arr lo hi) i v).val = match (hiAt arr (some v, 0)) with | (none, lam) => lam | (some w, lam) => (ask hi i w).val + lam) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [ask, valAt, h]
  · simp only [ask, loAt, val_bind, ite_eq_right h.ne, ite_eq_left h, add_zero]
    rcases (arr.getD v default).lo with ⟨_ | w, lam⟩ <;> simp
  · simp only [ask, hiAt, val_bind, ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), add_zero]
    rcases (arr.getD v default).hi with ⟨_ | w, lam⟩ <;> simp

/-- "Let first `u ∈ V` and `u ≥ p_i`. We begin at the top with the reference `(u,0)`." The result is right. -/
theorem ask_right (H : Plane src Z) : ∀ (T : Halves) (a b : ℕ) (F : List Elt), AllNodes H a b F T → ∀ i v u, a ≤ i → i < b → F[v]? = some u →
    K4.dbl (srcAt src i) ≤ u.2.at → (ask T i v).val = sc Z (srcAt src i) u.2.at
  | .nil, a, b, _, h, i, _, _, h1, h2, _, _ => by have : ¬ a < b := h; omega
  | .node m arr lo hi, a, b, F, ⟨_, _, _, h3, h4, h5⟩, i, v, u, h1, h2, hu, ho => by
    obtain ⟨c1, c2, c3⟩ := h3 v u hu
    obtain ⟨t1, t2, t3⟩ := ask_text m arr lo hi i v
    rcases lt_trichotomy i m with h | h | h
    · rw [t2 h]
      have hc := c2 i h1 h ho
      simp only [loAt, add_zero]
      rcases hr : (arr.getD v default).lo with ⟨_ | w, lam⟩
      · rw [hr] at hc; exact hc
      · rw [hr] at hc
        obtain ⟨u', q1, q2, q3⟩ := hc
        dsimp only
        rw [ask_right H lo _ _ _ h4 i w u' h1 h q1 q2]; exact q3
    · rw [t1 h]; subst h
      simp only [valAt, add_zero]; exact c1 ho
    · rw [t3 h]
      have hc := c3 i h h2 ho
      simp only [hiAt, add_zero]
      rcases hr : (arr.getD v default).hi with ⟨_ | w, lam⟩
      · rw [hr] at hc; exact hc
      · rw [hr] at hc
        obtain ⟨u', q1, q2, q3⟩ := hc
        dsimp only
        rw [ask_right H hi _ _ _ h5 i w u' h h2 q1 q2]; exact q3

/-- "This takes `O(log(r+1))` time." -/
theorem ask_time (P : Array Point) (es : List K4.Entry) (i v : ℕ) : (ask (halve P 0 P.size es).val i v).cost ≤ Nat.log 2 P.size + 2 :=
  ask_cost P (Nat.log 2 P.size + 1) 0 P.size es i v (by simpa using Nat.lt_pow_succ_log_self Nat.one_lt_two P.size)

end RangeLIS.PaperText.Cube.Static
