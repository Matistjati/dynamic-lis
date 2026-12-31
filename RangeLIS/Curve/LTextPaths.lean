import RangeLIS.Curve.SMain

/-!
# The text word for word, §12: ordered scores, paths, least paths; **`lem_path_order`** (lem:path-order)

**Paper:** `lem:path-order`.

| the text | here |
|---|---|
| "Rows and columns are consecutive integers.  Row `s` is feasible exactly at the columns `z ≥ ζ(s)`, where `ζ` does not decrease" | `Shape` (rows `lo ≤ s < hi`, columns up to `stop - 1`, `ζ = adm`), `s.Feas s z`; `Scored` |
| scores with (eq:crossing) are *ordered* | `Scored A σ` |
| "A *path* is a sequence `π₀, …, π_q` whose steps are feasible, and its value is `∑ σ_f(π_{f-1}, π_f)`" | `IsPath A q i z π`, `worth σ q π`; the factor `f` of the text is `f - 1` here |
| "`g(i,z)` is the largest value of a path from `i` to `z`" | `best A σ q i z` |
| "The *least path* is the one that is found from `z` backwards, always with the least best predecessor" | `LeastPath A σ q i z π` |

"The columns of each are the rows of the next" is not needed: a height that is not a row of the next factor is on no path.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.BelowHalf.Meet (Mat Shape)

/-- **Ordered scores** on the pairs `z ≥ ζ(s)`: `ζ` does not decrease, and (eq:crossing) for `s < s'`, `z < z'`. -/
structure Scored (A : Shape) (σ : Mat) : Prop where
  mono : ∀ s s', A.Row s → A.Row s' → s ≤ s' → A.adm s ≤ A.adm s'
  cross : ∀ s s' z z', s < s' → z < z' → A.Feas s z' → A.Feas s' z → σ s z' + σ s' z ≤ σ s z + σ s' z'

/-- `π` is a path from `i` to `z` through the first `q` factors. -/
def IsPath (A : ℕ → Shape) (q : ℕ) (i z : ℤ) (π : ℕ → ℤ) : Prop := (π 0 = i ∧ π q = z) ∧ ∀ f < q, (A f).Feas (π f) (π (f + 1))

/-- The value of a path. -/
def worth (σ : ℕ → Mat) (q : ℕ) (π : ℕ → ℤ) : ℤ := ∑ f ∈ Finset.range q, σ f (π f) (π (f + 1))

/-- The pair `(i, z)` is feasible: there is a path. -/
def Feasible (A : ℕ → Shape) (q : ℕ) (i z : ℤ) : Prop := ∃ π, IsPath A q i z π

/-- **`g(i, z)`**, the largest value of a path. -/
noncomputable def best (A : ℕ → Shape) (σ : ℕ → Mat) (q : ℕ) (i z : ℤ) : ℤ := sSup {v | ∃ π, IsPath A q i z π ∧ worth σ q π = v}

/-- `π` is a best path from `i` to `z`. -/
def BestPath (A : ℕ → Shape) (σ : ℕ → Mat) (q : ℕ) (i z : ℤ) (π : ℕ → ℤ) : Prop := IsPath A q i z π ∧ worth σ q π = best A σ q i z

/-- `s` is a best predecessor of the height `z` behind the factor `f`: the maximum of `g(i, s) + σ_f(s, z)` is attained there. -/
def Before (A : ℕ → Shape) (σ : ℕ → Mat) (f : ℕ) (i z s : ℤ) : Prop :=
  (Feasible A f i s ∧ (A f).Feas s z) ∧ ∀ s', Feasible A f i s' → (A f).Feas s' z → best A σ f i s' + σ f s' z ≤ best A σ f i s + σ f s z

/-- **The least path**: "found from `z` backwards, always with the least best predecessor". -/
def LeastPath (A : ℕ → Shape) (σ : ℕ → Mat) (q : ℕ) (i z : ℤ) (π : ℕ → ℤ) : Prop := (π 0 = i ∧ π q = z) ∧ ∀ f < q, IsLeast {s | Before A σ f i (π (f + 1)) s} (π f)

/-! ### The words of the library -/

/-- The scores of all dates as factors. -/
def fac (A : ℕ → Shape) (σ : Bool → ℕ → Mat) (f : ℕ) : Factor := ⟨(A f).Feas, fun d => σ d f⟩

theorem Scored.good {A : Shape} {σ : Bool → Mat} (h : ∀ d, Scored A (σ d)) : Factor.Good ⟨A.Feas, σ⟩ := by
  refine ⟨fun a b c d hab hcd h1 h2 x j hx hx' hj hj' => ?_, fun e a b c d hab hcd h1 h2 => ?_, ?_⟩
  · have r : A.Row x := ⟨h1.1.1.trans hx, hx'.trans_lt h2.1.2⟩
    exact ⟨r, ((h true).mono _ _ r h2.1 hx').trans (h2.2.1.trans hj), hj'.trans_lt h1.2.2⟩
  · rcases hab.eq_or_lt with rfl | hab
    · exact (add_comm _ _).le
    · rcases hcd.eq_or_lt with rfl | hcd
      · exact le_rfl
      · exact (h e).cross _ _ _ _ hab hcd h1 h2
  · by_cases hr : A.lo < A.hi
    · refine ⟨|A.lo| + |A.hi| + |A.stop| + |A.adm A.lo|, fun x j ⟨⟨h1, h2⟩, h3, h4⟩ => ?_⟩
      have m := (h true).mono A.lo x ⟨le_rfl, hr⟩ ⟨h1, h2⟩ h1
      have a1 := neg_abs_le A.lo; have a2 := le_abs_self A.hi; have a3 := le_abs_self A.stop; have a4 := neg_abs_le (A.adm A.lo)
      have b1 := abs_nonneg A.lo; have b2 := abs_nonneg A.hi; have b3 := abs_nonneg A.stop; have b4 := abs_nonneg (A.adm A.lo)
      exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
    · exact ⟨0, fun x j ⟨⟨h1, h2⟩, _⟩ => absurd (h1.trans_lt h2) hr⟩

variable {A : ℕ → Shape} {σ : Bool → ℕ → Mat} {q : ℕ} {d : Bool} {i i' z z' : ℤ} {π π' : ℕ → ℤ}

theorem fac_good (h : ∀ d, ∀ f < q, Scored (A f) (σ d f)) : ∀ f < q, (fac A σ f).Good := fun f hf => Scored.good (σ := fun d => σ d f) fun d => h d f hf

/-- `best` is the value of the product. -/
theorem best_value (h : ∀ f < q, (fac A σ f).Good) : Value (fac A σ) q fun d => best A (σ d) q := fun d i z hj => by
  obtain ⟨D, hD⟩ := value_exists h
  have g := hD d i z hj
  have e : best A (σ d) q i z = D d i z := g.csSup_eq
  beta_reduce; rw [e]; exact g

theorem best_iff (h : ∀ f < q, (fac A σ f).Good) : BestPath A (σ d) q i z π ↔ Optimal (fac A σ) q d i z π := by
  have v := best_value (σ := σ) h
  exact ⟨fun p => ⟨p.1, fun Q hQ => (v.le (d := d) hQ).trans p.2.ge⟩, fun p => ⟨p.1, v.eq p⟩⟩

/-- A path to `s` and one step more. -/
theorem step_path {f : ℕ} {s : ℤ} (h : IsPath A f i s π) (hs : (A f).Feas s z) : ∃ ρ, IsPath A (f + 1) i z ρ ∧ (∀ k ≤ f, ρ k = π k) ∧ ∀ τ, worth τ (f + 1) ρ = worth τ f π + τ f s z := by
  have e : ∀ k ≤ f, (if k ≤ f then π k else z) = π k := fun k hk => if_pos hk
  refine ⟨fun k => if k ≤ f then π k else z, ⟨⟨(e 0 (Nat.zero_le _)).trans h.1.1, if_neg (by omega)⟩, fun k hk => ?_⟩, e, fun τ => ?_⟩
  · beta_reduce
    rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk
    · rw [if_pos le_rfl, if_neg (by omega), h.1.2]; exact hs
    · rw [if_pos hk.le, if_pos (show k + 1 ≤ f from hk)]; exact h.2 k hk
  · unfold worth
    rw [Finset.sum_range_succ]
    refine congrArg₂ _ (Finset.sum_congr rfl fun k hk => ?_) ?_
    · have := Finset.mem_range.1 hk; beta_reduce; rw [if_pos this.le, if_pos (show k + 1 ≤ f from this)]
    · beta_reduce; rw [if_pos le_rfl, if_neg (by omega), h.1.2]

/-- **The path of the library is the one of the text.** -/
theorem least_of_canon (h : ∀ f < q, (fac A σ f).Good) (c : Canon (fac A σ) q d i z π) : LeastPath A (σ d) q i z π := by
  refine ⟨c.1.1.1, fun f hf => ?_⟩
  have h' : ∀ k < f, (fac A σ k).Good := fun k hk => h k (by omega)
  have h'' : ∀ k < f + 1, (fac A σ k).Good := fun k hk => h k (by omega)
  have c0 := canon_prefix c hf.le
  have c1 := canon_prefix c (show f + 1 ≤ q by omega)
  have v := best_value (σ := σ) h'
  have w0 : worth (σ d) f π = best A (σ d) f i (π f) := v.eq c0.1
  have w1 : worth (σ d) (f + 1) π = worth (σ d) f π + σ d f (π f) (π (f + 1)) := Finset.sum_range_succ _ _
  -- the best path to `s` and one step more
  have ext : ∀ s, Feasible A f i s → (A f).Feas s (π (f + 1)) → ∃ ρ, IsPath A (f + 1) i (π (f + 1)) ρ ∧ ρ f = s ∧ worth (σ d) (f + 1) ρ = best A (σ d) f i s + σ d f s (π (f + 1)) := fun s hs hs' => by
    obtain ⟨P, hP⟩ := optimal_exists h' d hs
    obtain ⟨ρ, r1, r2, r3⟩ := step_path hP.1 hs'
    exact ⟨ρ, r1, (r2 f le_rfl).trans hP.1.1.2, (r3 _).trans (congrArg (· + _) (v.eq hP))⟩
  refine ⟨⟨⟨⟨π, c0.1.1⟩, c.1.1.2 f hf⟩, fun s hs hs' => ?_⟩, fun s ⟨⟨hs, hs'⟩, top⟩ => ?_⟩
  · obtain ⟨ρ, r1, -, r3⟩ := ext s hs hs'
    have : worth (σ d) (f + 1) ρ ≤ worth (σ d) (f + 1) π := c1.1.2 ρ r1
    omega
  · obtain ⟨ρ, r1, r2, r3⟩ := ext s hs hs'
    have t := top (π f) ⟨π, c0.1.1⟩ (c.1.1.2 f hf)
    have o : Optimal (fac A σ) (f + 1) d i (π (f + 1)) ρ := ⟨r1, fun Q hQ => (c1.1.2 Q hQ).trans (by
      change worth (σ d) (f + 1) π ≤ worth (σ d) (f + 1) ρ; omega)⟩
    have := c1.2 ρ o f (by omega)
    omega

theorem LeastPath.path (h : LeastPath A (σ d) q i z π) : IsPath A q i z π := ⟨h.1, fun f hf => (h.2 f hf).1.1.2⟩

theorem least_unique (h : LeastPath A (σ d) q i z π) (h' : LeastPath A (σ d) q i z π') : ∀ f ≤ q, π f = π' f := by
  have : ∀ k ≤ q, π (q - k) = π' (q - k) := fun k => by
    induction k with
    | zero => intro _; rw [Nat.sub_zero, h.1.2, h'.1.2]
    | succ k ih =>
      intro hk
      have e := ih (by omega)
      have a := h.2 (q - (k + 1)) (by omega); have b := h'.2 (q - (k + 1)) (by omega)
      rw [show q - (k + 1) + 1 = q - k by omega] at a b
      rw [e] at a
      exact a.unique b
  intro f hf
  have := this (q - f) (by omega)
  rwa [show q - (q - f) = f by omega] at this

theorem canon_congr (c : Canon (fac A σ) q d i z π) (e : ∀ f ≤ q, π f = π' f) : Canon (fac A σ) q d i z π' := by
  have s : walkSum (fac A σ) q d π' = walkSum (fac A σ) q d π := Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk; rw [e k this.le, e (k + 1) this]
  exact ⟨⟨⟨⟨(e 0 (Nat.zero_le _)) ▸ c.1.1.1.1, (e q le_rfl) ▸ c.1.1.1.2⟩, fun k hk => by rw [← e k hk.le, ← e (k + 1) hk]; exact c.1.1.2 k hk⟩, fun Q hQ => by rw [s]; exact c.1.2 Q hQ⟩,
    fun Q hQ k hk => by rw [← e k hk]; exact c.2 Q hQ k hk⟩

theorem least_iff (h : ∀ f < q, (fac A σ f).Good) : LeastPath A (σ d) q i z π ↔ Canon (fac A σ) q d i z π := by
  refine ⟨fun l => ?_, least_of_canon h⟩
  -- a path that the search finds is a path
  obtain ⟨C, hC⟩ := canon_exists h d ⟨π, l.path⟩
  exact canon_congr hC (least_unique (least_of_canon h hC) l)

/-! ### The lemma -/

/-- **lem:path-order (Order of paths).**  "The scores `g` are ordered.  The least path is best, and it is at every cut at most as high as any other best path from `i` to `z`.  If neither the start nor the end decreases, then the least path does not decrease at any cut.  A part of a least path is a least path."

The first line is (eq:crossing) for `g`.  A least path exists for every feasible pair.  A part, from the cut `a` to the cut `b`, is a path through the factors behind the cut `a`. -/
theorem lem_path_order {σ : ℕ → Mat} (h : ∀ f < q, Scored (A f) (σ f)) :
    (∀ i i' z z', i < i' → z < z' → Feasible A q i z' → Feasible A q i' z → (Feasible A q i z ∧ Feasible A q i' z') ∧ best A σ q i z' + best A σ q i' z ≤ best A σ q i z + best A σ q i' z') ∧
    (∀ i z, Feasible A q i z → ∃ π, LeastPath A σ q i z π) ∧
    (∀ i z π, LeastPath A σ q i z π → BestPath A σ q i z π ∧ ∀ π', BestPath A σ q i z π' → ∀ f ≤ q, π f ≤ π' f) ∧
    (∀ i i' z z' π π', i ≤ i' → z ≤ z' → LeastPath A σ q i z π → LeastPath A σ q i' z' π' → ∀ f ≤ q, π f ≤ π' f) ∧
    (∀ i z π a b, LeastPath A σ q i z π → a ≤ b → b ≤ q → LeastPath (fun f => A (a + f)) (fun f => σ (a + f)) (b - a) (π a) (π b) fun f => π (a + f)) := by
  have g := fac_good (σ := fun _ => σ) (q := q) fun _ => h
  have v := best_value (σ := fun _ => σ) g
  have L : ∀ {i z π}, LeastPath A σ q i z π ↔ Canon (fac A fun _ => σ) q true i z π := least_iff (σ := fun _ => σ) g
  have O : ∀ {i z π}, BestPath A σ q i z π ↔ Optimal (fac A fun _ => σ) q true i z π := best_iff (σ := fun _ => σ) g
  obtain ⟨p1, p2⟩ := product_ways g v
  refine ⟨fun i i' z z' hi hz h1 h2 => ⟨p1 _ _ _ _ hi.le hz.le h1 h2, p2 true _ _ _ _ hi.le hz.le h1 h2⟩, fun i z hj => (canon_exists g true hj).imp fun _ => L.2,
    fun i z π l => ⟨O.2 (L.1 l).1, fun π' h' => (L.1 l).2 π' (O.1 h')⟩, fun i i' z z' π π' hi hz l l' => canon_ordered g hi hz (L.1 l) (L.1 l'), fun i z π a b l hab hb => ?_⟩
  have c := canon_prefix (L.1 l) hb
  refine (least_iff (A := fun f => A (a + f)) (σ := fun _ f => σ (a + f)) (d := true) fun f hf => g (a + f) (by omega)).2 ?_
  -- a path behind the cut `a` in place of the part of `π`
  have put : ∀ Q, IsPath (fun f => A (a + f)) (b - a) (π a) (π b) Q → ∃ R, IsPath A b i (π b) R ∧ (∀ k ≤ b - a, R (a + k) = Q k) ∧ worth σ b R - worth σ b π = worth (fun f => σ (a + f)) (b - a) Q - worth (fun f => σ (a + f)) (b - a) fun f => π (a + f) := fun Q hQ => by
    have r1 : ∀ k ≤ a, (if k ≤ a then π k else Q (k - a)) = π k := fun k hk => if_pos hk
    have r2 : ∀ k, (if a + k ≤ a then π (a + k) else Q (a + k - a)) = Q k := fun k => by
      split_ifs with hk
      · obtain rfl : k = 0 := by omega
        exact hQ.1.1.symm
      · rw [Nat.add_sub_cancel_left]
    refine ⟨fun k => if k ≤ a then π k else Q (k - a), ⟨⟨(r1 0 (Nat.zero_le _)).trans l.1.1, ?_⟩, fun k hk => ?_⟩, fun k _ => r2 k, ?_⟩
    · have := r2 (b - a); rw [show a + (b - a) = b by omega] at this; exact this.trans hQ.1.2
    · beta_reduce
      rcases lt_or_ge k a with hk' | hk'
      · rw [r1 k hk'.le, r1 (k + 1) hk']; exact c.1.1.2 k hk
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk'
        rw [r2 t, show a + t + 1 = a + (t + 1) by omega, r2 (t + 1)]
        exact hQ.2 t (by omega)
    · unfold worth
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Finset.sum_range_add, Finset.sum_range_add, Nat.add_sub_cancel_left]
      have s1 : ∑ k ∈ Finset.range a, σ k (if k ≤ a then π k else Q (k - a)) (if k + 1 ≤ a then π (k + 1) else Q (k + 1 - a)) = ∑ k ∈ Finset.range a, σ k (π k) (π (k + 1)) := Finset.sum_congr rfl fun k hk => by
        have := Finset.mem_range.1 hk; rw [r1 k this.le, r1 (k + 1) this]
      have s2 : ∑ k ∈ Finset.range t, σ (a + k) (if a + k ≤ a then π (a + k) else Q (a + k - a)) (if a + k + 1 ≤ a then π (a + k + 1) else Q (a + k + 1 - a)) = ∑ k ∈ Finset.range t, σ (a + k) (Q k) (Q (k + 1)) := Finset.sum_congr rfl fun k _ => by
        rw [r2 k, show a + k + 1 = a + (k + 1) by omega, r2 (k + 1)]
      beta_reduce
      rw [s1, s2]
      simp only [show ∀ k, a + k + 1 = a + (k + 1) from fun k => by omega]
      ring
  have w : IsPath (fun f => A (a + f)) (b - a) (π a) (π b) fun f => π (a + f) := ⟨⟨rfl, by beta_reduce; rw [show a + (b - a) = b by omega]⟩, fun f hf => c.1.1.2 (a + f) (by omega)⟩
  refine ⟨⟨w, fun Q hQ => ?_⟩, fun Q hQ k hk => ?_⟩
  · obtain ⟨R, h1, -, h3⟩ := put Q hQ
    have : worth σ b R ≤ worth σ b π := c.1.2 R h1
    change worth (fun f => σ (a + f)) (b - a) Q ≤ worth (fun f => σ (a + f)) (b - a) fun f => π (a + f)
    omega
  · obtain ⟨R, h1, h2, h3⟩ := put Q hQ.1
    have t : worth (fun f => σ (a + f)) (b - a) (fun f => π (a + f)) ≤ worth (fun f => σ (a + f)) (b - a) Q := hQ.2 _ w
    rw [← h2 k hk]
    exact c.2 R ⟨h1, fun S hS => (c.1.2 S hS).trans (by change worth σ b π ≤ worth σ b R; omega)⟩ (a + k) (by omega)

end RangeLIS.Curve.Text
