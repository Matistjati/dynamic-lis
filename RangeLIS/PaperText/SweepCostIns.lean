import RangeLIS.PaperText.SweepCostMove

/-!
# Costs of an insertion, of a position, of the array, and of the start

`ins_cost`: an insertion costs at most `(h + 1) L` steps and writes at most `h r (2 P + 1) + P + 1` positions: **every single one**.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {C τ : ℕ → ℕ}

/-- The assignments of an insertion. -/
def Par.W (p : Par) : ℕ := p.h * (p.r * (2 * p.P + 1)) + p.P + 1
def Par.L (p : Par) : ℕ := 8 * p.Y ^ 2 + p.r * (p.M + 2 * p.P + 3) + p.W

theorem flip_cost {i : ℕ} (hi : i < p.h) {x : Nd (T i)} (h : Fits p (i + 1) x) : (flip p x).cost ≤ 2 * p.Y ^ 2 := by
  have c := atL_cost (f := fun y _ => do let y ← fresh p (!x.d) i y; return (y, ())) (s := 0) (e := ()) (c := (i + 1) * (p.K + 2)) (Fits p i) (fun y hy _ => by simpa using (fresh_cost (!x.d) hy).2) x.sl 0 (ab (!x.d) p.K 0) h.2
  have h1 : x.sl.length = p.K := h.1
  rw [h1] at c
  have m : (i + 1) * (p.K + 2) ≤ p.h * (p.K + 2) := Nat.mul_le_mul_right _ hi
  have e : (p.h + 1) * (p.K + 3) = p.h * (p.K + 2) + p.h + p.K + 3 := by ring
  have := (Y_facts p).1
  simp only [flip, cost_bind, cost_pure]; omega

theorem ins_cost_eq (v : ℤ) {i : ℕ} (cl : Bool) (x : T (i + 1)) (q off : ℕ) :
    let x0 := if (Nd.sw x || cl) = true then x else (flip p x).val
    let r := (into p v x0 q off).val
    (ins p v (i + 1) cl x q off).cost = 1 + ((if (Nd.sw x || cl) = true then 0 else (flip p x).cost) + ((into p v x0 q off).cost + if cl = true then 0 else (loop p off p.r r.1).cost + (r.2.length + 1))) := by
  have as : ∀ a b c d t : ℕ, a + (b + (c + (d + t))) = (a + (b + (c + (d + 0)))) + t := fun a b c d t => by omega
  cases cl <;> cases hs : Nd.sw x <;> simp only [ins, hs] <;> exact congrArg (1 + ·) (congrArg (_ + ·) (as _ _ _ _ _))

theorem ins_cost (z : Sizes p C τ) (hK : p.K = p.k + 2) (hk : 1 ≤ p.k) (v : ℤ) : ∀ {i : ℕ}, i ≤ p.h → ∀ {x : T i} {o : Option (ℕ × Bool)} {q : ℕ}, Inv p C τ i (cq 0 o) x →
    (∀ f d, o = some (f, d) → f ≤ p.F i) → q < cnt i x → cnt i x + 1 ≤ C i → ∀ off,
      (ins p v i o.isSome x q off).cost ≤ (i + 1) * p.L ∧ (ins p v i o.isSome x q off).val.2.length ≤ i * (p.r * (2 * p.P + 1)) + p.P + 1 := by
  intro i
  obtain ⟨-, y2, y3, y4⟩ := Y_facts p
  have hL : p.L = 8 * p.Y ^ 2 + p.r * (p.M + 2 * p.P + 3) + p.W := rfl
  induction i with
  | zero =>
    intro _ x o q _ _ hq hc off
    have key : ∀ l : List ℤ, l.length + 1 ≤ p.P → q < l.length → (ins p v 0 o.isSome l q off).cost ≤ 8 * p.P + 17 ∧ (ins p v 0 o.isSome l q off).val.2.length ≤ p.P + 1 := fun l h hq => by
      have e : (insA l q v).length = l.length + 1 := by simp [insA]; omega
      obtain ⟨a, b, -⟩ := pageS_cost off (show (insA l q v).length ≤ p.P + 1 by omega)
      have e2 : (ins p v 0 o.isSome l q off).cost = 1 + ((q + 1 + 1) + ((q + 1 + 1) + ((l.take (q + 1)).length + 1 + ((pageS p.P off (insA l q v)).cost + 0)))) := rfl
      rw [e2, List.length_take]
      exact ⟨by omega, b⟩
    obtain ⟨a, b⟩ := key x (le_trans hc z.page) hq
    exact ⟨by omega, by omega⟩
  | succ i ih =>
    intro hi x o q h hf hq hc off
    have N := (inv_cq fun _ => rfl).1 h
    have hq : q < Nd.c x := hq
    have hc : Nd.c x + 1 ≤ C (i + 1) := hc
    obtain ⟨x0, e0, N0, act, k0⟩ : ∃ x0 : Nd (T i), (if (Nd.sw x || o.isSome) = true then x else (flip p x).val) = x0 ∧ Nod p C τ 0 o x0 ∧ (o.isSome = true ∨ x0.sw = true) ∧ x0.c = Nd.c x := by
      by_cases c : (Nd.sw x || o.isSome) = true
      · exact ⟨x, if_pos c, N, by simpa [or_comm] using c, rfl⟩
      · have c1 : Nd.sw x = false ∧ o = none := by simpa using c
        obtain ⟨rfl⟩ := c1.2
        obtain ⟨f1, f2, f3⟩ := flip_spec z (by omega) hi N c1.1 (by omega) off
        exact ⟨_, if_neg c, f1, .inr f2, f3.c⟩
    have fl : (if (Nd.sw x || o.isSome) = true then 0 else (flip p x).cost) ≤ 2 * p.Y ^ 2 := by
      split_ifs
      · exact Nat.zero_le _
      · exact flip_cost hi ⟨N.len, N.fits z hi⟩
    obtain ⟨r1, -, -, -⟩ := into_spec z v hi (ins_spec z hK hk v (by omega)) N0 act hf (k0 ▸ hq) off
    -- the part below
    have into_c : (into p v x0 q off).cost ≤ 4 * p.Y ^ 2 + (i + 1) * p.L ∧ (into p v x0 q off).val.2.length ≤ i * (p.r * (2 * p.P + 1)) + p.P + 1 := by
      obtain ⟨j, r, y, h1, h2, h3, h4⟩ := rankL_val x0.sl q (N0.tot ▸ k0 ▸ hq)
      have hj : j < p.K := by rw [← N0.len]; exact (List.getElem?_eq_some_iff.1 h2).1
      have ha : cnt i y + 1 ≤ C i := by
        have num := r1.num
        obtain ⟨w, hw⟩ : ∃ w, (into p v x0 q off).val.1.sl[j]? = some w := ⟨_, List.getElem?_eq_getElem (by rw [r1.len]; exact hj)⟩
        have cap := r1.kid_cap z hi hw
        have e : (into p v x0 q off).val.1.sl = x0.sl.set j (ins p v i (decide (j = ab x0.d p.K x0.m ∧ x0.g < p.F i)) y r (off + j * p.sz i)).val.1 := by
          simp only [into, val_bind, FS_val, szS_val, h1]
          rw [atL_val _ _ _ _ _ _ _ h2]; rfl
        have tt : tot (into p v x0 q off).val.1.sl = tot x0.sl + 1 := by
          have := r1.tot
          have e3 : (into p v x0 q off).val.1.c = x0.c + 1 := rfl
          rw [← this, e3, N0.tot]
        have ts := tot_set N0.len hj (y' := w) h2
        rw [e, List.getElem?_set, if_pos rfl, if_pos (by rw [N0.len]; exact hj), Option.some.injEq] at hw
        rw [e, hw] at tt
        omega
      obtain ⟨o', ho', hb', hf'⟩ : ∃ o' : Option (ℕ × Bool), kq (p.F i) p.K o.isSome 0 x0 j = cq 0 o' ∧ o'.isSome = decide (j = ab x0.d p.K x0.m ∧ x0.g < p.F i) ∧ (∀ f d, o' = some (f, d) → f ≤ p.F i) := by
        by_cases c : j = ab x0.d p.K x0.m ∧ x0.g < p.F i
        · exact ⟨some (x0.g, x0.d), if_pos ⟨act, c⟩, by simp [c], fun f d h => by cases h; exact c.2.le⟩
        · exact ⟨none, if_neg fun h => c h.2, by simp [c], fun f d h => by cases h⟩
      have ky := N0.kids j y h2
      rw [ho'] at ky
      obtain ⟨i1, i2⟩ := ih (by omega) ky hf' h3 ha (off + j * p.sz i)
      rw [hb'] at i1 i2
      have rc := rankL_cost x0.sl q (N0.fits z hi)
      rw [N0.len] at rc
      constructor
      · simp only [into, val_bind, cost_bind, FS_val, FS_cost, szS_val, szS_cost, h1, cost_pure]
        rw [atL_cost_at _ _ _ _ h2]
        omega
      · simp only [into, val_bind, FS_val, szS_val, h1]
        rw [atL_val _ _ _ _ _ _ _ h2]; exact i2
    have e1 := ins_cost_eq (p := p) v o.isSome x q off
    have e2 := ins_eq (p := p) v o.isSome x q off
    simp only [e0] at e1 e2
    generalize hw : (into p v x0 q off).val = w at r1 into_c e1 e2
    rw [e1, e2]
    have mw : i * (p.r * (2 * p.P + 1)) ≤ p.h * (p.r * (2 * p.P + 1)) := Nat.mul_le_mul_right _ (by omega)
    have hW : p.W = p.h * (p.r * (2 * p.P + 1)) + p.P + 1 := rfl
    have s1 : (i + 1 + 1) * p.L = (i + 1) * p.L + p.L := Nat.succ_mul _ _
    have s2 : (i + 1) * (p.r * (2 * p.P + 1)) = i * (p.r * (2 * p.P + 1)) + p.r * (2 * p.P + 1) := Nat.succ_mul _ _
    rcases o with _ | ⟨f, d⟩
    · obtain ⟨l1, l2⟩ := loop_cost z hK hk hi off p.r r1
      refine ⟨?_, ?_⟩
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false] at *; omega
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false, List.length_append] at *; omega
    · refine ⟨?_, ?_⟩
      · simp only [Option.isSome_some, if_true] at *; omega
      · simp only [Option.isSome_some, if_true] at *; omega

theorem pos_cost : ∀ {i : ℕ} {x : T i} {q : ℕ}, i ≤ p.h → Fits p i x → ∀ off, (pos p i x q off).cost ≤ (i + 1) * (3 * p.Y ^ 2) := by
  intro i
  obtain ⟨-, y2, y3, y4⟩ := Y_facts p
  induction i with
  | zero => intro x q _ _ off; show 1 ≤ _; omega
  | succ i ih =>
    intro x q hi h off
    have l1 : (Nd.sl x).length = p.K := h.1
    obtain ⟨r1, -⟩ := rankL_in (Nd.sl x) q
    have r3 := rankL_cost (Nd.sl x) q h.2
    rw [l1] at r1 r3
    have rec' : (i + 1 + 1) * (3 * p.Y ^ 2) = (i + 1) * (3 * p.Y ^ 2) + 3 * p.Y ^ 2 := Nat.succ_mul _ _
    simp only [pos, val_bind, cost_bind, cost_tick, szS_val, szS_cost, val_dropL, cost_dropL]
    rcases hd : (Nd.sl x).drop (rankL (Nd.sl x) q).val.1 with _ | ⟨y, b⟩
    · simp only [cost_pure]; omega
    · have := ih (x := y) (q := (rankL (Nd.sl x) q).val.2) (by omega) (h.2 y (List.mem_of_mem_drop (hd ▸ List.mem_cons_self))) (off + (rankL (Nd.sl x) q).val.1 * p.sz i)
      simp only; omega

end RangeLIS.PaperText.Sweep
