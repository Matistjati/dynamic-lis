import RangeLIS.Curve.KSizeLowBorn

/-!
# The size of the stored numbers, low crossings 6: `LowSized`

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `crossIn Q M` | **all fields of a low crossing**: its numbers, both tables of groups (place, and `Q` for the state), the table of its openings (`beginIn`); no field is left out |
| **`low_sized`** | `LowSized B P` for every `P` whose `low`, `vers`, `block` are those defined here (`LowKind`) |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Low
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.PaperText.Below (Ev bits)

/-- One group of a crossing: its place, and `Q` for its state. -/
def lowKidIn {A : Maker} (Q : A.State → Prop) (M : ℤ) : Kid A → Prop
  | ⟨⟨_g, a, b, d, e, D₀⟩, st⟩ => Sized M [a, b, d, e, (D₀ : ℤ)] ∧ Q st

/-- **All numbers of a low crossing.** -/
def crossIn {A : Maker} (Q : A.State → Prop) (M : ℤ) : Low.Cross A → Prop
  | ⟨X, n, a, μ, b, L, H, g, g', fwd, bwd, run, m, opens⟩ => Sized M [(X : ℤ), n, a, μ, b, L, H, g, g', run, m] ∧ (TabIn M (lowKidIn Q M) fwd ∧ TabIn M (lowKidIn Q M) bwd) ∧ TabIn M (beginIn M) opens

/-- The predicates for low crossings in `P`.  `block`: small searches for every larger bound. -/
structure LowKind (P : InnerIn) : Prop where
  low : ∀ {A : Maker} (Q : A.State → Prop) (M : ℤ) (x : Low.Cross A), crossIn Q M x → P.low Q M x
  vers : ∀ (M : ℤ) (V : Low.Versions Low.Ver), VersIn M V → P.vers M V
  block : ∀ (M : ℤ) (B : Low.Block Low.Ver), P.block M B → ∀ H ≥ M, BlockIn H B

theorem above_of {W : Truth} {X : ℤ} (h : ((W.n + 2 : ℕ) : ℤ) ^ 9 ≤ X) : Above W X ∧ 512 ≤ X := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = W.n + 2 := ⟨_, rfl⟩
  have m2 : 2 ≤ m := by omega
  have e : ((W.n + 2 : ℕ) : ℤ) = m := by rw [hm]; push_cast; ring
  rw [e] at h
  have nn : (W.n : ℤ) = m - 2 := by omega
  have n0 : (0 : ℤ) ≤ m - 2 := by omega
  have pw : ∀ k : ℕ, (2 : ℤ) ^ k ≤ m ^ k := fun k => pow_le_pow_left₀ (by norm_num) m2 k
  have p4 : (m - 2) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ n0 (by omega) 4
  have p5 : (m - 2) ^ 5 ≤ m ^ 5 := pow_le_pow_left₀ n0 (by omega) 5
  have a8 := pw 8; have a5 := pw 5; have a4 := pw 4; have a7 := pw 7; have a9 := pw 9
  have e1 : m ^ 9 = m * m ^ 8 := by ring
  have e4 : m ^ 9 = m ^ 4 * m ^ 5 := by ring
  have e2 : m ^ 9 = m ^ 2 * m ^ 7 := by ring
  have q4 : 0 ≤ m ^ 4 := by positivity
  have q5 : 0 ≤ m ^ 5 := by positivity
  norm_num at a8 a5 a4 a7 a9
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [nn]; nlinarith
  · push_cast; rw [nn]; nlinarith
  · have : ((2 * W.n * W.n ^ 4 : ℕ) : ℤ) = 2 * (m - 2) ^ 5 := by push_cast; rw [nn]; ring
    rw [this]; nlinarith
  · rw [nn]; nlinarith [sq_nonneg m]

theorem low_loc_le (W : Truth) (I : Ind.Place) (t : ℕ) : I.loc W t ≤ t := by
  unfold Ind.Place.loc Ind.Place.own PaperText.Below.evsAt
  refine (List.length_filter_le _ _).trans ?_
  split_ifs <;> simp <;> omega

/-- **The state after a life is small.** -/
theorem cross_in_of {A : Maker} {P : InnerIn} {MM X M : ℤ} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ κ' : ℕ} {x : Low.Cross A} {O : List Low.Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}
    (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (l : Live Y W I C g g' cut cut' u V S κ₀ L H c κ κ' now x O kl rs) (s : Say P MM X M Y W I C g g' cut cut' u V S κ₀ now x O kl) {Q : A.State → Prop}
    (hQ : ∀ back k, k < ar g g' back → ∀ r : Script A, r.I = seat W I C cut cut' u back k → r.Right Y W S κ₀ → r.now = now → SaidIn P MM r → r.φ = famOf W I C g g' cut cut' back k → (∀ c ∈ r.cs, ∀ L, c.2 ≠ .expose L) → Q (r.play W.seed r.cs.length))
    (b1 : (W.X : ℤ) ≤ M ∧ (W.n : ℤ) ≤ M ∧ (now : ℤ) ≤ M) (b2 : (L : ℤ) ≤ M ∧ (H : ℤ) ≤ M) (b3 : (g : ℤ) + 3 ≤ M ∧ (g' : ℤ) + 3 ≤ M ∧ (c : ℤ) + 3 ≤ M) : crossIn Q M x := by
  have i := l.inv
  have la := E.labels
  have od := E.order
  have rows : ∀ back, TabIn M (lowKidIn Q M) (x.kids back) := fun back => by
    refine rep_tab (s.tidy.1 back) (i.rows back).1 (by cases back; exacts [b3.1, b3.2.1]) fun d hd => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    have hk' : k < ar g g' back := by rw [← (i.rows back).2]; exact hk
    obtain ⟨d', r, a1, a2, a3, a4⟩ := s.rows back k hk'
    rw [List.getElem?_eq_getElem hk] at a1
    obtain rfl := Option.some.inj a1
    have ok := E.seat_ok hk'
    have q := hQ back k hk' r a3.place a3.right a3.now_ a4 a3.fam a3.art
    rw [a3.state] at q
    have D0 : (seat W I C cut cut' u back k).D₀ = u := by cases back <;> rfl
    have o1 := ok.slab
    have o2 := ok.labels
    have uD := E.dates.1
    generalize (kl back)[k] = kd at a2 q
    obtain ⟨⟨g₀, a, b, d, e, D₀⟩, st⟩ := kd
    rw [← a2] at o1 o2 D0
    simp only at o1 o2 D0
    refine ⟨?_, q⟩
    have bd : ∀ q : ℤ, 0 ≤ q → q ≤ M → |q| ≤ M := fun q q1 q2 => by rw [abs_of_nonneg q1]; exact q2
    exact sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_nil⟩⟩⟩⟩⟩
  have ops : TabIn M (beginIn M) x.opens := rep_tab s.tidy.2 i.book.rep b3.2.2 fun o ho => (s.pages o ho).1
  have r0 := rows false
  have r1 := rows true
  have e1 := i.grid
  have e2 := i.ends
  have e3 := i.nums
  have e4 := i.book.num
  have e5 := i.book.rep.len
  have e6 := l.short
  obtain ⟨X₁, n, a, μ, b, L₁, H₁, g₁, g₁', fwd, bwd, run, m, opens⟩ := x
  simp only at e1 e2 e3 e4 e6
  have bd : ∀ q : ℤ, 0 ≤ q → q ≤ M → |q| ≤ M := fun q q1 q2 => by rw [abs_of_nonneg q1]; exact q2
  refine ⟨?_, ⟨r0, r1⟩, ops⟩
  exact sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega),
    sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_cons.2 ⟨bd _ (by omega) (by omega), sized_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The rank of a group of the crossing. -/
theorem kid_rank {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now κ₀ : ℕ} {Z : List PaperText.Below.Pt} (h : Low.Cell W I N C p u now Z) (hL : 1 ≤ N.L) (hS : 2 ≤ N.S) (hLS : 4 * N.L ≤ N.S) {q : Par} {j : ℕ × ℕ} {S : ℕ}
    (rank : ∀ X', (X' ≤ N.S ^ 2 ∨ 2 * N.L * X' ≤ p) → q.Within X' j) {back : Bool} {k : ℕ} (hk : k < ar (rowG W I N C p Z false) (rowG W I N C p Z true) back) {r : Script A} (e : r.I = seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k) (R : r.Right Y W S κ₀) (hr : r.now ≤ now) :
    r.I.Rank W q j r.now := by
  obtain ⟨d1, d2⟩ := h.division hL hS
  have bx := h.box
  refine rank _ ?_
  have hk' : k < rowG W I N C p Z back := by cases back <;> exact hk
  obtain ⟨-, -, sz⟩ := (d2 back).2 k hk'
  rw [e]
  have D0 : (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).D₀ = u := by cases back <;> rfl
  have ur : u ≤ r.now := by have := R.span.1; rw [e, D0] at this; exact this
  unfold Ind.Place.cap
  rw [D0]
  refine role_size hL hLS sz ?_
  refine (Nat.mul_le_mul_right _ ?_).trans h.quota
  have := seat_own (C := C) (u := u) d1 bx.1.2.2 (mono_of d1.mono) (mono_of d1.mono') hk u r.now
  unfold Ind.Place.loc
  rw [D0]
  exact this.trans (by have := Ind.Place.loc_mono (W := W) (I := span I C u) ur hr; exact this)

set_option maxHeartbeats 600000 in
/-- **Part 2, low crossings.** -/
theorem low_sized (B : ℕ) {P : InnerIn} (hP : LowKind P) : LowSized B P := by
  obtain ⟨b₀, h₀⟩ := lowF_mild B
  refine ⟨b₀ + 2, fun pr st κ₀ K K₁ K' A Y W I Me g q D v shut Q X big le kids hW hn rank L large cf wide => ?_⟩
  have hb : ∀ n K, 1 ≤ K → lowF B n K ≤ (2 * bits n) ^ (b₀ + 2) * K ^ (b₀ + 2) := fun n K hK => (h₀ n K hK).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by have := one_le_bits n; omega) (by omega)) (Nat.pow_le_pow_right hK (by omega)))
  obtain ⟨fx, dom, p, u, pts⟩ := q
  obtain rfl : fx = ⟨st.N, W.seed, bits W.n, I⟩ := L.fix
  obtain ⟨⟨M', cell, fit, -, env⟩, sizes, hκ₀, -, -⟩ := stand_of hb big le (fun k hk => (kids k hk).1) hW hn rank L large cf
  have hK := cell.one_le fit env
  have num := big.place.num
  have nS : st.N.S = pr.S := num.same.1
  have q0 := L.quota
  rw [if_neg large] at q0
  have rc : p ≤ I.cap W D := L.recs.2
  obtain ⟨k, k1, k2⟩ := big.place.low (I.cap W D) rank (by rw [← nS]; have q1 : st.N.S ^ 2 < p := q0.1; omega)
  obtain ⟨-, ins, blk⟩ := kids k k1
  have rk : ∀ X', (X' ≤ st.N.S ^ 2 ∨ 2 * st.N.L * X' ≤ p) → pr.Within X' k := fun X' hX => k2 X' (by rw [← nS]; exact hX.imp id fun a => a.trans rc)
  have hL := fit.one.2.1
  have hS := fit.S.2
  have LS := fit.wide.1
  have vD : v ≤ D := L.dates.2.1
  obtain ⟨ab, X5⟩ := above_of wide.size
  have dts := wide.dates
  have Xn := hW.pos.2
  -- the numbers
  have p1 : p ≤ W.n + D := rc.trans (Nat.add_le_add (pop_le hW L.place _) (low_loc_le W I D))
  have pH : 1 ≤ period st.N p := by
    have := period_le (N := st.N) (p := p) (by omega)
    have dp : p ≤ st.N.D * p := Nat.le_mul_of_pos_left _ fit.one.2.2.1
    have l := cell.large
    by_contra q
    have z : period st.N p = 0 := by omega
    rw [z, Nat.zero_mul] at this; omega
  have pH' : period st.N p ≤ p + 1 := by
    unfold period
    have s1 : 0 < st.N.S ^ 2 := Nat.pow_pos (by omega)
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul s1).2 ?_)
    have a : st.N.D * p ≤ st.N.S ^ 2 * p := Nat.mul_le_mul_right _ (fit.wide.2.trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)))
    have e : (p + 1).succ * st.N.S ^ 2 = st.N.S ^ 2 * p + 2 * st.N.S ^ 2 := by rw [Nat.succ_mul]; ring
    omega
  have Sn : st.N.S ≤ W.n := by rw [nS, hn]; exact big.par.one.2.2.2
  obtain ⟨-, d2⟩ := cell.division hL hS
  have g0 := (d2 false).1.2.2
  have g1 := (d2 true).1.2.2
  have hc : (span I dom u).loc W v ≤ p + 1 := ((Nat.le_mul_of_pos_right _ (by omega)).trans cell.quota).trans (Nat.le_succ p)
  have XX : 512 * X ≤ X ^ (b₀ + 2) := by
    calc 512 * X ≤ X * X := mul_le_mul_of_nonneg_right X5 (by omega)
      _ = X ^ 2 := by ring
      _ ≤ X ^ (b₀ + 2) := pow_le_pow_right₀ (by omega) (by omega)
  have bn : ((bits W.n : ℕ) : ℤ) ≤ X := (le_abs_self _).trans (wide.fix _ (by simp [fixN]))
  have C₀ : Calm P (X ^ (b₀ + 2)) X (X ^ (b₀ + 2)) Y W I dom (rowG W I st.N dom p pts false) (rowG W I st.N dom p pts true) (rowC W I st.N dom p pts false) (rowC W I st.N dom p pts true) M' u v (vb st.N p W.n) st.N.S κ₀ K (period st.N p) (p + 1) (kapF B W.n) (nnF B W.n) := by
    refine ⟨env, hK, ⟨fit.S.1, by omega, fit.one.2.2.2⟩, pH, hc, ⟨sizes.1, by have := sizes.2.1; omega, sizes.2.2.2⟩, sizes.2.2.1, le_rfl, hκ₀, fun back j hj r R e rn t t1 t2 => ?_, ab, by omega, by omega, fun Vs h => ⟨6 * X, by omega, hP.vers _ _ h⟩⟩
    have rk' := kid_rank cell hL hS LS rk hj e R rn
    have D0 : r.I.D₀ = u := by rw [e]; cases back <;> rfl
    obtain ⟨m, m1, m2⟩ := blk r (by rw [← nS]; exact R) rk' (rn.trans vD) t (by rw [D0]; exact t1) t2
    exact hP.block m _ m2 X m1
  have names : ∀ (back : Bool) {k : ℕ} {r : Script A}, r.φ = famOf W I dom (rowG W I st.N dom p pts false) (rowG W I st.N dom p pts true) (rowC W I st.N dom p pts false) (rowC W I st.N dom p pts true) back k → |r.φ.n₀| ≤ X ^ (b₀ + 2) ∧ |r.φ.n₁| ≤ X ^ (b₀ + 2) := fun back k r e => by
    have o := env.order
    have l := env.labels
    rw [e]
    cases back
    · show |dom.r₁| ≤ _ ∧ |dom.c₁| ≤ _
      rw [abs_le, abs_le]; omega
    · show |(0 : ℤ)| ≤ _ ∧ |(0 : ℤ)| ≤ _
      rw [abs_zero]; omega
  obtain ⟨O, kl, rs, l, s⟩ := life_said cell hL hS fit.one.2.2.1 C₀
  have atv : ((lowTool A).at W I ⟨⟨st.N, W.seed, bits W.n, I⟩, dom, p, u, pts⟩ v shut).val = (do let x ← bornT A st.N W.seed (bits W.n) p I dom u pts; Comp.runT ev₁ ((span I dom u).dated W u v) x : Steps (Low.Cross A)).val := by cases shut <;> rfl
  refine hP.low _ _ _ ?_
  have := cross_in_of (Q := Q) env l s (fun back j hj r e R rn sd fm ar => ins r (by rw [← nS]; exact R) (kid_rank cell hL hS LS rk hj e R rn.le) (rn.le.trans vD) sd ⟨names back fm, fun c hc L e => absurd e (ar c hc L)⟩) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by push_cast; omega⟩
  rw [← atv] at this
  exact this

end RangeLIS.Curve.Size
