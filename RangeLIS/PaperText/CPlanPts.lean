import RangeLIS.PaperText.CPlanRow

/-! # The plan of a copy, 7: the points of a block from the array, the keys `𝒦`, and the whole plan -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS.CubeOuter RangeLIS.SqrtAlg RangeLIS.Corridor

variable {Q u τ b1 : ℕ} {b2 : ℕ → ℕ → ℕ} {c : Par} {A : Arr}

/-- The points of the positions `o+i, …, o+i+m-1`, with the coordinates of the block that begins after `o`. -/
def ptsL (n U : ℕ) (a : Array (Option ℤ)) (o : ℕ) : ℕ → ℕ → Steps (List (ℕ × ℕ))
  | 0, _ => do tick; return []
  | m+1, i => do
    tick
    let r ← ptsL n U a o m (i+1)
    match (if o + i ≤ n then a[o+i]! else none) with
    | some v => return (i, key n U (o+i) v) :: r
    | none => return r

theorem ptsL_spec {a : Array (Option ℤ)} (ha : Cells c A a) (o : ℕ) : ∀ m i, 1 ≤ i →
    (∀ p, p ∈ (ptsL c.n c.U a o m i).val ↔ i ≤ p.1 ∧ p.1 < i + m ∧ (o + p.1, p.2) ∈ pts c.n c.U A) ∧ ByPos (ptsL c.n c.U a o m i).val ∧
    (ptsL c.n c.U a o m i).val.length ≤ m ∧ (ptsL c.n c.U a o m i).cost = m + 1 := by
  intro m; induction m with
  | zero => intro i _; exact ⟨fun p => by simp only [ptsL, val_bind, val_pure, List.not_mem_nil, false_iff]; omega, List.Pairwise.nil, by simp [ptsL], by simp [ptsL]⟩
  | succ m ih =>
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := ih (i+1) (by omega)
    rw [ptsL]
    simp only [val_bind, cost_bind, cost_tick, h4]
    have e : (if o + i ≤ c.n then a[o+i]! else none) = if o + i ≤ c.n then A (o+i) else none := by
      split_ifs with h
      · exact ha.2 _ (by omega) h
      · rfl
    rw [e]
    have hpt : ∀ y, (o + i, y) ∈ pts c.n c.U A ↔ ∃ v, (if o + i ≤ c.n then A (o+i) else none) = some v ∧ y = key c.n c.U (o+i) v := fun y => by
      rw [mem_pts]; dsimp only
      constructor
      · rintro ⟨-, x2, x3, x4⟩; obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 x3
        exact ⟨v, by rw [ite_eq_left x2]; exact hv, by rw [x4, hv]; rfl⟩
      · rintro ⟨v, x1, x2⟩
        by_cases h : o + i ≤ c.n
        · rw [ite_eq_left h] at x1; exact ⟨by omega, h, by rw [x1]; rfl, by rw [x2, x1]; rfl⟩
        · rw [ite_eq_right h] at x1; exact absurd x1 (by simp)
    generalize (if o + i ≤ c.n then A (o+i) else none) = w at *
    rcases w with _ | v
    · simp only [val_pure, cost_pure]
      refine ⟨fun p => ?_, h2, by omega, by omega⟩
      rw [h1]
      constructor
      · rintro ⟨x1, x2, x3⟩; exact ⟨by omega, by omega, x3⟩
      · rintro ⟨x1, x2, x3⟩
        rcases Nat.eq_or_lt_of_le x1 with x4 | x4
        · rw [← x4, hpt] at x3; obtain ⟨v, hv, -⟩ := x3; exact absurd hv (by simp)
        · exact ⟨by omega, by omega, x3⟩
    · simp only [val_pure, cost_pure]
      refine ⟨fun p => ?_, List.pairwise_cons.2 ⟨fun p hp => by have := ((h1 p).1 hp).1; dsimp only; omega, h2⟩, by rw [List.length_cons]; omega, by omega⟩
      rw [List.mem_cons, h1]
      constructor
      · rintro (rfl | ⟨x1, x2, x3⟩)
        · exact ⟨le_rfl, by dsimp only; omega, (hpt _).2 ⟨v, rfl, rfl⟩⟩
        · exact ⟨by omega, by omega, x3⟩
      · rintro ⟨x1, x2, x3⟩
        rcases Nat.eq_or_lt_of_le x1 with x4 | x4
        · rw [← x4, hpt] at x3; obtain ⟨v', hv, e'⟩ := x3
          exact Or.inl (Prod.ext x4.symm (by rw [e', ← Option.some.inj hv]))
        · exact Or.inr ⟨by omega, by omega, x3⟩

/-- "the points of the block". -/
theorem ptsL_block {a : Array (Option ℤ)} (ha : Cells c A a) {k : ℕ} (hk : 1 ≤ k) :
    (ptsL c.n c.U a ((k-1) * c.M) c.M 1).val.toFinset = blk c.M (pts c.n c.U A) k := by
  obtain ⟨h1, -⟩ := ptsL_spec ha ((k-1) * c.M) c.M 1 le_rfl
  have e : k * c.M = (k-1) * c.M + c.M := by obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩; rw [Nat.add_sub_cancel]; ring
  ext p; rw [List.mem_toFinset, h1]; unfold blk; rw [mem_image]
  constructor
  · rintro ⟨x1, x2, x3⟩
    exact ⟨_, mem_filter.2 ⟨x3, by dsimp only; omega, by dsimp only; omega⟩, Prod.ext (by dsimp only; omega) rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x1, x2, x3⟩ := mem_filter.1 hq
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
    dsimp only; rw [show (k-1) * c.M + (q.1 - (k-1) * c.M) = q.1 by omega]; exact x1

/-- The search tree of the keys, one insertion for each. -/
def insK {Y τ : ℕ} (Dc : Dict Y τ) : List ℕ → Dc.δ → Steps Dc.δ
  | [], d => do tick; return d
  | x :: l, d => do
    tick
    let e ← Dc.ins d x
    insK Dc l e

theorem insK_spec {Y τ : ℕ} (Dc : Dict Y τ) : ∀ (l : List ℕ) (t : Finset ℕ) (d : Dc.δ), (∀ x ∈ l, x ≤ Y) → Dc.rep t d →
    Dc.rep (l.toFinset ∪ t) (insK Dc l d).val ∧ (insK Dc l d).cost ≤ (τ + 1) * l.length + 1 := by
  intro l; induction l with
  | nil => intro t d _ h; exact ⟨by rw [List.toFinset_nil, empty_union]; exact h, by simp [insK]⟩
  | cons x l ih =>
    intro t d hl h
    obtain ⟨u1, u2⟩ := Dc.ins_ok h x (by have := hl x List.mem_cons_self; omega)
    obtain ⟨v1, v2⟩ := ih (insert x t) _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) u1
    rw [insK]; simp only [val_bind, cost_bind, cost_tick]
    refine ⟨?_, by rw [List.length_cons, mul_add]; omega⟩
    have : (x :: l).toFinset ∪ t = l.toFinset ∪ insert x t := by rw [List.toFinset_cons, insert_union, union_insert]
    rw [this]; exact v1

/-- `T₀(x,z)` from the static structure. -/
def readT (I : Ker) (x z : ℕ) : Steps ℕ := do
  let t ← kerAt I x z
  return t.toNat

/-- **The plan of a copy: all of `Build` except the trees.** -/
def planP {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} (B : ScoreBuild Sc u) (χ : Fin Q → ℕ) (a : Array (Option ℤ)) (k : ℕ) :
    Steps (List (List (PWin Q Sc.σ1 Sc.σ2)) × Dc.δ) := do
  let L ← ptsL c.n c.U a ((k-1) * c.M) c.M 1
  let w ← mapL Prod.snd L
  let I ← kerBuild w
  let m ← lenL L
  let K ← Charges.msortS (fun a b => decide (a.2 ≤ b.2)) m L
  let ks ← insK Dc w Dc.nil
  let pd ← powS (800 * c.S) (800 * c.S) 1
  let G ← scalesL B χ (readT I) K (c.M + 1) c.S pd
  return (G, ks)

/-- The price of a plan. -/
def planPrice (Q u M Y τ : ℕ) : ℕ := (M + 1) * (300 * LL Y ^ 2 + 12 * DynLIS.CubeOuter.lg M + τ + 810) + (Nat.log 2 M + 1) * (rowPrice Q u M Y (300 * LL Y) + 1)

/-- **`Build` of a copy without its trees, on the array**: windows, rows, ranks, layers, first structures, keys. -/
theorem planP_spec {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} (B : ScoreBuild Sc u) (hS : 1 ≤ c.S) {χ : Fin Q → ℕ} {a : Array (Option ℤ)} {k : ℕ} (hA : Small c.n c.U A)
    (ha : Cells c A a) (hk : 1 ≤ k) :
    (∀ f, IsPlan (viewOf c.S c.M c.Y χ [blk c.M (pts c.n c.U A) k] (blk c.M (pts c.n c.U A) k) f) Sc (planP (Dc := Dc) B χ a k).val.1) ∧
    Dc.rep (Hist.keys [blk c.M (pts c.n c.U A) k]) (planP (Dc := Dc) B χ a k).val.2 ∧ (planP (Dc := Dc) B χ a k).cost ≤ planPrice Q u c.M c.Y τ := by
  classical
  have hP := isPts_block hS hA hk
  have hY : 1 ≤ c.Y := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hSM : c.S ≤ c.M := by change c.S ≤ c.S ^ 2; rw [pow_two]; exact Nat.le_mul_of_pos_left _ hS
  obtain ⟨-, l2, l3, l4⟩ := ptsL_spec (A := A) ha ((k-1) * c.M) c.M 1 le_rfl
  have l5 := ptsL_block ha hk
  unfold planP planPrice
  simp only [val_bind, cost_bind, val_pure, cost_pure, val_mapL, cost_mapL, val_lenL, cost_lenL]
  generalize ptsL c.n c.U a ((k-1) * c.M) c.M 1 = L at *
  generalize blk c.M (pts c.n c.U A) k = P at *
  obtain ⟨w1, w2⟩ := isWord_keys hP l2 l5
  obtain ⟨i1, i2⟩ := lem_static _ w1 c.Y w2
  have mP : ∀ p ∈ L.val, p ∈ P := fun p hp => by rw [← l5]; exact List.mem_toFinset.2 hp
  obtain ⟨s1, s2, s3, s4⟩ := sort_by Prod.snd L.val (fun a ha b hb e => hP.inj_key a (mP a ha) b (mP b hb) e) l2.nodup l3
  obtain ⟨k1, k2⟩ := insK_spec Dc (L.val.map Prod.snd) ∅ Dc.nil w2 Dc.nil_ok
  have hc : Nat.clog 2 (800 * c.S) ≤ 800 * c.S := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  obtain ⟨p1, p2⟩ := powS_spec (800 * c.S) (800 * c.S) 0 (Nat.zero_le _) (by omega)
  rw [List.length_map] at i1 k2
  have hr : ReadsT c.M c.Y P (readT (kerBuild (L.val.map Prod.snd)).val) (300 * LL c.Y) := fun x z h1 h2 => by
    obtain ⟨j1, j2⟩ := i2 x z h1 h2
    simp only [readT, val_bind, cost_bind, val_pure, cost_pure, add_zero]
    refine ⟨?_, j2⟩
    rw [j1, T_transfer_plan hP l2 l5 h1, Int.toNat_natCast]
  generalize Charges.msortS (fun a b : ℕ × ℕ => decide (a.2 ≤ b.2)) L.val.length L.val = K at *
  have hK : ByKey K.val := s1
  have hKP : K.val.toFinset = P := by rw [← l5]; ext p; rw [List.mem_toFinset, List.mem_toFinset, s2]
  generalize kerBuild (L.val.map Prod.snd) = I at *
  have ek : Hist.keys [P] = P.image Prod.snd := by simp [Hist.keys]
  have row := fun (f : ℕ → ℕ) D (hD : IsScale c.S c.M D) => rowP_spec (C := viewOf c.S c.M c.Y χ [P] P f) (Sc := Sc) B hS hY rfl hP ek hr hK hKP hD
  have e0 : (powS (800 * c.S) (800 * c.S) 1).val = PD (c.S * 2 ^ 0) := by rw [pow_zero, mul_one]; exact p1
  have p2' : (powS (800 * c.S) (800 * c.S) 1).cost ≤ Nat.clog 2 (800 * c.S) - 0 + 1 := p2
  obtain ⟨g1, g2, g3, g4⟩ := scalesL_spec (rt := readT I.val) B χ K.val hS (R := rowPrice Q u c.M c.Y (300 * LL c.Y)) (fun D hD => (row (fun _ => 0) D hD).2) (c.M + 1) 0
    (by have := Nat.log_le_self 2 c.M; omega)
  rw [← e0, pow_zero, mul_one] at g1 g2 g3 g4
  refine ⟨fun f => ⟨g3, fun l hl => ?_, fun D hD => ?_⟩, ?_, ?_⟩
  · obtain ⟨D, hD, rfl⟩ := g1 l hl; exact ⟨D, hD, (row f D hD).1⟩
  · obtain ⟨i, rfl, hi⟩ := hD
    exact ⟨_, g2 i (Nat.zero_le _) hi, (row f _ ⟨i, rfl, hi⟩).1⟩
  · rw [union_empty] at k1
    rw [ek]
    have : (L.val.map Prod.snd).toFinset = P.image Prod.snd := by rw [← l5]; ext x; simp
    rw [← this]; exact k1
  · have z1 : 300 * (L.val.length + 1) * LL c.Y ^ 2 ≤ (c.M + 1) * (300 * LL c.Y ^ 2) := by
      rw [show (c.M + 1) * (300 * LL c.Y ^ 2) = 300 * (c.M + 1) * LL c.Y ^ 2 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have z2 : 12 * DynLIS.CubeOuter.lg c.M * L.val.length ≤ (c.M + 1) * (12 * DynLIS.CubeOuter.lg c.M) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have z3 : (τ + 1) * L.val.length ≤ (c.M + 1) * (τ + 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have e : (c.M + 1) * (300 * LL c.Y ^ 2 + 12 * DynLIS.CubeOuter.lg c.M + τ + 810) =
      (c.M + 1) * (300 * LL c.Y ^ 2) + (c.M + 1) * (12 * DynLIS.CubeOuter.lg c.M) + (c.M + 1) * (τ + 1) + 809 * (c.M + 1) := by ring
    rw [e]
    simp only [Nat.sub_zero] at g4 p2'
    omega

/-- **The program for the contract `Planner`.** -/
def planner {Sc : Scores c.S c.M c.Y τ b1 b2} (B : ScoreBuild Sc u) (Dc : Dict c.Y τ) (Q : ℕ) (hS : 1 ≤ c.S) : Planner c Q Sc Dc (planPrice Q u c.M c.Y τ) where
  plan χ a k := planP B χ a k
  ok := fun hA ha k1 _ => planP_spec B hS hA ha k1

end RangeLIS.PaperText.Cube
