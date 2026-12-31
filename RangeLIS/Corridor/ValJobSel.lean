module

public import RangeLIS.Corridor.ValJobRuns
public import RangeLIS.Corridor.FrozenVal
public import RangeLIS.SqrtAlgBal

/-!
# The tree over the runs of a weighted box

`F i z` is the score of the end `z` for the start `i` with its weight. The invariant `SelOK t lo hi`: for every start `i ≤ hi`,
`pick i` is a run of the list and contains the least best end in `max i lo, …, hi`. `mkSel_ok`: the counted construction makes such
a tree; the switch is monotone by the exchange inequality of `T u` alone.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V1

open Steps

/-! ### Best answers over a set of ends -/

/-- `o` is the best value of `g` on the places in `P` with the least best place; `none` if there is no place. -/
def BestOn (g : ℕ → ℤ) (P : ℕ → Prop) : Option (ℤ × ℕ) → Prop
  | none => ∀ z, ¬ P z
  | some p => P p.2 ∧ p.1 = g p.2 ∧ ∀ z, P z → g z < g p.2 ∨ (g z = g p.2 ∧ p.2 ≤ z)

theorem pick_iff {g : ℕ → ℤ} {lo hi : ℕ} : ∀ {o : Option (ℤ × ℕ)}, Pick g lo hi o ↔ BestOn g (fun z => lo ≤ z ∧ z ≤ hi) o
  | none => ⟨fun h z hz => by have h : hi < lo := h; omega, fun h => by
      change hi < lo
      by_contra hc
      exact h lo ⟨le_rfl, by omega⟩⟩
  | some p => by
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, h4, fun z hz => ?_⟩
      rcases Nat.lt_or_ge z p.2 with c | c
      · exact .inl (h3 z hz.1 c)
      · rcases lt_or_eq_of_le (h2 z hz.1 hz.2) with d | d
        · exact .inl d
        · exact .inr ⟨d, c⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, fun t a b => ?_, fun t a b => ?_⟩, h2⟩
      · rcases h3 t ⟨a, b⟩ with d | d
        · exact d.le
        · exact d.1.le
      · rcases h3 t ⟨a, b.le.trans h1.2⟩ with d | d
        · exact d
        · omega

theorem BestOn.congr {g g' : ℕ → ℤ} {P P' : ℕ → Prop} {o : Option (ℤ × ℕ)} (h : BestOn g P o) (hP : ∀ z, P z ↔ P' z)
    (hg : ∀ z, P z → g z = g' z) : BestOn g' P' o := by
  cases o with
  | none => exact fun z hz => h z ((hP z).2 hz)
  | some p =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨(hP _).1 h1, h2.trans (hg _ h1), fun z hz => ?_⟩
    have hz' := (hP z).2 hz
    rw [← hg z hz', ← hg _ h1]
    exact h3 z hz'

/-- An offset. -/
theorem BestOn.add {g : ℕ → ℤ} {P : ℕ → Prop} {o : Option (ℤ × ℕ)} (h : BestOn g P o) (c : ℤ) :
    BestOn (fun z => g z + c) P (o.map fun p => (p.1 + c, p.2)) := by
  cases o with
  | none => exact h
  | some p =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, by simp only [h2], fun z hz => ?_⟩
    have := h3 z hz
    simp only
    omega

/-- The better of two answers is the answer for both sets together. -/
theorem better_ok {g : ℕ → ℤ} {P Q : ℕ → Prop} : ∀ {o o' : Option (ℤ × ℕ)}, BestOn g P o → BestOn g Q o' →
    BestOn g (fun z => P z ∨ Q z) (better o o')
  | none, _, h, h' => h'.congr (fun z => ⟨.inr, fun hz => hz.resolve_left (h z)⟩) fun _ _ => rfl
  | some p, none, h, h' => BestOn.congr (o := some p) h (fun z => ⟨.inl, fun hz => hz.resolve_right (h' z)⟩) fun _ _ => rfl
  | some p, some q, h, h' => by
    obtain ⟨a1, a2, a3⟩ := h
    obtain ⟨b1, b2, b3⟩ := h'
    simp only [better]
    split_ifs with hc
    · refine ⟨.inr b1, b2, fun z hz => ?_⟩
      rcases hz with hz | hz
      · have := a3 z hz; omega
      · exact b3 z hz
    · refine ⟨.inl a1, a2, fun z hz => ?_⟩
      rcases hz with hz | hz
      · exact a3 z hz
      · have := b3 z hz; omega

/-! ### The invariant -/

section Tree

variable (δ : ℕ → ℤ) (R : List Run) (F : ℕ → ℕ → ℤ) (y : ℕ)

/-- A run of the list, before `y`, on which the offset `δ` is its value. -/
def RunOK (r : Run) : Prop := r ∈ R ∧ r.hi ≤ y ∧ ∀ z, r.lo ≤ z → z ≤ r.hi → δ z = r.val

/-- `r` is a run inside `lo, …, hi` and contains the least best end for the start `i`. -/
def PickOK (r : Run) (i lo hi : ℕ) : Prop :=
  RunOK δ R y r ∧ lo ≤ r.lo ∧ r.hi ≤ hi ∧ ∃ z, IsLeast (F i) (max i lo) hi z ∧ r.lo ≤ z ∧ z ≤ r.hi

/-- The tree over the runs of `lo, …, hi` is right. -/
def SelOK : Sel → ℕ → ℕ → Prop
  | .one r, lo, hi => r.lo = lo ∧ r.hi = hi ∧ lo ≤ hi ∧ RunOK δ R y r
  | .two cut l h a b, lo, hi => l = lo ∧ h = hi ∧ (∃ m, lo ≤ m ∧ m < hi ∧ SelOK a lo m ∧ SelOK b (m + 1) hi) ∧
      ∀ i ≤ hi, PickOK δ R F y ((Sel.two cut l h a b).pick i).val i lo hi

variable {δ R F y}

theorem SelOK.lo_eq : ∀ {t : Sel} {lo hi : ℕ}, SelOK δ R F y t lo hi → t.lo = lo
  | .one _, _, _, h => h.1
  | .two .., _, _, h => h.1

theorem SelOK.hi_eq : ∀ {t : Sel} {lo hi : ℕ}, SelOK δ R F y t lo hi → t.hi = hi
  | .one _, _, _, h => h.2.1
  | .two .., _, _, h => h.2.1

theorem SelOK.pick : ∀ {t : Sel} {lo hi : ℕ}, SelOK δ R F y t lo hi → ∀ i ≤ hi, PickOK δ R F y (t.pick i).val i lo hi
  | .one r, lo, hi, h, i, hi' => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨z, hz⟩ := exists_isLeast (F i) (show max i lo ≤ hi by omega)
    have := hz.1
    exact ⟨h4, h1.ge, h2.le, z, hz, by change r.lo ≤ z; omega, by change z ≤ r.hi; omega⟩
  | .two .., _, _, h, i, hi' => h.2.2.2 i hi'

/-! ### One run -/

variable {u w : Word}

/-- The scores of a weighted box. -/
def score (u w : Word) (y : ℕ) (δ : ℕ → ℤ) (i z : ℕ) : ℤ := T u i z + (T w z y + δ z)

theorem runBest_ok (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) {i lo hi : ℕ} {r : Run} (hr : RunOK δ R y r)
    (h : max (max lo r.lo) i ≤ min hi r.hi) :
    Pick (score u w y δ i) (max (max lo r.lo) i) (min hi r.hi) (some (runBest (splitBuild u w).val y i r lo hi).val) := by
  obtain ⟨-, h2, h3⟩ := hr
  have e : min (min hi r.hi) y = min hi r.hi := by omega
  obtain ⟨s1, s2⟩ := splitBest_val' hu hw (x := i) (y := y) (lo := max lo r.lo) (hi := min hi r.hi) (by omega)
  rw [e] at s1 s2
  simp only [runBest, val_bind, val_pure]
  generalize (splitBest (splitBuild u w).val i y (max lo r.lo) (min hi r.hi)).val = p at s1 s2
  have hs : ∀ t, max (max lo r.lo) i ≤ t → t ≤ min hi r.hi → score u w y δ i t = T u i t + T w t y + r.val := fun t a b => by
    rw [score, h3 t (by omega) (by omega)]; ring
  refine ⟨s2.shift (c := r.val) hs, ?_⟩
  simp only
  rw [hs _ s2.1.1 s2.1.2, s1, s2.opt_eq]

/-- The best end in the picked run is the best end of the whole interval. -/
theorem runBest_pick (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) {i lo hi L H : ℕ} {r : Run}
    (h : PickOK δ R (score u w y δ) y r i L H) (h1 : lo ≤ r.lo) (h2 : r.hi ≤ hi) :
    Pick (score u w y δ i) (max i L) H (some (runBest (splitBuild u w).val y i r lo hi).val) := by
  obtain ⟨hr, h3, h4, z, hz, h5, h6⟩ := h
  have hz1 := hz.1
  have hp := runBest_ok (lo := lo) (hi := hi) (i := i) hu hw hr (by omega)
  have hz' := hz.restrict (g := score u w y δ i) (lo' := max (max lo r.lo) i) (hi' := min hi r.hi) (by omega) (by omega) (by omega)
    (by omega) fun _ _ _ => rfl
  have e := hz'.unique hp.1
  exact ⟨e ▸ hz, hp.2⟩

/-! ### A node -/

theorem node_ok (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) {a b : Sel} {lo m hi : ℕ} (hlm : lo ≤ m) (hmh : m < hi)
    (ha : SelOK δ R (score u w y δ) y a lo m) (hb : SelOK δ R (score u w y δ) y b (m + 1) hi) :
    SelOK δ R (score u w y δ) y
      (.two (TreeAlg.searchS (selBeats (splitBuild u w).val y a b) 0 (a.hi + 1)).val a.lo b.hi a b) lo hi := by
  refine ⟨ha.lo_eq, hb.hi_eq, ⟨m, hlm, hmh, ha, hb⟩, ?_⟩
  rw [searchS_val, ha.hi_eq]
  set f := score u w y δ with hf
  set P : ℕ → Bool := fun i => (selBeats (splitBuild u w).val y a b i).val with hP
  -- the test compares the least best ends of the two sides
  have hP' : ∀ i ≤ m, ∀ z z', IsLeast (f i) (max i lo) m z → IsLeast (f i) (m + 1) hi z' → (P i = true ↔ f i z < f i z') := by
    intro i hi z z' hz hz'
    have p1 := runBest_pick hu hw (ha.pick i hi) le_rfl le_rfl
    have p2 := runBest_pick hu hw (hb.pick i (by omega)) le_rfl le_rfl
    rw [show max i (m + 1) = m + 1 by omega] at p2
    rw [hz.unique p1.1, hz'.unique p2.1, hf, ← p1.2, ← p2.2]
    simp only [hP, selBeats, val_bind, val_pure, decide_eq_true_eq]
  have hmono : ∀ i i', 0 ≤ i → i ≤ i' → i' < m + 1 → P i = true → P i' = true := by
    intro i i' _ h1 h2 hp
    obtain ⟨z, hz⟩ := exists_isLeast (f i) (show max i lo ≤ m by omega)
    obtain ⟨z', hz'⟩ := exists_isLeast (f i) (show m + 1 ≤ hi by omega)
    obtain ⟨t, ht⟩ := exists_isLeast (f i') (show max i' lo ≤ m by omega)
    obtain ⟨t', ht'⟩ := exists_isLeast (f i') (show m + 1 ≤ hi by omega)
    rw [hP' i (by omega) z z' hz hz'] at hp
    rw [hP' i' (by omega) t t' ht ht']
    have := hz'.1
    have := ht.1
    have e1 := hz.2.1 t (by omega) (by omega)
    have e2 := ht'.2.1 z' (by omega) (by omega)
    have e3 := hu.swap h1 (show i' ≤ t by omega) (show t ≤ z' by omega)
    simp only [hf, score] at hp e1 e2 ⊢
    omega
  obtain ⟨-, q2, q3, q4⟩ := bsearch_spec P (Nat.zero_le (m + 1)) hmono
  change ∀ i ≤ hi, PickOK δ R f y ((Sel.two (bsearch P 0 (m + 1)).1 a.lo b.hi a b).pick i).val i lo hi
  generalize (bsearch P 0 (m + 1)).1 = cut at q2 q3 q4
  intro i hi'
  simp only [Sel.pick, val_bind, val_ite]
  rcases Nat.lt_or_ge m i with hmi | him
  · rw [ite_eq_right (by omega)]
    obtain ⟨c1, c2, c3, z, c4, c5⟩ := hb.pick i hi'
    rw [show max i (m + 1) = max i lo by omega] at c4
    exact ⟨c1, by omega, c3, z, c4, c5⟩
  · obtain ⟨c1, c2, c3, z, c4, c5⟩ := ha.pick i him
    obtain ⟨d1, d2, d3, z', d4, d5⟩ := hb.pick i hi'
    rw [show max i (m + 1) = m + 1 by omega] at d4
    have hj := c4.join d4
    have hc := hP' i him z z' c4 d4
    split_ifs with hcut
    · rw [q4 i (Nat.zero_le _) hcut] at hc
      rw [ite_eq_right (fun h => by simpa using hc.2 h)] at hj
      exact ⟨c1, c2, by omega, z, hj, c5⟩
    · rw [ite_eq_left (hc.1 (hmono _ i (Nat.zero_le _) (by omega) (by omega) (q3 (by omega))))] at hj
      exact ⟨d1, by omega, d3, z', hj, d5⟩

/-! ### The tree -/

/-- The first `k + 1` runs and the others. -/
theorem sh_split {g : ℕ → ℤ} {hi : ℕ} : ∀ (k : ℕ) {r : Run} {l : List Run} {lo : ℕ}, Sh g (r :: l) lo hi →
    ∃ m, lo ≤ m ∧ Sh g ((r :: l).take (k + 1)) lo m ∧ Sh g ((r :: l).drop (k + 1)) (m + 1) hi
  | 0, r, l, lo, h => ⟨r.hi, h.2.1, ⟨h.1, h.2.1, h.2.2.1, rfl⟩, h.2.2.2⟩
  | k + 1, r, [], lo, h => ⟨r.hi, h.2.1, ⟨h.1, h.2.1, h.2.2.1, rfl⟩, h.2.2.2⟩
  | k + 1, r, s :: l, lo, h => by
    obtain ⟨m, h1, h2, h3⟩ := sh_split k h.2.2.2
    exact ⟨m, by have := h.2.1; omega, ⟨h.1, h.2.1, h.2.2.1, h2⟩, h3⟩

theorem mkSel_ok (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) {g : ℕ → ℤ} : ∀ (fuel : ℕ) (rs : List Run) (lo hi : ℕ),
    rs.length ≤ 2 ^ fuel → Sh g rs lo hi → lo ≤ hi → (∀ r ∈ rs, RunOK δ R y r) →
    SelOK δ R (score u w y δ) y (mkSel (splitBuild u w).val y (fuel + 1) rs).val lo hi := by
  intro fuel
  induction fuel with
  | zero =>
    intro rs lo hi h1 h2 h3 h4
    match rs, h1, h2, h4 with
    | [], _, h2, _ => have h2 : lo = hi + 1 := h2; omega
    | [r], _, h2, h4 =>
      have h5 : r.hi + 1 = hi + 1 := h2.2.2.2
      exact ⟨h2.1, by omega, h3, h4 r List.mem_cons_self⟩
    | r :: s :: l, h1, _, _ => simp at h1
  | succ fuel ih =>
    intro rs lo hi h1 h2 h3 h4
    match rs, h1, h2, h4 with
    | [], _, h2, _ => have h2 : lo = hi + 1 := h2; omega
    | [r], _, h2, h4 =>
      have h5 : r.hi + 1 = hi + 1 := h2.2.2.2
      exact ⟨h2.1, by omega, h3, h4 r List.mem_cons_self⟩
    | r :: s :: l, h1, h2, h4 =>
      rw [mkSel]
      simp only [val_bind, val_lenL, val_takeL, val_dropL, val_pure]
      rw [pow_succ] at h1
      obtain ⟨k, hk⟩ : ∃ k, (r :: s :: l).length / 2 = k + 1 := ⟨(r :: s :: l).length / 2 - 1, by
        simp only [List.length_cons]; omega⟩
      obtain ⟨m, m1, m2, m3⟩ := sh_split k h2
      have hlt : m < hi := by
        have hd : ((r :: s :: l).drop (k + 1)).length ≠ 0 := by rw [List.length_drop]; simp only [List.length_cons] at hk ⊢; omega
        generalize (r :: s :: l).drop (k + 1) = d at m3 hd
        cases d with
        | nil => simp at hd
        | cons c d => have := m3.2.1; have := m3.2.2.2.le_succ; omega
      rw [hk]
      exact node_ok hu hw m1 hlt
        (ih _ _ _ (by rw [List.length_take]; omega) m2 m1 fun c hc => h4 c (List.mem_of_mem_take hc))
        (ih _ _ _ (by rw [List.length_drop]; omega) m3 hlt fun c hc => h4 c (List.mem_of_mem_drop hc))

end Tree

end RangeLIS.Corridor.Alg.V1
