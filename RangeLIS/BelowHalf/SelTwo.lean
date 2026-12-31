module

public import RangeLIS.BelowHalf.SelRead

/-!
# Part 4, the shared cold selector: two stages, `twoGood`

The type `Two` has two trees, not a tree of trees: the readers of the second tree ask the first one, and the readers of the first one ask only the matrices that are given. So
the two prices are composed once, and there is no chain of calls that grows.

* `second_family`: the maxima `C` of the first stage are again a family of names; a name begins at the first mark of its first site. A name without a site here has **no** mark
  (`low2` answers `p1 + 1`): the first mark of its start would be wrong.
* `second_reads`: the readers of the second stage are right, at the price of one question to the first.
* `sites_right`: the extreme sites of the product through all marks are extreme sites at the extreme best marks, by `least_mono` and `greatest_mono`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock.K3 (Cheap)

variable {B : Frame2} {L : Layer} {F A M C D : PMat} {lo up ad : ℤ → ℤ} {n κ : ℕ} {i x : ℤ}

/-! ### Small facts -/

theorem upto_does (b : ℤ) : ∀ (k : ℕ) (a : ℤ), (b + 1 - a).toNat = k → (upto b a).val.Pairwise (· < ·) ∧ (∀ e, e ∈ (upto b a).val ↔ a ≤ e ∧ e ≤ b) ∧
    (upto b a).val.length = k ∧ (upto b a).cost ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro a h
    rw [upto]
    simp only [show ¬ a ≤ b by omega, if_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨List.Pairwise.nil, fun e => by simp only [List.not_mem_nil, false_iff]; omega, rfl, le_rfl⟩
  | succ k ih =>
    intro a h
    obtain ⟨h1, h2, h3, h4⟩ := ih (a + 1) (by omega)
    rw [upto]
    simp only [show a ≤ b by omega, if_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    refine ⟨List.pairwise_cons.2 ⟨fun e he => by have := (h2 e).1 he; omega, h1⟩, fun e => ?_, by rw [List.length_cons, h3], by omega⟩
    rw [List.mem_cons, h2]; omega

/-- All sites. -/
theorem win_within {A : PMat} {a b : ℤ} (h : ∀ z, A.ok x z → a ≤ z ∧ z ≤ b) {z : ℤ} : Win (within A a b) x z ↔ Win A x z := by
  have ok : ∀ z, (within A a b).ok x z ↔ A.ok x z := fun z => by
    simp only [within, PMat.only, true_and]; exact ⟨fun h => h.2, fun h' => ⟨h z h', h'⟩⟩
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(ok z).1 h1, fun w hw => h2 w ((ok w).2 hw)⟩
  · rintro ⟨h1, h2⟩; exact ⟨(ok z).2 h1, fun w hw => h2 w ((ok w).1 hw)⟩

theorem answer_all {A : PMat} {a b : ℤ} (h : ∀ z, A.ok x z → a ≤ z ∧ z ≤ b) {o : Option (ℤ × ℤ × ℤ)} (ho : IsAnswer (within A a b) x o) : IsAnswer A x o := by
  match o with
  | none => exact fun z hz => ho z (by simpa only [within, PMat.only, true_and] using ⟨h z hz, hz⟩)
  | some (v, l, g) =>
    obtain ⟨⟨z, z1, z2⟩, ⟨l1, l2⟩, g1, g2⟩ := ho
    exact ⟨⟨z, (win_within h).1 z1, z2⟩, ⟨(win_within h).1 l1, fun w hw => l2 w ((win_within h).2 hw)⟩, (win_within h).1 g1, fun w hw => g2 w ((win_within h).2 hw)⟩

/-! ### The second stage is a family -/

/-- The first mark of a name. -/
def firstMark (B : Frame2) (lo up : ℤ → ℤ) (i : ℤ) : ℤ := if max (lo i) B.s0 ≤ B.s1 then up (max (lo i) B.s0) else B.p1 + 1

section second

variable (H : Family B.one F A lo up) (H2 : Family2 B M ad) (hu : ∀ z, B.s0 ≤ z → z ≤ B.s1 → B.p0 ≤ up z ∧ up z ≤ B.p1 + 1) (hC : IsProd F A C)
include H H2 hu hC

omit H2 in
theorem second_ok (i p : ℤ) : C.ok i p ↔ (B.n0 ≤ i ∧ i ≤ B.n1) ∧ (B.p0 ≤ p ∧ p ≤ B.p1) ∧ firstMark B lo up i ≤ p := by
  rw [(hC i p).1]
  simp only [H.okF, H.okM, Frame2.one, firstMark]
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, -, h4, h5⟩
    have a := H.ad_mono (max (lo i) B.s0) z (show B.s0 ≤ _ by omega) (by omega) h2.2
    have b := hu (max (lo i) B.s0) (by omega) (by omega)
    rw [if_pos (by omega)]
    exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    split_ifs at h3 with h
    · exact ⟨max (lo i) B.s0, ⟨h1, by omega, by omega⟩, by omega, h3, h2.2⟩
    · omega

theorem second_family : Family B.two C M (firstMark B lo up) ad where
  okF := second_ok H hu hC
  okM := H2.okM
  lo_mono i k h1 h2 h3 := by
    have a := H.lo_mono i k h1 h2 h3
    unfold firstMark
    split_ifs with h h' h'
    · exact H.ad_mono _ _ (show B.s0 ≤ _ by omega) (by omega) h'
    · exact (hu _ (by omega) h).2
    · omega
    · exact le_rfl
  ad_mono := H2.ad_mono
  incF := hC.inc H.incF H.incM
  incM := H2.incM

omit H2 in
theorem second_reads (hs : B.s0 ≤ B.s1) (R : L.Reads κ B F A M lo up ad) {T : Tree} {K : ℕ} (hT : Right L.src1 B.one T F A K) :
    (L.src2 B T).Reads (K + 2 * κ) B.two C M (firstMark B lo up) ad where
  F i p h := by
    obtain ⟨h1, h2, -⟩ := (second_ok H hu hC i p).1 h
    obtain ⟨-, a, b⟩ := hT i p B.s0 B.s1 h1.1 h1.2 h2.2
    have best := (hC i p).2 h
    simp only [Layer.src2, val_bind, val_pure, cost_bind, cost_pure]
    generalize T.best L.src1 B.one i p B.s0 B.s1 = o at a b
    refine ⟨?_, by omega⟩
    have wi : ∀ z, (offer F A i).ok p z → B.s0 ≤ z ∧ z ≤ B.s1 := fun z hz => ((H.okF i z).1 hz.1).2.1
    obtain ⟨z, hz, e⟩ := id best
    match e' : o.val with
    | none => rw [e'] at a; exact absurd ((win_within wi).2 hz).1 (a z)
    | some v =>
      rw [e'] at a
      obtain ⟨w, w1, w2⟩ := a
      exact Best.eq ⟨w, (win_within wi).1 w1, w2⟩ best
  M p x h := ⟨(R.M p x h).1, (R.M p x h).2.trans (by omega)⟩
  low i h1 h2 := by
    obtain ⟨a, b⟩ := R.one.low i h1 h2
    simp only [Layer.src2, Layer.low2, val_bind, cost_bind, val_ite, cost_ite, val_pure, cost_pure, firstMark]
    simp only [Layer.src1] at a b
    rw [a]
    split_ifs with h
    · obtain ⟨c, d⟩ := R.one.adm (max (lo i) B.s0) (show B.s0 ≤ _ by omega) h
      simp only [Layer.src1] at c d
      exact ⟨c, by omega⟩
    · exact ⟨rfl, by omega⟩
  adm p h1 h2 := ⟨(R.adm p h1 h2).1, (R.adm p h1 h2).2.trans (by omega)⟩

/-! ### The extreme sites -/

omit H2 hu in
/-- `D` through its marks: a site is best for `F` and `D` iff it is best at some best mark. -/
theorem best_sites (hD : IsProd A M D) {v : ℤ} (hv : Best (offer C M i) x v) : Best (offer F D i) x v ∧
    ∀ z, Win (offer F D i) x z ↔ ∃ p, Win (offer C M i) x p ∧ Win (offer F A i) p z := by
  -- one way through a site and a mark
  have way : ∀ z p, F.ok i z → A.ok z p → M.ok p x → F.val i z + A.val z p + M.val p x ≤ v := fun z p h1 h2 h3 => by
    have c := (hC i p).1.2 ⟨z, h1, h2⟩
    have a := ((hC i p).2 c).le (z := z) ⟨h1, h2⟩
    have b := hv.le (z := p) ⟨c, h3⟩
    simp only [offer] at a b; omega
  have through : ∀ z, F.ok i z → D.ok z x → ∃ p, (A.ok z p ∧ M.ok p x) ∧ D.val z x = A.val z p + M.val p x := fun z h1 h2 => by
    obtain ⟨p, hp, e⟩ := (hD z x).2 h2
    exact ⟨p, hp.1, e.symm⟩
  have up : ∀ z, (offer F D i).ok x z → (offer F D i).val x z ≤ v := fun z ⟨h1, h2⟩ => by
    obtain ⟨p, hp, e⟩ := through z h1 h2
    have := way z p h1 hp.1 hp.2
    simp only [offer]; omega
  have hit : ∀ p z, Win (offer C M i) x p → Win (offer F A i) p z → (offer F D i).ok x z ∧ (offer F D i).val x z = v := fun p z hp hz => by
    have e1 := hp.best.eq hv
    have e2 := hz.best.eq ((hC i p).2 hp.1.1)
    have d := (hD z x).1.2 ⟨p, hz.1.2, hp.1.2⟩
    have g := ((hD z x).2 d).le (z := p) ⟨hz.1.2, hp.1.2⟩
    have u := up z ⟨hz.1.1, d⟩
    simp only [offer] at e1 e2 g u ⊢
    exact ⟨⟨hz.1.1, d⟩, by omega⟩
  obtain ⟨p, hp, -⟩ := id hv
  obtain ⟨z, hz, -⟩ := (hC i p).2 hp.1.1
  have hz' := hit p z hp hz
  refine ⟨⟨z, ⟨hz'.1, fun w hw => (up w hw).trans hz'.2.ge⟩, hz'.2⟩, fun w => ⟨fun hw => ?_, fun ⟨q, hq, hw⟩ => ?_⟩⟩
  · obtain ⟨q, ⟨q1, q2⟩, e⟩ := through w hw.1.1 hw.1.2
    have g := hw.2 z hz'.1
    rw [hz'.2] at g
    have c := (hC i q).1.2 ⟨w, hw.1.1, q1⟩
    have a := ((hC i q).2 c).le (z := w) ⟨hw.1.1, q1⟩
    have b := hv.le (z := q) ⟨c, q2⟩
    refine ⟨q, ⟨⟨c, q2⟩, fun r hr => (hv.le hr).trans ?_⟩, ⟨hw.1.1, q1⟩, fun r hr => ?_⟩
    · simp only [offer] at a b g ⊢; omega
    · have := ((hC i q).2 c).le hr
      simp only [offer] at a b g this ⊢; omega
  · obtain ⟨h1, h2⟩ := hit q w hq hw
    exact ⟨h1, fun r hr => (up r hr).trans h2.ge⟩

theorem sites_right (hD : IsProd A M D) (hs : B.s0 ≤ B.s1) {T : Two} {K K' : ℕ} (h1 : Right L.src1 B.one T.one F A K) (h2 : Right (L.src2 B T.one) B.two T.two C M K')
    (i1 : B.n0 ≤ i) (i2 : i ≤ B.n1) (hx : x ≤ B.x1) : IsAnswer (offer F D i) x (T.sites L B i x).val ∧ (T.sites L B i x).cost ≤ K' + 2 * K := by
  obtain ⟨⟨a, b⟩, -⟩ := h2 i x B.p0 B.p1 i1 i2 hx
  have a := answer_all (A := offer C M i) (fun p hp => ((second_ok H hu hC i p).1 hp.1).2.1) a
  simp only [Two.sites, Two.read, val_bind, cost_bind]
  generalize T.two.read (L.src2 B T.one) B.two i x B.p0 B.p1 = r at a b
  match e : r.val with
  | none =>
    rw [e] at a
    refine ⟨fun z hz => ?_, by simp only [cost_pure]; omega⟩
    obtain ⟨p, hp1, hp2⟩ := (hD z x).1.1 hz.2
    exact a p ⟨(hC i p).1.2 ⟨z, hz.1, hp1⟩, hp2⟩
  | some (v, p, q) =>
    rw [e] at a
    obtain ⟨bst, ⟨p1, p2⟩, q1, q2⟩ := a
    obtain ⟨bst', win⟩ := best_sites H hC hD bst
    have inc := offer_inc (F := F) H.incM i
    have rd : ∀ p, Win (offer C M i) x p → ∃ u l g, (T.one.read L.src1 B.one i p B.s0 B.s1).val = some (u, l, g) ∧ Least (offer F A i) p l ∧ Greatest (offer F A i) p g ∧
        (T.one.read L.src1 B.one i p B.s0 B.s1).cost ≤ K := fun p hp => by
      have hp' := (second_ok H hu hC i p).1 hp.1.1
      obtain ⟨⟨c, d⟩, -⟩ := h1 i p B.s0 B.s1 i1 i2 hp'.2.1.2
      have c := answer_all (A := offer F A i) (fun z hz => ((H.okF i z).1 hz.1).2.1) c
      obtain ⟨z, hz, -⟩ := (hC i p).2 hp.1.1
      match e' : (T.one.read L.src1 B.one i p B.s0 B.s1).val with
      | none => rw [e'] at c; exact absurd hz.1 (c z)
      | some (u, l, g) => rw [e'] at c; exact ⟨u, l, g, rfl, c.2.1, c.2.2, d⟩
    obtain ⟨u, l, g₀, y1, y2, -, y3⟩ := rd p p1
    obtain ⟨u', l₀, g, z1, -, z2, z3⟩ := rd q q1
    simp only [val_bind, cost_bind, val_pure, cost_pure, y1, z1, Option.getD_some]
    refine ⟨⟨bst', ⟨(win l).2 ⟨p, p1, y2.1⟩, fun w hw => ?_⟩, (win g).2 ⟨q, q1, z2.1⟩, fun w hw => ?_⟩, by omega⟩
    · obtain ⟨p', hp', hw'⟩ := (win w).1 hw
      obtain ⟨_, l', _, -, l1, -, -⟩ := rd p' hp'
      exact (least_mono inc (p2 p' hp') y2 l1).trans (l1.2 w hw')
    · obtain ⟨p', hp', hw'⟩ := (win w).1 hw
      obtain ⟨_, _, g', -, -, g1, -⟩ := rd p' hp'
      exact (g1.2 w hw').trans (greatest_mono inc (q2 p' hp') g1 z2)

end second

/-- **Two stages.** -/
def twoGood : {P // TwoGood P} := by
  obtain ⟨P₁, h₁⟩ := selGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => (P₁.unit n κ + 1 + P₁.unit n (P₁.unit n κ + 2 * κ)) + (P₁.unit n (P₁.unit n κ + 2 * κ) + 2 * P₁.unit n κ) := by cheap
  refine ⟨P, fun n κ B L F A M C D lo up ad es o o' H H2 hB hB2 hu R hr ho ho' hC hD => ?_⟩
  have hp : (P₁.unit n κ + 1 + P₁.unit n (P₁.unit n κ + 2 * κ)) + (P₁.unit n (P₁.unit n κ + 2 * κ) + 2 * P₁.unit n κ) ≤ P.unit n κ := hP n κ
  obtain ⟨a1, a2⟩ := h₁ n κ B.one L.src1 F A lo up es o H hB R.one hr ho
  obtain ⟨u1, u2, u3, u4⟩ := upto_does B.p1 _ (B.p0 + 1) rfl
  have r2 : Runs B.two C M (upto B.p1 (B.p0 + 1)).val := by
    refine ⟨u1, fun e he => by have := (u2 e).1 he; simp only [Frame2.two]; omega, fun p x h h' h'' => absurd ((u2 _).2 ?_) h, fun i p h h' h'' => absurd ((u2 _).2 ?_) h⟩
    · have := (H2.okM _ _).1 h'; have := (H2.okM _ _).1 h''; omega
    · have := (second_ok H hu hC _ _).1 h'; have := (second_ok H hu hC _ _).1 h''; omega
  obtain ⟨b1, b2⟩ := h₁ n (P₁.unit n κ + 2 * κ) B.two (L.src2 B (Tree.build L.src1 B.one es).val) C M (firstMark B lo up) ad _ o' (second_family H H2 hu hC) hB2
    (second_reads H hu hC hB.some R a2) r2 ho'
  have hR : ∀ {S : Src} {B' : Frame} {T : Tree} {F M : PMat} {k k' : ℕ}, k ≤ k' → Right S B' T F M k → Right S B' T F M k' := fun hk h i x a b i1 i2 hx =>
    have := h i x a b i1 i2 hx; ⟨⟨this.1.1, this.1.2.trans hk⟩, this.2.1, this.2.2.trans hk⟩
  simp only [Two.build, val_bind, cost_bind, val_pure, cost_pure]
  refine ⟨?_, ⟨hR (by omega) a2, hR (by omega) b2⟩, fun i x i1 i2 hx => ?_⟩
  · rw [u3] at b1
    have e : (B.p1 + 1 - (B.p0 + 1)).toNat = (B.p1 - B.p0).toNat := by congr 1; omega
    rw [e] at b1 u4
    simp only [Frame2.one, Frame2.two] at a1 b1 ⊢
    generalize ∑ z ∈ Finset.Ico B.s0 B.s1, o z = O at *
    generalize ∑ p ∈ Finset.Ico B.p0 B.p1, o' p = O' at *
    generalize (B.p1 - B.p0).toNat = m at *
    have c1 : P₁.unit n κ * (1 + es.length + O) ≤ P₁.unit n κ * (1 + es.length + m + O + O') := Nat.mul_le_mul_left _ (by omega)
    have c2 : P₁.unit n (P₁.unit n κ + 2 * κ) * (1 + m + O') ≤ P₁.unit n (P₁.unit n κ + 2 * κ) * (1 + es.length + m + O + O') := Nat.mul_le_mul_left _ (by omega)
    calc _ ≤ (P₁.unit n κ + 1 + P₁.unit n (P₁.unit n κ + 2 * κ)) * (1 + es.length + m + O + O') := by rw [add_mul, add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨c, d⟩ := sites_right (T := ⟨(Tree.build L.src1 B.one es).val, _⟩) H H2 hu hC hD hB.some a2 b2 i1 i2 hx
    exact ⟨c, d.trans (by omega)⟩

end RangeLIS.BelowHalf.Sel
