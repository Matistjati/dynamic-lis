import RangeLIS.Machine.BelowStartStores

/-!
# Start of the n^(4/9) structure: the selectors of a term

The conditions of the construction of one selector tree and of the two stages (`SelDefs.lean`), for any readers.
`SrcOk σ S Q W M₀ D0 D1 D2 D3`: the values of the readers are bounded (`Src.Small`), first terminals are between `-Q` and `Q`, and the readers may be asked at all arguments up to `Q` (`D0` … `D3` are their conditions). `FrOk Q B`: the frame lies between `-Q` and `Q`. `TreeOk Q T`: so do the ranges of a tree, and no list of switches is longer than `2 Q + 2`.

* `tree_build`, `tree_ok`: a new tree; `best_safe`: one question to it, as the second stage asks.
* `two_build`: both stages; `legs_build`, `short_build`: from the points of a term.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Sel Steps WaveLIS BlocksSafe
open DynLIS.CubeBlock.K3 (first last)
open Store (runs)
open DynLIS.CubeBlock (K3.last_near K3.first_near)

variable {σ : Setting} {S : Src} {Q W M₀ : ℤ} {D0 : ℤ → ℤ → Prop} {D1 : ℤ → Prop} {D2 : ℤ → ℤ → Prop} {D3 : ℤ → Prop}

structure SrcOk (S : Src) (Q W M₀ : ℤ) (D0 : ℤ → ℤ → Prop) (D1 : ℤ → Prop) (D2 : ℤ → ℤ → Prop) (D3 : ℤ → Prop) : Prop where
  small : S.Small W M₀ Q
  adm : ∀ z, |z| ≤ Q → (S.adm z).val ≤ Q
  dF : ∀ i z, |i| ≤ Q → |z| ≤ Q → D0 i z
  dl : ∀ i, |i| ≤ Q → D1 i
  dM : ∀ z x, |z| ≤ Q → |x| ≤ Q → D2 z x
  da : ∀ z, |z| ≤ Q → D3 z

structure FrOk (Q : ℤ) (B : Sel.Frame) : Prop where
  n0 : |B.n0| ≤ Q
  n1 : |B.n1| ≤ Q
  s0 : |B.s0| ≤ Q
  s1 : |B.s1| + 1 ≤ Q
  x1 : |B.x1| ≤ Q

def TreeOk (Q : ℤ) : Tree → Prop
  | .one l r => |l| ≤ Q ∧ |r| ≤ Q
  | .two l r sw p q => |l| ≤ Q ∧ |r| ≤ Q ∧ (sw.size : ℤ) ≤ 2 * Q + 2 ∧ TreeOk Q p ∧ TreeOk Q q

theorem TreeOk.lo : ∀ {T : Tree}, TreeOk Q T → |T.lo| ≤ Q
  | .one .., h => h.1
  | .two .., h => h.1

theorem TreeOk.hi : ∀ {T : Tree}, TreeOk Q T → |T.hi| ≤ Q
  | .one .., h => h.2
  | .two .., h => h.2.1

/-! ### Runs -/

theorem runs_in (g : ℤ → Steps ℤ) (hi : ℤ) : ∀ (n : ℕ) (lo : ℤ), (hi + 1 - lo).toNat ≤ n → ((runs g hi lo).val.length : ℤ) ≤ n ∧ ∀ r ∈ (runs g hi lo).val, lo ≤ r.1 ∧ r.1 ≤ hi
  | 0, lo, h => by
    rw [Store.runs]
    simp [show ¬ lo ≤ hi by omega]
  | n + 1, lo, h => by
    rw [Store.runs]
    by_cases hl : lo ≤ hi
    · simp only [val_bind, val_pure, hl, dite_true]
      generalize (last lo hi fun i => do let w ← g i; return decide (w = (g lo).val)).val = e
      obtain ⟨h1, h2⟩ := runs_in g hi n (max lo e + 1) (by omega)
      refine ⟨by simp only [List.length_cons]; push_cast; omega, ?_⟩
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨le_rfl, hl⟩
      · have := h2 r hr; omega
    · simp [hl]; omega

theorem runs_ok {g : ℤ → Steps ℤ} {D : ℤ → Prop} {hi lo : ℤ} (hQ : Q ≤ Far σ) (h1 : |lo| ≤ Q) (h2 : |hi| ≤ Q) (hD : ∀ x, |x| ≤ Q → D x) : C.RangeLIS.BelowHalf.Store.runs.Safe σ g hi lo D := by
  have hp := far_pos (σ := σ)
  refine ⟨fun hi lo => |hi| ≤ Q ∧ -Q ≤ lo ∧ lo ≤ Q + 1, ⟨h2, by rw [abs_le] at h1; omega⟩, ?_⟩
  rintro hi lo ⟨h2, h3, h4⟩
  have e : ∀ x, lo ≤ x → x ≤ hi → |x| ≤ Q := fun x a b => by rw [abs_le] at *; omega
  refine ⟨fun h => hD _ (e _ le_rfl h), fun h _ _ => last_safe (B := Far σ) (by have := far_top σ; omega) ((e _ le_rfl h).trans hQ) (h2.trans hQ) fun x a b => hD x (e x a b), ?_, ?_⟩
  · rintro h _ rfl _ rfl
    have := (K3.last_near (fun i => do let w ← g i; return decide (w = (g lo).val)) lo hi).2
    refine ⟨h2, ?_⟩
    rw [abs_le] at h2; omega
  · rintro h _ rfl _ rfl
    have := (K3.last_near (fun i => do let w ← g i; return decide (w = (g lo).val)) lo hi).2
    refine wd_fit ?_
    rw [abs_le] at *; omega

/-! ### Questions to a tree -/

section
variable (H : SrcOk S Q W M₀ D0 D1 D2 D3) (hQ : Q ≤ Far σ) (hF : W + M₀ ≤ 2 ^ 50 * Far σ)
include H hQ hF

theorem bid_ok {i x z : ℤ} (hi : |i| ≤ Q) (hx : |x| ≤ Q) (hz : |z| ≤ Q) : C.RangeLIS.BelowHalf.Sel.Tree.bid.Safe σ S i x z D0 D1 D2 D3 := by
  have hp := far_pos (σ := σ)
  refine ⟨H.dF i z hi hz, H.dM z x hz hx, ?_⟩
  rintro _ rfl _ rfl
  have := Tree.bid_size H.small i x z
  exact wd_fit (by simp only [Tree.bid, val_bind, val_pure] at this; omega)

omit H hF in
theorem turn_ok {sw : Array (ℤ × ℤ)} (h : (sw.size : ℤ) ≤ 2 * Q + 2) (x : ℤ) : C.RangeLIS.BelowHalf.Sel.Tree.turn.Safe σ sw x := by
  have hp := far_pos (σ := σ); have ht := far_top σ
  exact ⟨wd_fit (by rw [abs_le]; omega), last_safe (B := 4 * Far σ) (by omega) (by simp; omega) (by rw [abs_le]; omega) fun _ _ _ => trivial⟩

theorem full_ok {i x : ℤ} {T : Tree} (hi : |i| ≤ Q) (hx : |x| ≤ Q) (hT : TreeOk Q T) : C.RangeLIS.BelowHalf.Sel.Tree.full.Safe σ S i x T D0 D1 D2 D3 := by
  refine ⟨fun i x T => |i| ≤ Q ∧ |x| ≤ Q ∧ TreeOk Q T, ⟨hi, hx, hT⟩, ?_⟩
  rintro i x T ⟨hi, hx, hT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro l r rfl; exact bid_ok H hQ hF hi hx hT.2
  · rintro l r sw p q rfl; exact turn_ok hQ hT.2.2.1 x
  · rintro l r sw p q rfl _ rfl _; exact ⟨hi, hx, hT.2.2.2.2⟩
  · rintro l r sw p q rfl _ rfl _; exact ⟨hi, hx, hT.2.2.2.1⟩

theorem part_ok {i x a b : ℤ} {T : Tree} (hi : |i| ≤ Q) (hx : |x| ≤ Q) (hb : |b| ≤ Q) (hT : TreeOk Q T) : C.RangeLIS.BelowHalf.Sel.Tree.part.Safe σ S i x a b T D0 D1 D2 D3 := by
  refine ⟨fun i x _ b T => |i| ≤ Q ∧ |x| ≤ Q ∧ |b| ≤ Q ∧ TreeOk Q T, ⟨hi, hx, hb, hT⟩, ?_⟩
  rintro i x a b T ⟨hi, hx, hb, hT⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro l r rfl; exact bid_ok H hQ hF hi hx (by have := hT.2; rw [abs_le] at *; omega)
  · rintro l r sw p q rfl _; exact full_ok H hQ hF hi hx hT
  · rintro l r sw p q rfl _ _; exact ⟨hi, hx, hb, hT.2.2.2.1⟩
  · rintro l r sw p q rfl _ _ _; exact ⟨hi, hx, hb, hT.2.2.2.2⟩
  · rintro l r sw p q rfl _ _ _; exact ⟨hi, hx, hb, hT.2.2.2.1⟩
  · rintro l r sw p q rfl _ _ _; exact ⟨hi, hx, hb, hT.2.2.2.2⟩

/-- **One question**, as the second stage asks. -/
theorem best_safe {B : Sel.Frame} (hB : FrOk Q B) {T : Tree} (hT : TreeOk Q T) {i x a b : ℤ} (hi : |i| ≤ Q) (hx : |x| ≤ Q) (hb : |b| ≤ Q) : C.RangeLIS.BelowHalf.Sel.Tree.best.Safe σ S B T i x a b D0 D1 D2 D3 := by
  have hp := far_pos (σ := σ); have ht := far_top σ
  have h0 := hB.s0; have h1 := hB.s1
  have h2 : |B.s1| ≤ Q := by omega
  refine ⟨⟨H.dl i hi, last_safe (B := Far σ) (by omega) (h0.trans hQ) (by omega) fun z _ _ => H.da z (by rw [abs_le] at *; omega)⟩, ?_⟩
  rintro _ rfl hc
  refine part_ok H hQ hF hi hx ?_ hT
  simp only [Tree.clip, val_bind, val_pure] at hc ⊢
  have := K3.last_near (fun z => do let t ← S.adm z; return decide (t ≤ x)) B.s0 B.s1
  rw [abs_le] at *
  omega

/-! ### A new tree -/

/-- The union of two trees. -/
theorem join_safe {B : Sel.Frame} (hB : FrOk Q B) {p q : Tree} (hp : TreeOk Q p) (hq : TreeOk Q q) : C.RangeLIS.BelowHalf.Sel.Tree.join.Safe σ S B p q D0 D1 D2 D3 := by
  have h0 := far_pos (σ := σ); have ht := far_top σ
  have a1 := hB.n0; have a2 := hB.n1; have a3 := hB.x1
  have ax : |(S.adm q.hi).val| ≤ Q := by rw [abs_le]; exact ⟨H.small.adm _, H.adm _ hq.hi⟩
  refine ⟨last_safe (B := Far σ) (by omega) (a1.trans hQ) (a2.trans hQ) fun i _ _ => H.dl i (by rw [abs_le] at *; omega), H.da _ hq.hi, ?_, ?_⟩
  · rintro _ rfl
    refine runs_ok hQ ax a3 fun x hx => ⟨H.dM _ x hp.lo hx, H.dM _ x hq.hi hx, ?_⟩
    rintro _ rfl _ rfl
    have b1 := H.small.M p.lo x; have b2 := H.small.M q.hi x; have b3 := (abs_nonneg _).trans (H.small.F 0 0)
    exact wd_fit (by rw [abs_le] at *; omega)
  · rintro _ rfl _ rfl _ rfl
    refine traverseL_safe σ fun r hr => ?_
    have b := (runs_in (Tree.drop S p.lo q.hi) B.x1 _ _ le_rfl).2 r hr
    have c := K3.last_near (fun i => do let t ← S.low i; return decide (t ≤ p.lo)) B.n0 B.n1
    have hr' : |r.1| ≤ Q := by rw [abs_le] at *; omega
    refine first_safe (B := 2 * Far σ) (by omega) (by omega) (by rw [abs_le] at *; omega) fun i i1 i2 => ?_
    have hi : |i| ≤ Q := by rw [abs_le] at *; omega
    exact ⟨full_ok H hQ hF hi hr' hp, full_ok H hQ hF hi hr' hq⟩

omit hQ hF in
theorem join_ok {B : Sel.Frame} (hB : FrOk Q B) {p q : Tree} (hp : TreeOk Q p) (hq : TreeOk Q q) : TreeOk Q (Tree.join S B p q).val := by
  have a3 := hB.x1
  have b1 := H.small.adm q.hi; have b2 := H.adm q.hi hq.hi
  refine ⟨hp.lo, hq.hi, ?_, hp, hq⟩
  have b := (runs_in (Tree.drop S p.lo q.hi) B.x1 _ (S.adm q.hi).val le_rfl).1
  simp only [val_toArrayL, val_traverseL, List.size_toArray, List.length_map]
  rw [abs_le] at a3
  omega

omit hQ hF in
theorem treeMake_ok {B : Sel.Frame} (hB : FrOk Q B) {R : Array ℤ} (hR : ∀ k, |R.getD k 0| + 1 ≤ Q) : ∀ (n a b : ℕ), b - a ≤ n → TreeOk Q (Tree.make S B R a b).val
  | n, a, b, h => by
    rw [Tree.make]
    by_cases hl : a < b
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [val_bind, val_ite, hl, if_true]
      exact join_ok H hB (treeMake_ok hB hR n _ _ (by omega)) (treeMake_ok hB hR n _ _ (by omega))
    · simp only [val_bind, val_ite, hl, if_false, val_pure]
      have h1 := hR a; have h2 := hR (b + 1)
      exact ⟨by omega, by rw [abs_le]; have := abs_le.1 (show |R.getD (b + 1) 0| ≤ Q - 1 by omega); omega⟩

theorem treeMake_safe {B : Sel.Frame} (hB : FrOk Q B) {R : Array ℤ} (hR : ∀ k, |R.getD k 0| + 1 ≤ Q) {a b : ℕ} (hb : (b : ℤ) ≤ Far σ) : C.RangeLIS.BelowHalf.Sel.Tree.make.Safe σ S B R a b D0 D1 D2 D3 := by
  have h0 := far_pos (σ := σ)
  refine ⟨fun B' R' a b => B' = B ∧ R' = R ∧ (b : ℤ) ≤ Far σ, ⟨rfl, rfl, hb⟩, ?_⟩
  rintro B R a b ⟨rfl, rfl, hb⟩
  have f : ∀ {c : ℕ}, (c : ℤ) ≤ 2 * Far σ + 2 → σ.fits (c : ℤ) = true := fun h => wd_fit (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
  refine ⟨fun h => ⟨rfl, rfl, by omega⟩, fun h => f (by omega), fun h => ⟨rfl, rfl, hb⟩, fun h => f (by omega), fun h => f (by omega), ?_, fun h => f (by push_cast; omega), fun h => ?_⟩
  · rintro h _ rfl _ rfl
    exact join_safe H hQ hF hB (treeMake_ok H hB hR _ _ _ le_rfl) (treeMake_ok H hB hR _ _ _ le_rfl)
  · have := hR (b + 1)
    exact wd_fit (by have := abs_le.1 (show |R.getD (b + 1) 0| ≤ Q by omega); rw [abs_le]; omega)

omit H hQ hF in
/-- The borders of the first ranges. -/
theorem borders {B : Sel.Frame} (hB : FrOk Q B) (h0 : |B.s0| + 1 ≤ Q) (h1 : |B.s1| + 2 ≤ Q) {es : List ℤ} (he : ∀ e ∈ es, |e| + 1 ≤ Q) (k : ℕ) : |((B.s0 :: (es ++ [B.s1 + 1])).toArray).getD k 0| + 1 ≤ Q := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  cases h : (B.s0 :: (es ++ [B.s1 + 1]))[k]? with
  | none => simp; have := abs_nonneg B.s0; omega
  | some x =>
    have := List.mem_of_getElem? h
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
    rcases this with rfl | hx | rfl
    · exact h0
    · exact he x hx
    · have := abs_add_le B.s1 1; simp only [Option.getD_some, abs_one] at *; omega

/-- **A new tree** over the borders `es`. -/
theorem tree_build {B : Sel.Frame} (hB : FrOk Q B) (h0 : |B.s0| + 1 ≤ Q) (h1 : |B.s1| + 2 ≤ Q) {es : List ℤ} (he : ∀ e ∈ es, |e| + 1 ≤ Q) (hl : (es.length : ℤ) ≤ Far σ) :
    C.RangeLIS.BelowHalf.Sel.Tree.build.Safe σ S B es D0 D1 D2 D3 := by
  have hp := far_pos (σ := σ)
  refine ⟨wd_fit (by have := abs_add_le B.s1 1; simp only [abs_one] at this; omega), ?_⟩
  rintro _ rfl _ rfl
  simp only [val_appendL, val_toArrayL]
  exact treeMake_safe H hQ hF hB (borders hB h0 h1 he) (by simp; omega)

omit hQ hF in
theorem tree_ok {B : Sel.Frame} (hB : FrOk Q B) (h0 : |B.s0| + 1 ≤ Q) (h1 : |B.s1| + 2 ≤ Q) {es : List ℤ} (he : ∀ e ∈ es, |e| + 1 ≤ Q) : TreeOk Q (Tree.build S B es).val := by
  simp only [Tree.build, val_bind, val_appendL, val_toArrayL]
  exact treeMake_ok H hB (borders hB h0 h1 he) _ _ _ le_rfl

end

end RangeLIS.Machine.BelowStart
