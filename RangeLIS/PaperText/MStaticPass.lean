import RangeLIS.PaperText.MStaticSide

set_option linter.style.longLine false

/-!
# Appendix C of paper 1, 3: "Recursion over the sources", one node

The middle source is `i₀` in the text and `m` in the theorems.

References (`K4.Ref`), what they stand for (`Stands`), what a node gets (`Has`, `Node`), and what its one pass over the list `F` computes (`node_right`). The program is `K4.pass`; the
sentences of the text are quoted at the theorems about it. The invariant `Has` is the one of the text; the library proves the same program right with another one (`K4.Fit`), which follows
from it (`Has.fit`).
-/

namespace RangeLIS.PaperText.Cube.Static

open RangeLIS.PaperText DynLIS WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K4 RangeLIS.Steps

variable {n : ℕ} {src : List Point} {Z : DirectLIS.Grid} {i a b m : ℕ}

/-! ### References -/

/-- An element `u` of `V` as the proofs carry it: with the place of the element before it. -/
abbrev Elt : Type := Point × Spot

/-- "A *reference* is a pair `(v,λ)`, where `v` is an element of `V` or the symbol `∅`. … it *stands for* `u` at `i` if its value is `σ_i(u)` and `v = ∅` or `p_i ≤ v`." The program writes the
number of `v` in the list `F` of the node (`none` for `∅`). Here `x = σ_i(u)`. -/
def Stands (H : Plane src Z) (F : List Elt) (r : Ref) (i : ℕ) (x : ℤ) : Prop := Means (worldOf H) F r i x

theorem stands_iff (H : Plane src Z) (F : List Elt) (i : ℕ) (x lam : ℤ) (t : ℕ) : (Stands H F (none, lam) i x ↔ lam = x) ∧
    (Stands H F (some t, lam) i x ↔ ∃ v, F[t]? = some v ∧ K4.dbl (srcAt src i) ≤ v.2.at ∧ sc Z (srcAt src i) v.2.at + lam = x) := ⟨Iff.rfl, Iff.rfl⟩

/-- "Each `u ∈ F` comes with the position of `W(u)`, the key of `Σ(u)` and two references, a western and a southern one. They lead to elements of `F` before `u` or to `∅`, and the following
holds. If `u` is neither a pivot nor a point, then the western reference stands for `W(u)` at all `i ∈ I` with `p_i ≤ W(u)`, and the southern one for `Σ(u)` at all `i ∈ I` with
`p_i ≤ Σ(u)`. If `u` is a pivot or a point, then the southern reference stands for `u` at all `i ∈ I` with `p_i ≤ u`." Here `I` is `a ≤ i < b`, and `dn` is the part of `F` before `u`.
Nothing is said about the reference to a vertex that does not exist. The text takes `(∅,0)`; the program stores the place of some element, and no result depends on it. -/
structure Has (n : ℕ) (H : Plane src Z) (a b : ℕ) (dn : List Elt) (u : Elt) (e : K4.Entry) : Prop where
  place : ∃ pre ss, arrayOf n src Z = pre ++ u.2 :: ss ∧ Prev pre u.1
  xW : e.xW = if u.2.kind = 0 then u.2.west else -2
  yD : e.yD = if u.2.kind = 0 then southKey u else -2
  west : u.2.kind = 0 → ∀ i, a ≤ i → i < b → ∀ w, IsWest (Grid n src Z) u.2.at w → K4.dbl (srcAt src i) ≤ w → Stands H dn e.rW i (sc Z (srcAt src i) w)
  south : u.2.kind = 0 → ∀ i, a ≤ i → i < b → ∀ w, IsSouth (Grid n src Z) u.2.at w → K4.dbl (srcAt src i) ≤ w → Stands H dn e.rD i (sc Z (srcAt src i) w)
  other : u.2.kind ≠ 0 → ∀ i, a ≤ i → i < b → K4.dbl (srcAt src i) ≤ u.2.at → Stands H dn e.rD i (sc Z (srcAt src i) u.2.at)

/-- The whole list of a node, in the order of the array. -/
def Node (n : ℕ) (H : Plane src Z) (a b : ℕ) : List Elt → List Elt → List K4.Entry → Prop
  | _, [], [] => True
  | dn, u :: vs, e :: es => Has n H a b dn u e ∧ Node n H a b (dn ++ [u]) vs es
  | _, _, _ => False

variable {H : Plane src Z} {dn : List Elt} {u : Elt} {e : K4.Entry} {arr : Array Cell}

/-- eq:stands. "By lem:side (b) we have in every node: if `p_i ≤ u`, then the reference on the side that `i` prefers at `u` stands for `u` at `i`." -/
theorem Has.stands (h : Has n H a b dn u e) (hb : Box n src Z) (hbk : b ≤ src.length) (h1 : a ≤ i) (h2 : i < b) (ho : K4.dbl (srcAt src i) ≤ u.2.at) :
    Stands H dn (if isWest Z (srcAt src i) u then e.rW else e.rD) i (sc Z (srcAt src i) u.2.at) := by
  obtain ⟨q, s⟩ := u
  obtain ⟨pre, ss, hL, hq⟩ := h.place
  have hs : s ∈ arrayOf n src Z := by rw [hL]; simp
  obtain ⟨t1, t2⟩ := test_right H hb hL hq (show i < src.length by omega)
  by_cases h0 : s.kind = 0
  · obtain ⟨l1, l2⟩ := side_link H hb hs h0 (show i < src.length by omega) ho
    by_cases hw : isWest Z (srcAt src i) (q, s) = true
    · obtain ⟨w, w1, w2, w3⟩ := l1 ((t1 h0).1 hw)
      rw [ite_eq_left hw, w3]; exact h.west h0 i h1 h2 w w1 w2
    · obtain ⟨w, w1, w2, w3⟩ := l2 fun hp => hw ((t1 h0).2 hp)
      rw [ite_eq_right hw, w3]; exact h.south h0 i h1 h2 w w1 w2
  · rw [t2 h0]; exact h.other h0 i h1 h2 ho

/-- The invariant of the text gives the one of the library. -/
theorem Has.fit (h : Has n H a b dn u e) (hb : Box n src Z) (hbk : b ≤ src.length) : Fit (worldOf H) a b dn u e := by
  have st := fun i => h.stands (i := i) hb hbk
  obtain ⟨q, s⟩ := u
  obtain ⟨pre, ss, hL, hq⟩ := h.place
  have hs : s ∈ arrayOf n src Z := by rw [hL]; simp
  have low : ∀ i, i < b → 0 ≤ (srcAt src i).1 ∧ 0 ≤ (srcAt src i).2 := fun i hi => H.low _ (srcAt_mem (by omega))
  have hx := h.xW; have hy := h.yD
  by_cases h0 : s.kind = 0
  · simp only [h0, ↓reduceIte] at hx hy
    have wf : s.kind = 0 ∧ s.west < s.pos ∧ southKey (q, s) ≤ s.key := by
      refine ⟨h0, ((net H hb).west s hs h0).1, ?_⟩
      unfold southKey; split_ifs with h
      · exact ((south_right H hb hL hq).1 h).2.2.1.le
      · have := (net H hb).low s hs; omega
    refine ⟨fun i _ h2 h3 => ?_, fun i _ h2 h3 h4 => ?_, fun i h1 h2 h3 h4 => ?_, fun i h1 h2 h3 h4 => ?_, fun i h1 h2 h3 h4 => ?_⟩
    · change isWest Z (srcAt src i) (q, s) = false
      simp only [isWest, decide_eq_false_iff_not]
      rintro ⟨-, h5, -⟩
      change _ < 2 * (srcAt src i).1 at h3; omega
    · change isWest Z (srcAt src i) (q, s) = true
      simp only [isWest, decide_eq_true_eq]
      exact ⟨wf, hx ▸ h3, .inl (hy ▸ h4)⟩
    · change 2 * (srcAt src i).1 ≤ _ at h3
      change 2 * (srcAt src i).2 ≤ _ at h4
      have := low i h2
      have hW := (west_right H hb hs).1 (by omega)
      have hqs : q.1 = s.pos := by
        by_contra hne
        simp only [southKey, hne, ↓reduceIte] at hy; omega
      have hk : southKey (q, s) = q.2 := by simp [southKey, hqs]
      have hS := (south_right H hb hL hq).1 hqs
      have hc := side_compared (p := srcAt src i) hW hS (hx ▸ h3) (show 2 * (srcAt src i).2 ≤ q.2 by rw [← hk, ← hy]; exact h4)
      refine ⟨_, _, h.west h0 i h1 h2 _ hW hc.1, h.south h0 i h1 h2 _ hS hc.2, ?_⟩
      change isWest Z (srcAt src i) (q, s) = true ↔ _
      simp only [isWest, decide_eq_true_eq, hk, show ((s.pos, q.2) : Point) = q from Prod.ext hqs.symm rfl]
      exact ⟨fun h => h.2.2.resolve_left (by omega), fun h => ⟨hk ▸ wf, by omega, .inr h⟩⟩
    · have := st i h1 h2 h3
      rwa [show isWest Z (srcAt src i) (q, s) = true from h4, ite_eq_left rfl] at this
    · have := st i h1 h2 h3
      rwa [show isWest Z (srcAt src i) (q, s) = false from h4, ite_eq_right (by simp)] at this
  · simp only [h0, ↓reduceIte] at hx hy
    have hw : ∀ i, isWest Z (srcAt src i) (q, s) = false := fun i => by
      simp only [isWest, decide_eq_false_iff_not]; exact fun h => h0 h.1.1
    refine ⟨fun i _ _ _ => hw i, fun i _ h2 h3 => ?_, fun i _ h2 h3 => ?_, fun i _ _ _ h4 => ?_, fun i h1 h2 h3 _ => h.other h0 i h1 h2 h3⟩
    · have := low i h2; change 2 * (srcAt src i).1 ≤ _ at h3; omega
    · have := low i h2; change 2 * (srcAt src i).1 ≤ _ at h3; omega
    · exact absurd ((hw i).symm.trans h4) (by simp)

/-! ### One pass -/

/-- "The value of `(v,λ)` for `i₀` is `s(v)+λ`. And we can *continue* `(v,λ)` into `F⁻`: if `e⁻(v) = (v',λ')`, we take `(v',λ+λ')`. In the same way we continue it into `F⁺` with `e⁺(v)`. A
reference to `∅` stays the same." In a cell `val` is `s`, `lo` is `e⁻` and `hi` is `e⁺`. -/
theorem continue_text (arr : Array Cell) (t : ℕ) (lam : ℤ) :
    (valAt arr (some t, lam) = (arr.getD t default).val + lam ∧ loAt arr (some t, lam) = ((arr.getD t default).lo.1, (arr.getD t default).lo.2 + lam) ∧
      hiAt arr (some t, lam) = ((arr.getD t default).hi.1, (arr.getD t default).hi.2 + lam)) ∧
    valAt arr (none, lam) = lam ∧ loAt arr (none, lam) = (none, lam) ∧ hiAt arr (none, lam) = (none, lam) := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- "It goes through `F` *once*, from the front … If `i₀` prefers west at `u`, then `s(u)` is the value of the western reference … `e⁺(u)` is the western reference, continued into `F⁺`, and `u` is
not needed there. We append `u` to `F⁻`, with both references continued into `F⁻`, and set `e⁻(u) = (u,0)`. Otherwise `s(u)` is the value of the southern reference … `e⁻(u)` is the southern
reference, continued into `F⁻`. We append `u` to `F⁺`, with both references continued into `F⁺`, and set `e⁺(u) = (u,0)`." `u` is number `j` of `F`, and the lists `F⁻` and `F⁺` have `nl` and
`nr` elements so far. -/
theorem one_step (p : Point) (e : K4.Entry) (es : List K4.Entry) (j nl nr : ℕ) (arr : Array Cell) :
    (fromWest p arr e = true → (K4.pass p (e :: es) j nl nr arr).val =
      (let out := (K4.pass p es (j + 1) (nl + 1) nr (arr.setIfInBounds j ⟨valAt arr e.rW, (some nl, 0), hiAt arr e.rW⟩)).val
       (⟨e.xW, e.yD, loAt arr e.rW, loAt arr e.rD⟩ :: out.1, out.2.1, out.2.2))) ∧
    (fromWest p arr e = false → (K4.pass p (e :: es) j nl nr arr).val =
      (let out := (K4.pass p es (j + 1) nl (nr + 1) (arr.setIfInBounds j ⟨valAt arr e.rD, loAt arr e.rD, (some nr, 0)⟩)).val
       (out.1, ⟨e.xW, e.yD, hiAt arr e.rW, hiAt arr e.rD⟩ :: out.2.1, out.2.2))) := by
  constructor <;> intro h <;> simp [K4.pass, h]

/-- "Now we test whether `i₀` prefers west at `u`. We know the position of `W(u)`, the key of `Σ(u)` and, if they are needed, both scores." -/
theorem test_text (p : Point) (arr : Array Cell) (e : K4.Entry) :
    fromWest p arr e = true ↔ p.1 ≤ e.xW ∧ (e.yD < p.2 ∨ valAt arr e.rD ≤ valAt arr e.rW) := by simp [fromWest]

theorem Has.lo (h : Has n H a b dn u e) (hd : Done (worldOf H) a m b dn arr) (_ : m < b) : Has n H a m (lefts (worldOf H) m dn) u ⟨e.xW, e.yD, loAt arr e.rW, loAt arr e.rD⟩ where
  place := h.place
  xW := h.xW
  yD := h.yD
  west h0 i h1 h2 w w1 w2 := Means.loAt (h.west h0 i h1 (by omega) w w1 w2) hd h1 h2
  south h0 i h1 h2 w w1 w2 := Means.loAt (h.south h0 i h1 (by omega) w w1 w2) hd h1 h2
  other h0 i h1 h2 ho := Means.loAt (h.other h0 i h1 (by omega) ho) hd h1 h2

theorem Has.hi (h : Has n H a b dn u e) (hd : Done (worldOf H) a m b dn arr) (_ : a ≤ m) : Has n H (m + 1) b (rights (worldOf H) m dn) u ⟨e.xW, e.yD, hiAt arr e.rW, hiAt arr e.rD⟩ where
  place := h.place
  xW := h.xW
  yD := h.yD
  west h0 i h1 h2 w w1 w2 := Means.hiAt (h.west h0 i (by omega) h2 w w1 w2) hd h1 h2
  south h0 i h1 h2 w w1 w2 := Means.hiAt (h.south h0 i (by omega) h2 w w1 w2) hd h1 h2
  other h0 i h1 h2 ho := Means.hiAt (h.other h0 i (by omega) h2 ho) hd h1 h2

theorem Node.inv (hb : Box n src Z) (hbk : b ≤ src.length) : ∀ (vs : List Elt) (es : List K4.Entry) (dn : List Elt), Node n H a b dn vs es → Inv (worldOf H) a b dn vs es
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: vs, _ :: es, _, h => ⟨h.1.fit hb hbk, Node.inv hb hbk vs es _ h.2⟩

/-- **One node is right.** The invariant holds again for `F⁻` and the sources before `i₀`, and for `F⁺` and those after `i₀`. The last part is about the array: "the score `s(u) = σ_{i₀}(u)`, a
reference `e⁻(u)` into `F⁻` that stands for `u` at all `i ∈ I` with `i < i₀` and `p_i ≤ u`, and a reference `e⁺(u)` into `F⁺` that does the same for `i > i₀`" (`K4.CellOk`; `s(u)` only for
`p_{i₀} ≤ u`: "If `p_{i₀} ≰ u`, then `s(u)` has no meaning, but nobody uses it"). `F⁻` has the elements at which `i₀` prefers west, `F⁺` the others, both in the order of the array. -/
theorem node_right (hb : Box n src Z) (h1 : a ≤ m) (h2 : m < b) (hbk : b ≤ src.length) : ∀ (vs : List Elt) (es : List K4.Entry) (dn : List Elt) (arr : Array Cell),
    Node n H a b dn vs es → Done (worldOf H) a m b dn arr → dn.length + es.length ≤ arr.size →
    let W := worldOf H
    let out := (K4.pass (K4.dbl (srcAt src m)) es dn.length (lefts W m dn).length (rights W m dn).length arr).val
    Node n H a m (lefts W m dn) (lefts W m vs) out.1 ∧ Node n H (m + 1) b (rights W m dn) (rights W m vs) out.2.1 ∧ Done W a m b (dn ++ vs) out.2.2
  | [], [], dn, arr, _, hd, _ => by simpa [K4.pass, lefts, rights, Node] using hd
  | [], _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim
  | v :: vs, e :: es, dn, arr, ⟨hf, hi⟩, hd, hs => by
    intro W out
    have hinv : Inv W a b dn (v :: vs) (e :: es) := Node.inv hb hbk _ _ _ ⟨hf, hi⟩
    have ht : fromWest (K4.dbl (srcAt src m)) arr e = W.west m v := (hf.fit hb hbk).test hd h1 h2
    have hone := pass_spec (W := W) h1 h2 hbk [v] [e] dn arr ⟨hinv.1, trivial⟩ hd (by simp only [List.length_cons, List.length_nil] at hs ⊢; omega)
    have hd' := hone.2.2
    have hsz : (dn ++ [v]).length = dn.length + 1 := by simp
    rw [List.length_cons] at hs
    obtain ⟨o1, o2⟩ := one_step (K4.dbl (srcAt src m)) e es dn.length (lefts W m dn).length (rights W m dn).length arr
    obtain ⟨q1, q2⟩ := one_step (W.src m) e [] dn.length (lefts W m dn).length (rights W m dn).length arr
    cases hw : W.west m v
    · rw [q2 (ht.trans hw)] at hd'
      have ih := node_right hb h1 h2 hbk vs es (dn ++ [v]) _ hi hd' (by simp [K4.pass]; omega)
      dsimp only at ih
      rw [lefts_snoc_f hw, rights_snoc_f hw, List.length_append, List.length_append, List.length_singleton, List.append_assoc] at ih
      have e0 : out = _ := o2 (ht.trans hw)
      rw [e0]
      have e1 : lefts W m (v :: vs) = lefts W m vs := by simp [lefts, hw]
      have e2 : rights W m (v :: vs) = v :: rights W m vs := by simp [rights, hw]
      rw [e1, e2]
      exact ⟨ih.1, ⟨hf.hi hd h1, ih.2.1⟩, ih.2.2⟩
    · rw [q1 (ht.trans hw)] at hd'
      have ih := node_right hb h1 h2 hbk vs es (dn ++ [v]) _ hi hd' (by simp [K4.pass]; omega)
      dsimp only at ih
      rw [lefts_snoc_t hw, rights_snoc_t hw, List.length_append, List.length_append, List.length_singleton, List.append_assoc] at ih
      have e0 : out = _ := o1 (ht.trans hw)
      rw [e0]
      have e1 : lefts W m (v :: vs) = v :: lefts W m vs := by simp [lefts, hw]
      have e2 : rights W m (v :: vs) = rights W m vs := by simp [rights, hw]
      rw [e1, e2]
      exact ⟨⟨hf.lo hd h2, ih.1⟩, ih.2.1, ih.2.2⟩

/-- "A node takes constant time for each element of `F`, as nothing is searched. Every element of `F` goes to exactly one of the two lists." -/
theorem pass_time (p : Point) (es : List K4.Entry) (arr : Array Cell) :
    (K4.pass p es 0 0 0 arr).cost = 2 * es.length + 1 ∧ (K4.pass p es 0 0 0 arr).val.1.length + (K4.pass p es 0 0 0 arr).val.2.1.length = es.length := pass_cost p es 0 0 0 arr

end RangeLIS.PaperText.Cube.Static
