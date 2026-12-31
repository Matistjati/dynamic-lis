module

public import RangeLIS.CubeBlock.SnapDefs

/-!
# Static scores from an antichain of sources: the recursion over the sources is right

Nothing here is about the plane. A `World` has vertices, the scores `F i v` from source `i` to the vertices it reaches (`ok i v`), and
says from which side the best path comes; once it comes from the west, it does so for all later sources (`mono`).

A `Ref` *means* `x` for source `i` if the path from where it leads, and the gain on the way, give `x` (`Means`). An entry *fits* a vertex for the
sources `a ≤ i < b` if its two candidates mean the score whenever they are used, and if its thresholds decide which one is used (`Fit`). One pass
for the middle source keeps both facts, for the vertices kept for the earlier sources and for those kept for the later ones (`pass_spec`). So
every descent ends with the score: `halve_spec`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps

variable {V : Type}

structure World (V : Type) where
  /-- the number of sources -/
  k : ℕ
  src : ℕ → Point
  ok : ℕ → V → Prop
  F : ℕ → V → ℤ
  west : ℕ → V → Bool
  mono : ∀ i j v, i ≤ j → j < k → west i v = true → west j v = true

variable (W : World V)

/-- `dn` are the vertices that the numbers in the reference count. -/
def Means (dn : List V) (r : Ref) (i : ℕ) (x : ℤ) : Prop :=
  match r.1 with
  | none => r.2 = x
  | some t => ∃ u, dn[t]? = some u ∧ W.ok i u ∧ W.F i u + r.2 = x

structure Fit (a b : ℕ) (dn : List V) (v : V) (e : Entry) : Prop where
  late : ∀ i, a ≤ i → i < b → e.xW < (W.src i).1 → W.west i v = false
  early : ∀ i, a ≤ i → i < b → (W.src i).1 ≤ e.xW → e.yD < (W.src i).2 → W.west i v = true
  both : ∀ i, a ≤ i → i < b → (W.src i).1 ≤ e.xW → (W.src i).2 ≤ e.yD →
    ∃ x y, Means W dn e.rW i x ∧ Means W dn e.rD i y ∧ (W.west i v = true ↔ y ≤ x)
  fromW : ∀ i, a ≤ i → i < b → W.ok i v → W.west i v = true → Means W dn e.rW i (W.F i v)
  fromD : ∀ i, a ≤ i → i < b → W.ok i v → W.west i v = false → Means W dn e.rD i (W.F i v)

/-- The entries fit the vertices one by one; the references of each lead to vertices before it. -/
def Inv (a b : ℕ) : List V → List V → List Entry → Prop
  | _, [], [] => True
  | dn, v :: vs, e :: es => Fit W a b dn v e ∧ Inv a b (dn ++ [v]) vs es
  | _, _, _ => False

/-- The vertices that stay for the earlier and for the later sources. -/
def lefts (m : ℕ) (dn : List V) : List V := dn.filter fun v => W.west m v
def rights (m : ℕ) (dn : List V) : List V := dn.filter fun v => !W.west m v

structure CellOk (a m b : ℕ) (dn : List V) (u : V) (c : Cell) : Prop where
  val : W.ok m u → c.val = W.F m u
  lo : ∀ i, a ≤ i → i < m → W.ok i u → Means W (lefts W m dn) c.lo i (W.F i u)
  hi : ∀ i, m < i → i < b → W.ok i u → Means W (rights W m dn) c.hi i (W.F i u)

def Done (a m b : ℕ) (dn : List V) (arr : Array Cell) : Prop :=
  ∀ t u, dn[t]? = some u → CellOk W a m b dn u (arr.getD t default)

variable {W} {a b m i : ℕ} {dn : List V} {arr : Array Cell} {r : Ref} {x : ℤ} {v : V}

theorem Means.append (h : Means W dn r i x) (l : List V) : Means W (dn ++ l) r i x := by
  obtain ⟨_ | t, w⟩ := r
  · exact h
  · obtain ⟨u, h1, h2, h3⟩ := h
    obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.1 h1
    exact ⟨_, by rw [List.getElem?_append_left ht, h1], h2, h3⟩

theorem Means.valAt (h : Means W dn r m x) (hd : Done W a m b dn arr) : valAt arr r = x := by
  obtain ⟨_ | t, w⟩ := r
  · exact h
  · obtain ⟨u, h1, h2, h3⟩ := h
    have := (hd t u h1).val h2
    simp only [K4.valAt]; omega

theorem Means.trans {dn' : List V} {r' : Ref} {y w : ℤ} (h : Means W dn' r' i y) (e : y + w = x) : Means W dn' (r'.1, r'.2 + w) i x := by
  obtain ⟨_ | t, w'⟩ := r'
  · simp only [Means] at h ⊢; omega
  · obtain ⟨u, h1, h2, h3⟩ := h
    exact ⟨u, h1, h2, by simp only at h3 ⊢; omega⟩

theorem Means.loAt (h : Means W dn r i x) (hd : Done W a m b dn arr) (h1 : a ≤ i) (h2 : i < m) :
    Means W (lefts W m dn) (loAt arr r) i x := by
  obtain ⟨_ | t, w⟩ := r
  · exact h
  · obtain ⟨u, h3, h4, h5⟩ := h
    exact ((hd t u h3).lo i h1 h2 h4).trans h5

theorem Means.hiAt (h : Means W dn r i x) (hd : Done W a m b dn arr) (h1 : m < i) (h2 : i < b) :
    Means W (rights W m dn) (hiAt arr r) i x := by
  obtain ⟨_ | t, w⟩ := r
  · exact h
  · obtain ⟨u, h3, h4, h5⟩ := h
    exact ((hd t u h3).hi i h1 h2 h4).trans h5

theorem Fit.lo {e : Entry} (h : Fit W a b dn v e) (hd : Done W a m b dn arr) (hm : m < b) :
    Fit W a m (lefts W m dn) v ⟨e.xW, e.yD, loAt arr e.rW, loAt arr e.rD⟩ where
  late i h1 h2 := h.late i h1 (by omega)
  early i h1 h2 := h.early i h1 (by omega)
  both i h1 h2 h3 h4 := by
    obtain ⟨x, y, hx, hy, e⟩ := h.both i h1 (by omega) h3 h4
    exact ⟨x, y, hx.loAt hd h1 h2, hy.loAt hd h1 h2, e⟩
  fromW i h1 h2 h3 h4 := (h.fromW i h1 (by omega) h3 h4).loAt hd h1 h2
  fromD i h1 h2 h3 h4 := (h.fromD i h1 (by omega) h3 h4).loAt hd h1 h2

theorem Fit.hi {e : Entry} (h : Fit W a b dn v e) (hd : Done W a m b dn arr) (hm : a ≤ m) :
    Fit W (m + 1) b (rights W m dn) v ⟨e.xW, e.yD, hiAt arr e.rW, hiAt arr e.rD⟩ where
  late i h1 h2 := h.late i (by omega) h2
  early i h1 h2 := h.early i (by omega) h2
  both i h1 h2 h3 h4 := by
    obtain ⟨x, y, hx, hy, e⟩ := h.both i (by omega) h2 h3 h4
    exact ⟨x, y, hx.hiAt hd h1 h2, hy.hiAt hd h1 h2, e⟩
  fromW i h1 h2 h3 h4 := (h.fromW i (by omega) h2 h3 h4).hiAt hd h1 h2
  fromD i h1 h2 h3 h4 := (h.fromD i (by omega) h2 h3 h4).hiAt hd h1 h2

/-- The test of the program is the side of the best path. -/
theorem Fit.test {e : Entry} (h : Fit W a b dn v e) (hd : Done W a m b dn arr) (h1 : a ≤ m) (h2 : m < b) :
    fromWest (W.src m) arr e = W.west m v := by
  rw [Bool.eq_iff_iff, fromWest, decide_eq_true_eq]
  by_cases hx : (W.src m).1 ≤ e.xW
  · by_cases hy : e.yD < (W.src m).2
    · simp [hx, hy, h.early m h1 h2 hx hy]
    · obtain ⟨x, y, mx, my, e'⟩ := h.both m h1 h2 hx (by omega)
      rw [mx.valAt hd, my.valAt hd, e']; simp [hx, hy]
  · simp [hx, h.late m h1 h2 (by omega)]

theorem getD_write (arr : Array Cell) (j t : ℕ) (c : Cell) (hj : j < arr.size) :
    (arr.setIfInBounds j c).getD t default = if t = j then c else arr.getD t default := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : t = j
  · subst h; simp [hj]
  · simp [h, Ne.symm h]

/-- One more vertex is done. -/
theorem Done.snoc (hd : Done W a m b dn arr) (hs : dn.length < arr.size) {c : Cell} (hc : CellOk W a m b (dn ++ [v]) v c) :
    Done W a m b (dn ++ [v]) (arr.setIfInBounds dn.length c) := by
  intro t u h
  rw [getD_write _ _ _ _ hs]
  split_ifs with ht
  · subst ht
    rw [List.getElem?_append_right le_rfl] at h
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ hc
  · have hlt : t < dn.length := by
      have := (List.getElem?_eq_some_iff.1 h).1
      rw [List.length_append, List.length_singleton] at this; omega
    rw [List.getElem?_append_left hlt] at h
    obtain ⟨h1, h2, h3⟩ := hd t u h
    refine ⟨h1, fun i a b c => ?_, fun i a b c => ?_⟩
    · rw [lefts, List.filter_append]; exact (h2 i a b c).append _
    · rw [rights, List.filter_append]; exact (h3 i a b c).append _

theorem lefts_snoc_t (h : W.west m v = true) : lefts W m (dn ++ [v]) = lefts W m dn ++ [v] := by simp [lefts, h]
theorem lefts_snoc_f (h : W.west m v = false) : lefts W m (dn ++ [v]) = lefts W m dn := by simp [lefts, h]
theorem rights_snoc_t (h : W.west m v = true) : rights W m (dn ++ [v]) = rights W m dn := by simp [rights, h]
theorem rights_snoc_f (h : W.west m v = false) : rights W m (dn ++ [v]) = rights W m dn ++ [v] := by simp [rights, h]

theorem means_last (h : W.ok i v) : Means W (dn ++ [v]) (some dn.length, 0) i (W.F i v) :=
  ⟨v, by simp, h, by simp⟩

/-- **One pass.** The three results are right. -/
theorem pass_spec (h1 : a ≤ m) (h2 : m < b) (hk : b ≤ W.k) : ∀ (vs : List V) (es : List Entry) (dn : List V) (arr : Array Cell), Inv W a b dn vs es →
    Done W a m b dn arr → dn.length + es.length ≤ arr.size →
    let out := (pass (W.src m) es dn.length (lefts W m dn).length (rights W m dn).length arr).val
    Inv W a m (lefts W m dn) (lefts W m vs) out.1 ∧ Inv W (m + 1) b (rights W m dn) (rights W m vs) out.2.1 ∧
      Done W a m b (dn ++ vs) out.2.2
  | [], [], dn, arr, _, hd, _ => by simpa [pass, lefts, rights, Inv] using hd
  | [], _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim
  | v :: vs, e :: es, dn, arr, ⟨hf, hi⟩, hd, hs => by
    rw [List.length_cons] at hs
    have ht := hf.test hd h1 h2
    cases hw : W.west m v
    · have hc : CellOk W a m b (dn ++ [v]) v ⟨valAt arr e.rD, loAt arr e.rD, (some (rights W m dn).length, 0)⟩ := by
        have hlow : ∀ i, i < m → W.west i v = false := fun i h => by
          rw [← Bool.not_eq_true]; intro hc; rw [W.mono i m v h.le (by omega) hc] at hw; cases hw
        refine ⟨fun ho => (hf.fromD m h1 h2 ho hw).valAt hd, fun i a b c => ?_, fun i a b c => ?_⟩
        · rw [lefts_snoc_f hw]; exact (hf.fromD i a (by omega) c (hlow i b)).loAt hd a b
        · rw [rights_snoc_f hw]; exact means_last c
      have ih := pass_spec h1 h2 hk vs es (dn ++ [v]) _ hi (hd.snoc (by omega) hc) (by simp; omega)
      rw [lefts_snoc_f hw, rights_snoc_f hw, List.length_append, List.length_append, List.length_singleton, List.append_assoc] at ih
      obtain ⟨i1, i2, i3⟩ := ih
      simp only [pass, ht, hw, val_bind, Bool.false_eq_true, ↓reduceIte, val_pure, val_writeA]
      refine ⟨by simpa [lefts, hw] using i1, ?_, i3⟩
      have : rights W m (v :: vs) = v :: rights W m vs := by simp [rights, hw]
      rw [this]; exact ⟨hf.hi hd h1, i2⟩
    · have hc : CellOk W a m b (dn ++ [v]) v ⟨valAt arr e.rW, (some (lefts W m dn).length, 0), hiAt arr e.rW⟩ := by
        refine ⟨fun ho => (hf.fromW m h1 h2 ho hw).valAt hd, fun i a b c => ?_, fun i a b c => ?_⟩
        · rw [lefts_snoc_t hw]; exact means_last c
        · rw [rights_snoc_t hw]; exact (hf.fromW i (by omega) b c (W.mono m i v a.le (by omega) hw)).hiAt hd a b
      have ih := pass_spec h1 h2 hk vs es (dn ++ [v]) _ hi (hd.snoc (by omega) hc) (by simp; omega)
      rw [lefts_snoc_t hw, rights_snoc_t hw, List.length_append, List.length_append, List.length_singleton, List.append_assoc] at ih
      obtain ⟨i1, i2, i3⟩ := ih
      simp only [pass, ht, hw, val_bind, ↓reduceIte, val_pure, val_writeA]
      refine ⟨?_, by simpa [rights, hw] using i2, i3⟩
      have : lefts W m (v :: vs) = v :: lefts W m vs := by simp [lefts, hw]
      rw [this]; exact ⟨hf.lo hd h2, i1⟩

/-- **The structure answers with the scores.** -/
theorem halve_spec (src : Array Point) : ∀ (k a b : ℕ) (vs : List V) (es : List Entry), b - a ≤ k → b ≤ W.k →
    (∀ i < b, src.getD i (0, 0) = W.src i) →
    Inv W a b [] vs es → ∀ i t u, a ≤ i → i < b → vs[t]? = some u → W.ok i u → (ask (halve src a b es).val i t).val = W.F i u := by
  intro k
  induction k with
  | zero => intro a b vs es h _ _ _ i t u h1 h2; omega
  | succ k ih =>
    intro a b vs es h hk hsrc hinv i t u h1 h2 hu ho
    have hab : a < b := by omega
    rw [halve]
    simp only [hab, ↓reduceDIte, val_bind, val_pure, val_lenL, val_replicateL, val_toArrayL]
    generalize hm : (a + b) / 2 = m
    have h3 : a ≤ m := by omega
    have h4 : m < b := by omega
    rw [hsrc m h4]
    obtain ⟨p1, p2, p3⟩ := pass_spec h3 h4 hk vs es [] (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : Cell)).toArray hinv
      (fun t u h => by simp at h) (by simp)
    simp only [lefts, rights, List.filter_nil, List.length_nil, List.nil_append] at p1 p2 p3
    set out := (pass (W.src m) es 0 0 0 (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : Cell)).toArray).val
    obtain ⟨c1, c2, c3⟩ := p3 t u hu
    rw [ask]
    simp only [val_bind, val_ite, val_pure]
    split_ifs with e1 e2
    · subst e1; exact c1 ho
    · have hc := c2 i h1 e2 ho
      rcases hr : (out.2.2.getD t default).lo with ⟨_ | w, g⟩
      · rw [hr] at hc; exact hc
      · rw [hr] at hc
        obtain ⟨u', q1, q2, q3⟩ := hc
        simp only [val_bind, val_pure]
        rw [ih a m _ _ (by omega) (by omega) (fun i hi => hsrc i (by omega)) p1 i w u' h1 e2 q1 q2]; exact q3
    · have hc := c3 i (by omega) h2 ho
      rcases hr : (out.2.2.getD t default).hi with ⟨_ | w, g⟩
      · rw [hr] at hc; exact hc
      · rw [hr] at hc
        obtain ⟨u', q1, q2, q3⟩ := hc
        simp only [val_bind, val_pure]
        rw [ih (m + 1) b _ _ (by omega) hk hsrc p2 i w u' (by omega) h2 q1 q2]; exact q3

end DynLIS.CubeBlock.K4
