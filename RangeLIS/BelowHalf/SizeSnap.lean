module

public import RangeLIS.CubeBlock.SnapDefs

/-!
# The size of the numbers in the static oracle: gains along links

`K4.halve` (`CubeBlock/SnapDefs.lean`) composes links: the gain of a new link is the sum of the gains of two old ones, and this is repeated on every level of the recursion. A bound that
only counts additions would double on every link and grow by a factor of the length on every level. **`halve_size`**: nevertheless every score and every gain in the structure lies between 0
and `N`, the number of vertices, **for any list of links with gains 0 or 1**, whether they mean anything or not; also on branches that no reading uses. `ask_size`: so does every
partial sum of a reading.

The reason: give the vertices the ranks `1, …, N` of the first list, and keep them when a vertex moves to a list of a half. Then the gain of a link plus the rank of its target is at
most the rank of its vertex (`RefOk`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps

/-- The link `r` of a vertex with the rank `m` and the place `j`: its gain is at most `m`, and with the rank of the target at most `m` too, if the target is before the place `j`. -/
def RefOk (rk : List ℕ) (j m : ℕ) (r : Ref) : Prop := 0 ≤ r.2 ∧ r.2 ≤ m ∧ ∀ t, r.1 = some t → t < j → ∀ k, rk[t]? = some k → r.2 + k ≤ m

/-- The links of a stored cell lead to a list of a half, of which `L` are the ranks so far. -/
def LinkOk (L : List ℕ) (m : ℕ) (r : Ref) : Prop := 0 ≤ r.2 ∧ r.2 ≤ m ∧ ∀ t, r.1 = some t → ∃ k, L[t]? = some k ∧ r.2 + k ≤ m

structure CellOk' (A B : List ℕ) (m : ℕ) (c : Cell) : Prop where
  val : 0 ≤ c.val ∧ c.val ≤ m
  lo : LinkOk A m c.lo
  hi : LinkOk B m c.hi

/-- An entry at the place `j`. -/
def EntryOk (rk : List ℕ) (j m : ℕ) (e : Entry) : Prop := RefOk rk j m e.rW ∧ RefOk rk j m e.rD

/-- The entries at the places from `j` on, with their ranks. -/
def EsOk (rk : List ℕ) : ℕ → List Entry → List ℕ → Prop
  | _, [], [] => True
  | j, e :: es, m :: ms => EntryOk rk j m e ∧ EsOk rk (j + 1) es ms
  | _, _, _ => False

/-- The entries that a pass hands on. -/
def HandOk (A : List ℕ) (e : Entry) (m : ℕ) : Prop := LinkOk A m e.rW ∧ LinkOk A m e.rD

theorem LinkOk.grow {A : List ℕ} {m : ℕ} {r : Ref} (h : LinkOk A m r) (x : List ℕ) : LinkOk (A ++ x) m r := by
  refine ⟨h.1, h.2.1, fun t ht => ?_⟩
  obtain ⟨k, h1, h2⟩ := h.2.2 t ht
  exact ⟨k, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1, h2⟩

theorem CellOk'.grow {A B : List ℕ} {m : ℕ} {c : Cell} (h : CellOk' A B m c) (x : List ℕ) : CellOk' (A ++ x) B m c ∧ CellOk' A (B ++ x) m c :=
  ⟨⟨h.val, h.lo.grow x, h.hi⟩, ⟨h.val, h.lo, h.hi.grow x⟩⟩

/-- The cells before the place `j` are right, and the others are still empty. -/
def ArrOk (rk A B : List ℕ) (j : ℕ) (arr : Array Cell) : Prop :=
  (∀ t < j, ∀ k, rk[t]? = some k → CellOk' A B k (arr.getD t default)) ∧ ∀ t, j ≤ t → arr.getD t default = default

section
variable {rk A B : List ℕ} {j m : ℕ} {arr : Array Cell} {r : Ref}

/-- What a link leads to, for all three uses. -/
theorem through (hj : j ≤ rk.length) (ha : ArrOk rk A B j arr) (h : RefOk rk j m r) : (0 ≤ valAt arr r ∧ valAt arr r ≤ m) ∧ LinkOk A m (loAt arr r) ∧ LinkOk B m (hiAt arr r) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases r with ⟨_ | t, g⟩
  · exact ⟨⟨h1, h2⟩, ⟨h1, h2, by simp [loAt]⟩, ⟨h1, h2, by simp [hiAt]⟩⟩
  · dsimp only at h1 h2 h3
    by_cases ht : t < j
    · obtain ⟨k, hk⟩ : ∃ k, rk[t]? = some k := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have c := ha.1 t ht k hk
      have b := h3 t rfl ht k hk
      simp only [valAt, loAt, hiAt]
      obtain ⟨v1, v2⟩ := c.val; obtain ⟨l1, l2, l3⟩ := c.lo; obtain ⟨i1, i2, i3⟩ := c.hi
      refine ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega, fun u hu => ?_⟩, ⟨by dsimp only; omega, by dsimp only; omega, fun u hu => ?_⟩⟩
      · obtain ⟨k', e, l⟩ := l3 u hu; exact ⟨k', e, by dsimp only; omega⟩
      · obtain ⟨k', e, l⟩ := i3 u hu; exact ⟨k', e, by dsimp only; omega⟩
    · have c : arr.getD t default = ⟨0, (none, 0), (none, 0)⟩ := ha.2 t (not_lt.1 ht)
      simp only [valAt, loAt, hiAt, c, zero_add]
      exact ⟨⟨h1, h2⟩, ⟨h1, h2, by simp⟩, ⟨h1, h2, by simp⟩⟩

theorem LinkOk.ref (h : LinkOk A m r) (n : ℕ) : RefOk A n m r := ⟨h.1, h.2.1, fun t ht _ k hk => by
  obtain ⟨k', e, l⟩ := h.2.2 t ht
  rw [hk] at e; obtain rfl := Option.some.inj e; exact l⟩

theorem getD_set (arr : Array Cell) (j t : ℕ) (c : Cell) : (arr.setIfInBounds j c).getD t default = if t = j ∧ j < arr.size then c else arr.getD t default := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : t = j
  · subst h; by_cases l : t < arr.size <;> simp [l]
  · simp [h, Ne.symm h]

theorem esOk_length : ∀ {j : ℕ} {es : List Entry} {ms : List ℕ}, EsOk rk j es ms → es.length = ms.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => congrArg (· + 1) (esOk_length h.2)
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem handed (j : ℕ) : ∀ {es : List Entry} {ms : List ℕ}, List.Forall₂ (HandOk A) es ms → EsOk A j es ms
  | [], [], _ => trivial
  | _ :: _, _ :: _, .cons h t => ⟨⟨h.1.ref j, h.2.ref j⟩, handed (j + 1) t⟩

/-- The new cell at the place `j`. -/
theorem ArrOk.set {c : Cell} (ha : ArrOk rk A B j arr) (hs : j < arr.size) (hm : rk[j]? = some m) (A' B' : List ℕ) (hc : CellOk' (A ++ A') (B ++ B') m c) :
    ArrOk rk (A ++ A') (B ++ B') (j + 1) (arr.setIfInBounds j c) := by
  refine ⟨fun t ht k hk => ?_, fun t ht => ?_⟩
  · rw [getD_set]
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h; rw [hm] at hk; obtain rfl := Option.some.inj hk; exact hc
    · exact ((ha.1 t (by omega) k hk).grow A').1.grow B' |>.2
  · rw [getD_set, if_neg (by omega)]; exact ha.2 t (by omega)

/-- **One pass.** -/
theorem pass_ok (p : Point) : ∀ (es : List Entry) (ms D A B : List ℕ) (arr : Array Cell), arr.size = (D ++ ms).length → EsOk (D ++ ms) D.length es ms →
    ArrOk (D ++ ms) A B D.length arr → let out := (pass p es D.length A.length B.length arr).val
    ∃ A' B', List.Forall₂ (HandOk (A ++ A')) out.1 A' ∧ List.Forall₂ (HandOk (B ++ B')) out.2.1 B' ∧ ArrOk (D ++ ms) (A ++ A') (B ++ B') (D ++ ms).length out.2.2 ∧
      ∀ m, m ∈ A' ∨ m ∈ B' → m ∈ ms
  | [], [], D, A, B, arr, _, _, ha => ⟨[], [], .nil, .nil, by simpa [pass] using ha, by simp⟩
  | [], _ :: _, _, _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, _, _, h, _ => h.elim
  | e :: es, m :: ms, D, A, B, arr, hs, he, ha => by
    have hj : D.length < arr.size := by rw [hs]; simp
    have hm : (D ++ m :: ms)[D.length]? = some m := by simp
    have eD : D ++ m :: ms = (D ++ [m]) ++ ms := by simp
    have le : D.length ≤ (D ++ m :: ms).length := by simp
    obtain ⟨w1, w2, w3⟩ := through le ha he.1.1
    obtain ⟨d1, d2, d3⟩ := through le ha he.1.2
    have own : ∀ L : List ℕ, LinkOk (L ++ [m]) m (some L.length, 0) := fun L => ⟨le_rfl, by positivity, fun t ht => by
      obtain rfl := Option.some.inj ht; exact ⟨m, by simp, by simp⟩⟩
    have he2 := he.2
    simp only [pass, val_bind, val_ite]
    split_ifs with hw
    · have a' : ArrOk _ (A ++ [m]) (B ++ []) _ _ := ha.set (c := ⟨valAt arr e.rW, (some A.length, 0), hiAt arr e.rW⟩) hj hm [m] [] ⟨w1, own A, w3.grow []⟩
      rw [eD] at a' he2 hs ⊢
      rw [List.append_nil] at a'
      obtain ⟨A', B', h1, h2, h3, h4⟩ := pass_ok p es ms (D ++ [m]) (A ++ [m]) B (arr.setIfInBounds D.length ⟨valAt arr e.rW, (some A.length, 0), hiAt arr e.rW⟩)
        (by rw [Array.size_setIfInBounds, hs]) (by rw [List.length_append]; exact he2) (by rw [List.length_append]; exact a')
      simp only [List.length_append, List.length_singleton] at h1 h2 h3
      rw [List.append_assoc A] at h1 h3
      refine ⟨m :: A', B', .cons ⟨w2.grow _, d2.grow _⟩ h1, h2, by simpa [Nat.add_assoc, Nat.add_comm 1] using h3, fun x hx => ?_⟩
      rcases hx with hx | hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h4 x (.inl hx))
      · exact List.mem_cons_of_mem _ (h4 x (.inr hx))
    · have a' : ArrOk _ (A ++ []) (B ++ [m]) _ _ := ha.set (c := ⟨valAt arr e.rD, loAt arr e.rD, (some B.length, 0)⟩) hj hm [] [m] ⟨d1, d2.grow [], own B⟩
      rw [eD] at a' he2 hs ⊢
      rw [List.append_nil] at a'
      obtain ⟨A', B', h1, h2, h3, h4⟩ := pass_ok p es ms (D ++ [m]) A (B ++ [m]) (arr.setIfInBounds D.length ⟨valAt arr e.rD, loAt arr e.rD, (some B.length, 0)⟩)
        (by rw [Array.size_setIfInBounds, hs]) (by rw [List.length_append]; exact he2) (by rw [List.length_append]; exact a')
      simp only [List.length_append, List.length_singleton] at h1 h2 h3
      rw [List.append_assoc B] at h2 h3
      refine ⟨A', m :: B', h1, .cons ⟨w3.grow _, d3.grow _⟩ h2, by simpa [Nat.add_assoc, Nat.add_comm 1] using h3, fun x hx => ?_⟩
      rcases hx with hx | hx
      · exact List.mem_cons_of_mem _ (h4 x (.inl hx))
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h4 x (.inr hx))

end

/-! ### The whole structure -/

/-- The structure for vertices with the ranks `rk`. -/
def HalvesOk : List ℕ → Halves → Prop
  | _, .nil => True
  | rk, .node _ arr lo hi => ∃ A B : List ℕ, (∀ m, m ∈ A ∨ m ∈ B → m ∈ rk) ∧ ArrOk rk A B rk.length arr ∧ HalvesOk A lo ∧ HalvesOk B hi

theorem halve_ok (src : Array Point) : ∀ (d a b : ℕ), b - a ≤ d → ∀ (es : List Entry) (rk : List ℕ), EsOk rk 0 es rk → HalvesOk rk (halve src a b es).val := by
  intro d
  induction d with
  | zero => intro a b h es rk _; rw [halve]; simp [show ¬ a < b by omega, HalvesOk]
  | succ d ih =>
    intro a b h es rk hes
    rw [halve]
    by_cases hab : a < b
    · simp only [val_bind, hab, ↓reduceDIte, val_pure, val_lenL, val_replicateL, val_toArrayL]
      have len := esOk_length hes
      obtain ⟨A, B, h1, h2, h3, h4⟩ := pass_ok (src.getD ((a + b) / 2) (0, 0)) es rk [] [] [] (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : Cell)).toArray (by simp [len]) hes
        ⟨by simp, fun t _ => by
          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate]; split_ifs <;> rfl⟩
      exact ⟨A, B, h4, h3, ih _ _ (by omega) _ _ (handed 0 h1), ih _ _ (by omega) _ _ (handed 0 h2)⟩
    · simp [hab, HalvesOk]

/-- All numbers in the structure. -/
def Halves.nums : Halves → List ℤ
  | .nil => []
  | .node _ arr lo hi => (arr.toList.flatMap fun c => [c.val, c.lo.2, c.hi.2]) ++ (lo.nums ++ hi.nums)

theorem halve_size {N : ℕ} : ∀ (H : Halves) (rk : List ℕ), (∀ m ∈ rk, m ≤ N) → HalvesOk rk H → ∀ x ∈ H.nums, 0 ≤ x ∧ x ≤ N
  | .nil, _, _, _, x, hx => by simp [Halves.nums] at hx
  | .node _ arr lo hi, rk, hN, ⟨A, B, h1, h2, h3, h4⟩, x, hx => by
    simp only [Halves.nums, List.mem_append, List.mem_flatMap] at hx
    rcases hx with ⟨c, hc, hx⟩ | hx | hx
    · obtain ⟨t, ht, e⟩ := List.getElem_of_mem hc
      have ht' : t < arr.size := by simpa using ht
      have e' : arr.getD t default = c := by simpa [Array.getD_eq_getD_getElem?, ht'] using e
      by_cases l : t < rk.length
      · have c' := e' ▸ h2.1 t l _ (List.getElem?_eq_getElem l)
        have b := hN _ (List.getElem_mem l)
        obtain ⟨v1, v2⟩ := c'.val; obtain ⟨l1, l2, -⟩ := c'.lo; obtain ⟨i1, i2, -⟩ := c'.hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · obtain rfl : c = ⟨0, (none, 0), (none, 0)⟩ := e' ▸ h2.2 t (by omega)
        simp at hx; omega
    · exact halve_size lo A (fun m hm => hN m (h1 m (.inl hm))) h3 x hx
    · exact halve_size hi B (fun m hm => hN m (h1 m (.inr hm))) h4 x hx

/-! ### Reading -/

/-- What `ask` returns lies between 0 and the rank of the vertex; the partial sums are such values too. -/
theorem ask_size : ∀ (H : Halves) (rk : List ℕ), HalvesOk rk H → ∀ i t, 0 ≤ (ask H i t).val ∧ (∀ k, rk[t]? = some k → (ask H i t).val ≤ k) ∧ (rk.length ≤ t → (ask H i t).val = 0)
  | .nil, _, _, i, t => ⟨le_rfl, fun k _ => by simp [ask], fun _ => rfl⟩
  | .node m arr lo hi, rk, ⟨A, B, h1, h2, h3, h4⟩, i, t => by
    by_cases l : t < rk.length
    · obtain ⟨k, hk⟩ : ∃ k, rk[t]? = some k := ⟨_, List.getElem?_eq_getElem l⟩
      have c := h2.1 t l k hk
      have key : 0 ≤ (ask (.node m arr lo hi) i t).val ∧ (ask (.node m arr lo hi) i t).val ≤ k := by
        simp only [ask, val_bind, val_ite]
        split_ifs
        · exact c.val
        · obtain ⟨l1, l2, l3⟩ := c.lo
          cases h : (arr.getD t default).lo.1 with
          | none => exact ⟨l1, l2⟩
          | some u =>
            obtain ⟨k', e, b⟩ := l3 u h
            obtain ⟨a1, a2, -⟩ := ask_size lo A h3 i u
            have a2 := a2 k' e
            simp only [val_bind, val_pure]; omega
        · obtain ⟨l1, l2, l3⟩ := c.hi
          cases h : (arr.getD t default).hi.1 with
          | none => exact ⟨l1, l2⟩
          | some u =>
            obtain ⟨k', e, b⟩ := l3 u h
            obtain ⟨a1, a2, -⟩ := ask_size hi B h4 i u
            have a2 := a2 k' e
            simp only [val_bind, val_pure]; omega
      exact ⟨key.1, fun k' hk' => by rw [hk] at hk'; obtain rfl := Option.some.inj hk'; exact key.2, fun h => by omega⟩
    · have c : arr.getD t default = ⟨0, (none, 0), (none, 0)⟩ := h2.2 t (not_lt.1 l)
      have z : (ask (.node m arr lo hi) i t).val = 0 := by
        simp only [ask, val_bind, val_ite, c]; split_ifs <;> rfl
      rw [z]
      exact ⟨le_rfl, fun k _ => by positivity, fun _ => rfl⟩

/-! ### The links of the installation, and the oracle -/

theorem links_ok (rk : List ℕ) (hr : ∀ t k, rk[t]? = some k → k = t + 1) (A : Array Spot) : ∀ (ss : List Spot) (j : ℕ) (q : Point),
    EsOk rk j (links A j q ss).val ((List.range' j ss.length).map (· + 1))
  | [], _, _ => trivial
  | s :: ss, j, q => by
    have g : ∀ (o : Option ℕ) (g : ℤ), 0 ≤ g → g ≤ 1 → RefOk rk j (j + 1) (o, g) := fun o g h0 h1 =>
      ⟨h0, by push_cast; omega, fun t _ ht k hk => by rw [hr t k hk]; push_cast; omega⟩
    simp only [links, val_bind, val_pure, List.length_cons, List.range'_succ, List.map_cons]
    refine ⟨?_, links_ok rk hr A ss (j + 1) _⟩
    simp only [link, val_ite, val_bind, val_pure]
    split_ifs <;> exact ⟨g _ _ (by norm_num) (by norm_num), g _ _ (by norm_num) (by norm_num)⟩

theorem tree_ok (P : Array Point) (k : ℕ) (q : Point) (V : List Spot) : HalvesOk ((List.range V.length).map (· + 1)) (halve P 0 k (links V.toArray 0 q V).val).val := by
  refine halve_ok _ _ _ _ le_rfl _ _ ?_
  have h := links_ok ((List.range V.length).map (· + 1)) (fun t k h => by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h; simpa using h2.symm) V.toArray V 0 q
  rwa [← List.range_eq_range'] at h

/-- **The oracle**: every score and every gain that it stores is between 0 and the number of its vertices, for any sources and points. -/
theorem build_size (n : ℕ) (src Z : List Point) : let S := (build n src Z).val
    HalvesOk ((List.range S.spots.size).map (· + 1)) S.tree ∧ ∀ x ∈ S.tree.nums, 0 ≤ x ∧ x ≤ S.spots.size := by
  intro S
  have h : HalvesOk ((List.range S.spots.size).map (· + 1)) S.tree := by
    simp only [S, build, val_bind, val_pure, val_toArrayL, val_mapL, List.size_toArray]
    exact tree_ok _ _ _ _
  exact ⟨h, halve_size _ _ (fun m hm => by obtain ⟨t, h1, rfl⟩ := List.mem_map.1 hm; have := List.mem_range.1 h1; omega) h⟩

/-- **A reading of the oracle**, at any vertex, also outside of the grid. -/
theorem read_size (n : ℕ) (src Z : List Point) (i : ℕ) (v : Point) : let S := (build n src Z).val
    0 ≤ (read S i v).val ∧ (read S i v).val ≤ S.spots.size := by
  intro S
  have h := (build_size n src Z).1
  have pr : ∀ p x y d, 0 ≤ (probe S i p x y d).val ∧ (probe S i p x y d).val ≤ S.spots.size := fun p x y d => by
    simp only [probe, val_bind, val_ite]
    split_ifs
    · obtain ⟨a1, a2, a3⟩ := ask_size S.tree _ h i ((find S.spots d y).val - 1)
      refine ⟨a1, ?_⟩
      by_cases l : (find S.spots d y).val - 1 < S.spots.size
      · have := a2 ((find S.spots d y).val - 1 + 1) (by rw [List.getElem?_map, List.getElem?_range l]; rfl); omega
      · rw [a3 (by simpa using l)]; positivity
    all_goals exact ⟨le_rfl, by positivity⟩
  have be : ∀ p x y ds, 0 ≤ (best S i p x y ds).val ∧ (best S i p x y ds).val ≤ S.spots.size := fun p x y ds => by
    induction ds with
    | nil => exact ⟨le_rfl, by simp [best]⟩
    | cons d ds ih =>
      have := pr p x y d
      simp only [best, val_bind, val_pure]; omega
  simp only [read, val_bind]
  exact be _ _ _ _

end DynLIS.CubeBlock.K4
