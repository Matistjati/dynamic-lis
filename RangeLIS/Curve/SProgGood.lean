import RangeLIS.Curve.SProg

/-!
# S4: the whole program

**Paper:** `lem:flags`, `lem:term-tests`.  `prodScreen_good` belongs to `lem:flags`.

**`prodScreen_good`**: from least paths, values and tests of the factors, a `Screen` in the sense of `Basic.lean` for the difference of the product, extended by zero.  At most `∑ N k + 2 K` boxes are flagged: the failures at the factors, and twice the number of events on the product.
A list of `m` boxes costs at most `prodκ (m + 1) + prodρ`.  **`prodScreen_narrow`**: the same on the domain `l_i ≤ j` itself.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

variable {ν : Type} [Inhabited ν] {W : Walker ν} {f : ℕ → Factor} {n e : ℕ} {S : Shape} {c₀ : ℤ} {D : Bool → Mat} {can : Bool → ℤ × ℤ → ℕ → ℤ} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {N : ℕ → ℕ} {κ κp ρ : ℕ} {τ : ℕ → ℕ}

/-- The difference of the product between the dates. -/
def gap (D : Bool → Mat) : Mat := fun x j => D true x j - D false x j

/-- The price for each member of a list. -/
def prodκ (n e κ : ℕ) (κp : ℕ := κ) : ℕ := n * (κ + 4) + e * (κ + 1) + 8 * κp + 3 * κ + 24

/-- The price of one call. -/
def prodρ (n ρ : ℕ) (τ : ℕ → ℕ) : ℕ := 8 * ρ + ∑ k ∈ Finset.range n, τ k

/-- What `diffT` returns for a member with the pair `x`. -/
def PairAns (n : ℕ) (D : Bool → Mat) (can : Bool → ℤ × ℤ → ℕ → ℤ) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (x : ℤ × ℤ) (r : Pair ν) : Prop :=
  (r.cut = (.of fun d => (List.range' 0 (n + 1)).map (can d x)) ∧ r.gain = gap D x.1 x.2) ∧ ∀ d, (r.note d).length = n ∧ ∀ k ν, (r.note d)[k]? = some ν → Note k d (can d x k) (can d x (k + 1)) ν

theorem diffT_spec {α : Type} (hW : W.Good f n S D can Note N κ ρ τ κp) (L : List α) (u : α → ℤ × ℤ) (hu : ∀ a ∈ L, S.Feas (u a).1 (u a).2) (ho : L.Pairwise fun a b => (u a).1 ≤ (u b).1 ∧ (u a).2 ≤ (u b).2) :
    List.Forall₂ (fun a => PairAns n D can Note (u a)) L (diffT W (L.map u)).val ∧ (diffT W (L.map u)).cost ≤ 2 * (κp * (L.length + 1) + ρ) + (L.length + 1) := by
  have h := fun d => hW.path d (L.map u) (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hu a ha) (List.pairwise_map.2 ho)
  obtain ⟨a1, a2⟩ := h false
  obtain ⟨b1, b2⟩ := h true
  replace a1 := forall₂_maps a1
  replace b1 := forall₂_maps b1
  rw [List.length_map] at a2 b2
  have al := a1.length_eq
  simp only [diffT, val_bind, cost_bind]
  obtain ⟨z1, z2⟩ := zipT_spec (pairOf (ν := ν)) (W.path false (L.map u)).val (W.path true (L.map u)).val
  refine ⟨?_, by omega⟩
  rw [z1]
  clear z1 z2 al a2 b2 h
  generalize (W.path false (L.map u)).val = A at a1
  generalize (W.path true (L.map u)).val = B at b1
  clear hu ho
  induction a1 generalizing B with
  | nil => exact List.Forall₂.nil
  | @cons a x L A h _ ih =>
    cases b1 with
    | @cons _ y _ B g1 g2 =>
      refine List.Forall₂.cons ⟨⟨StoredPair.of_eq fun d => ?_, ?_⟩, fun d => ?_⟩ (ih B g2)
      · cases d
        · exact h.1.1
        · exact g1.1.1
      · change y.2.2 - x.2.2 = _; rw [h.1.2, g1.1.2]; rfl
      · cases d
        · exact h.2
        · exact g1.2

theorem zipT_len {α β γ : Type} (g : α → β → γ) (A : List α) (B : List β) : (zipT g A B).val.length ≤ A.length := by
  rw [(zipT_spec g A B).1, List.length_zipWith]; exact min_le_left _ _

theorem judgeT_cost {C : List Clip} {P Q U V : List (Pair ν)} {l B : ℕ} (hC : C.length = l) (hP : P.length = l) (hU : U.length = l) {K : List (Cuts ν)} (hK : List.zipWith (fun p q => (⟨p.cut, q.cut, p.note, q.note⟩ : Cuts ν)) P Q = K) (hl : K.length = l)
    (hB : (factorsT W n 0 K (K.map fun _ => true)).cost ≤ B) : (judgeT W n C P Q U V).cost ≤ 7 * (l + 1) + B := by
  obtain ⟨k1, k2⟩ := zipT_spec (fun (p q : Pair ν) => (⟨p.cut, q.cut, p.note, q.note⟩ : Cuts ν)) P Q
  rw [hK] at k1
  have a1 := (zipT_spec (fun (p q : Pair ν) => (p.gain, q.gain)) P Q).2
  have a2 := zipT_len (fun (p q : Pair ν) => (p.gain, q.gain)) P Q
  have b1 := (zipT_spec (fun (p q : Pair ν) => (p.gain, q.gain)) U V).2
  simp only [judgeT, cost_bind, val_mapL, cost_mapL, k1, hl]
  generalize zipT (fun (p q : Pair ν) => (p.gain, q.gain)) P Q = a at a1 a2 ⊢
  generalize zipT (fun (p q : Pair ν) => (p.gain, q.gain)) U V = b at b1 ⊢
  have c1 := (zipT_spec (fun (x y : ℤ × ℤ) => (x, y)) a.val b.val).2
  generalize zipT (fun (x y : ℤ × ℤ) => (x, y)) a.val b.val = c at c1 ⊢
  have g1 := (zipT_spec (fun (x : Clip) (y : (ℤ × ℤ) × ℤ × ℤ) => (x, y)) C c.val).2
  have g2 := zipT_len (fun (x : Clip) (y : (ℤ × ℤ) × ℤ × ℤ) => (x, y)) C c.val
  generalize zipT (fun (x : Clip) (y : (ℤ × ℤ) × ℤ × ℤ) => (x, y)) C c.val = g at g1 g2 ⊢
  have h1 := (zipT_spec (fun (h : Clip × (ℤ × ℤ) × ℤ × ℤ) (t : Bool) => answer h.1 h.2 t) g.val (factorsT W n 0 K (K.map fun _ => true)).val).2
  omega

theorem boxesT_spec (hf : ∀ k < n, (f k).Good) (hD : Value f n D) (gS : S.Good) (hS : ∀ i j, Joined f n i j ↔ S.Feas i j) (hc : ∀ x, S.Row x → c₀ ≤ S.adm x) {K : ℕ} (hK : Masks S K (gap D)) (he : S.hi - S.lo ≤ 2 ^ e)
    (hW : W.Good f n S D can Note N κ ρ τ κp) {L : List Box} (hL : ∀ b ∈ L, b.In (rect S c₀)) (o : Ordered L) :
    List.Forall₂ (fun b o => ∀ c ∈ o, ∀ p j, b.Has p j → wide S (gap D) p j = c) L (boxesT W n e L).val ∧ (boxesT W n e L).val.countP Option.isNone ≤ (∑ k ∈ Finset.range n, N k) + 2 * K ∧
      (boxesT W n e L).cost ≤ prodκ n e κ κp * (L.length + 1) + prodρ n ρ τ := by
  classical
  obtain ⟨cl, hcl⟩ : ∃ cl : Box → Clip, cl = fun b => (clipOneT W.low e b).val := ⟨_, rfl⟩
  have ok : ∀ b ∈ L, Clipped S b (cl b) := fun b hb => hcl ▸ (clip_ok gS hW he (hL b hb)).1
  have feas := fun b hb => clip_feas gS (hL b hb) (ok b hb)
  have ord : L.Pairwise fun a b => (cl a).box.r₂ ≤ (cl b).box.r₁ ∧ (cl a).box.c₂ ≤ (cl b).box.c₁ := by
    rw [Ordered, List.pairwise_iff_getElem] at o
    rw [List.pairwise_iff_getElem]
    exact fun i j hi hj hij => clip_order gS (hL _ (List.getElem_mem hi)) (hL _ (List.getElem_mem hj)) (o i j hi hj hij) (ok _ (List.getElem_mem hi)) (ok _ (List.getElem_mem hj))
  have ordm : ∀ {R : Box → Box → Prop}, (∀ a ∈ L, ∀ b ∈ L, (cl a).box.r₂ ≤ (cl b).box.r₁ → (cl a).box.c₂ ≤ (cl b).box.c₁ → R a b) → L.Pairwise R := fun {R} h => by
    rw [List.pairwise_iff_getElem] at ord ⊢
    exact fun i j hi hj hij => h _ (List.getElem_mem hi) _ (List.getElem_mem hj) (ord i j hi hj hij).1 (ord i j hi hj hij).2
  obtain ⟨C1, C2⟩ := each_spec (clipOneT W.low e) L fun b hb => (clip_ok gS hW he (hL b hb)).2
  rw [← hcl] at C1
  obtain ⟨P1, P2⟩ := diffT_spec hW L (fun b => (cl b).lo) (fun b hb => (feas b hb).1.1) (ordm fun a ha b hb h1 h2 => ⟨(feas a ha).2.1.1.trans h1, (feas a ha).2.1.2.trans h2⟩)
  obtain ⟨Q1, Q2⟩ := diffT_spec hW L (fun b => (cl b).hi) (fun b hb => (feas b hb).1.2.1) (ordm fun a ha b hb h1 h2 => ⟨h1.trans (feas b hb).2.1.1, h2.trans (feas b hb).2.1.2⟩)
  obtain ⟨U1, U2⟩ := diffT_spec hW L (fun b => (cl b).up) (fun b hb => (feas b hb).1.2.2.1) (ordm fun a ha b hb h1 h2 => ⟨(feas a ha).2.1.1.trans h1, h2.trans (feas b hb).2.1.2⟩)
  obtain ⟨V1, V2⟩ := diffT_spec hW L (fun b => (cl b).down) (fun b hb => (feas b hb).1.2.2.2) (ordm fun a ha b hb h1 h2 => ⟨h1.trans (feas b hb).2.1.1, (feas a ha).2.2.2.trans (h2.trans (feas b hb).2.2.1)⟩)
  -- the least paths are ordered
  have low : ∀ b ∈ L, ∀ d, Canon f n d (cl b).box.r₁ (cl b).box.c₁ (can d (cl b).lo) := fun b hb d => hW.canon d _ (feas b hb).1.1
  have high : ∀ b ∈ L, ∀ d, Canon f n d (cl b).box.r₂ (cl b).box.c₂ (can d (cl b).hi) := fun b hb d => hW.canon d _ (feas b hb).1.2.1
  -- each box with its two answers
  obtain ⟨Z, ⟨Z1, Z2, Z3⟩, Z4⟩ := three P1 Q1
  have ZL : ∀ z ∈ Z, z.1 ∈ L := fun z hz => Z1 ▸ List.mem_map_of_mem (f := fun z : Box × Pair ν × Pair ν => z.1) hz
  let s : Box × Pair ν × Pair ν → Bool → ℕ → ν := fun z d k => (z.2.1.note d).getD k default
  let t : Box × Pair ν × Pair ν → Bool → ℕ → ν := fun z d k => (z.2.2.note d).getD k default
  have okp : ∀ z ∈ Z, ∀ k < n, (placeAt (fun d => can d (cl z.1).lo) (fun d => can d (cl z.1).hi) (s z) (t z) k).Ok f Note k := fun z hz k hk => by
    have hb := ZL z hz
    obtain ⟨⟨-, a1⟩, -, a2⟩ := Z4 z hz
    refine ⟨fun d => ?_, fun d => ?_, fun d => ?_⟩ <;> simp only [placeAt, StoredPair.of_at]
    · have g := canon_ordered hf (feas _ hb).2.1.1 (feas _ hb).2.1.2 (low _ hb d) (high _ hb d)
      exact ⟨⟨g k hk.le, g (k + 1) hk⟩, (low _ hb d).1.1.2 k hk, (high _ hb d).1.1.2 k hk⟩
    · have h1 : k < (z.2.1.note d).length := by rw [(a1 d).1]; exact hk
      have := (a1 d).2 k ((z.2.1.note d).getD k default) (by simp [List.getElem?_eq_getElem h1])
      exact this
    · have h1 : k < (z.2.2.note d).length := by rw [(a2 d).1]; exact hk
      have := (a2 d).2 k ((z.2.2.note d).getD k default) (by simp [List.getElem?_eq_getElem h1])
      exact this
  have next : Z.Pairwise fun z z' => ∀ k ≤ n, ∀ d, can d (cl z.1).hi k ≤ can d (cl z'.1).lo k := by
    have : L.Pairwise fun a b => ∀ k ≤ n, ∀ d, can d (cl a).hi k ≤ can d (cl b).lo k := ordm fun a ha b hb h1 h2 k hk d => canon_ordered hf h1 h2 (high a ha d) (low b hb d) k hk
    rw [← Z1] at this
    exact List.pairwise_map.1 this
  have start : ∀ Z : List (Box × Pair ν × Pair ν), List.Forall₂ (fun z t => t = true → ∀ i < 0, Test (f i) (shade (fun d => can d (cl z.1).lo) (fun d => can d (cl z.1).hi) i)) Z (Z.map fun _ => true) ∧ (Z.map fun _ => true).countP (fun t => !t) = 0 := fun Z => by
    induction Z with
    | nil => exact ⟨List.Forall₂.nil, rfl⟩
    | cons a L ih => exact ⟨List.Forall₂.cons (fun _ i hi => absurd hi (Nat.not_lt_zero _)) ih.1, by simp⟩
  obtain ⟨F1, F2, F3⟩ := factors_spec hW.test (fun z d => can d (cl z.1).lo) (fun z d => can d (cl z.1).hi) s t okp next n 0 _ (by omega) (start Z).1
  rw [(start Z).2] at F2
  simp only [Nat.zero_add] at F2 F3
  have zl : Z.length = L.length := by rw [← Z1, List.length_map]
  rw [zl] at F3
  -- the lists that are joined
  obtain ⟨K, hK'⟩ : ∃ K : List (Cuts ν), K = Z.map fun z => cutsAt (fun d => can d (cl z.1).lo) (fun d => can d (cl z.1).hi) (s z) (t z) 0 n := ⟨_, rfl⟩
  have K1 : List.zipWith (fun p q => (⟨p.cut, q.cut, p.note, q.note⟩ : Cuts ν)) (diffT W (L.map fun b => (cl b).lo)).val (diffT W (L.map fun b => (cl b).hi)).val = K := by
    rw [← Z2, ← Z3, zip_maps, hK']
    refine List.map_congr_left fun z hz => ?_
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := Z4 z hz
    have e1 : z.2.1.note = .of fun d => (List.range' 0 n).map (s z d) := StoredPair.of_eq fun d => by have := list_tab (z.2.1.note d); rwa [(a2 d).1] at this
    have e2 : z.2.2.note = .of fun d => (List.range' 0 n).map (t z d) := StoredPair.of_eq fun d => by have := list_tab (z.2.2.note d); rwa [(b2 d).1] at this
    simp only [cutsAt, ← e1, ← e2, a1.1, b1.1]
  have Kt : (K.map fun _ => true) = Z.map fun _ => true := by rw [hK', List.map_map]; rfl
  rw [← hK', ← Kt] at F1 F2 F3
  have F1 : List.Forall₂ (fun b t => t = true → ∀ i < n, Test (f i) (shade (fun d => can d (cl b).lo) (fun d => can d (cl b).hi) i)) L (factorsT W n 0 K (K.map fun _ => true)).val := by
    rw [← Z1]; exact List.forall₂_map_left_iff.2 F1
  have g1 := zip_const (g := fun (p q : Pair ν) => (p.gain, q.gain)) (w := fun b => (gap D (cl b).lo.1 (cl b).lo.2, gap D (cl b).hi.1 (cl b).hi.2)) P1 Q1 fun a b c h1 h2 => by rw [h1.1.2, h2.1.2]
  have g2 := zip_const (g := fun (p q : Pair ν) => (p.gain, q.gain)) (w := fun b => (gap D (cl b).up.1 (cl b).up.2, gap D (cl b).down.1 (cl b).down.2)) U1 V1 fun a b c h1 h2 => by rw [h1.1.2, h2.1.2]
  have val : (boxesT W n e L).val = List.zipWith (fun b t => answer (cl b) (cornerGains (gap D) (cl b)) t) L (factorsT W n 0 K (K.map fun _ => true)).val := by
    simp only [boxesT, judgeT, val_bind, C1, val_mapL, List.map_map, Function.comp_def, (zipT_spec _ _ _).1, K1, g1, g2, zip_maps]
    exact zip_left _ _ _ _
  rw [val]
  refine ⟨?_, ?_, ?_⟩
  · exact zip_all F1 fun b hb t ht => answer_right gS hf hD hS hW.canon (hL b hb) (ok b hb) ht
  · have g1 := count_zip (g := fun b t => answer (cl b) (cornerGains (gap D) (cl b)) t) (p := Option.isNone) (q := fun b => decide (¬ FlatOn (rect S c₀).Feas (wide S (gap D)) b)) (r := fun t => !t) F1
      fun b hb t _ hn => (answer_flag gS (hL b hb) (ok b hb) hn).imp decide_eq_true fun h => by rw [h]; rfl
    have g2 := nonflat_two (masks_wide hc hK) (B := fun i : Fin L.length => L.get i) fun i i' hi => List.pairwise_iff_getElem.1 o i i' i.2 i'.2 hi
    rw [places_get L fun b => ¬ FlatOn (rect S c₀).Feas (wide S (gap D)) b] at g2
    omega
  · have J := judgeT_cost (W := W) (n := n) (C := L.map cl) (V := (diffT W (L.map fun b => (cl b).down)).val) (List.length_map _) P1.length_eq.symm U1.length_eq.symm K1 (by rw [hK', List.length_map, zl])
      (B := n * ((κ + 4) * (L.length + 1)) + ∑ i ∈ Finset.range n, τ i + 1) F3
    simp only [boxesT, cost_bind, C1, val_mapL, List.map_map, Function.comp_def, cost_mapL, List.length_map]
    generalize diffT W (L.map fun b => (cl b).lo) = d₁ at P2 J ⊢
    generalize diffT W (L.map fun b => (cl b).hi) = d₂ at Q2 J ⊢
    generalize diffT W (L.map fun b => (cl b).up) = d₃ at U2 J ⊢
    generalize diffT W (L.map fun b => (cl b).down) = d₄ at V2 J ⊢
    generalize (judgeT W n (L.map cl) d₁.val d₂.val d₃.val d₄.val).cost = j at J ⊢
    generalize (traverseL (clipOneT W.low e) L).cost = c at C2 ⊢
    have e1 : prodκ n e κ κp * (L.length + 1) = n * ((κ + 4) * (L.length + 1)) + (3 * κ + e * (κ + 1) + 2 + 1) * (L.length + 1) + 8 * (κp * (L.length + 1)) + 21 * (L.length + 1) := by unfold prodκ; ring
    rw [e1, prodρ]
    omega

theorem valuesT_spec (gS : S.Good) (hW : W.Good f n S D can Note N κ ρ τ κp) {L : List (ℤ × ℤ)} (hL : ∀ x ∈ L, (rect S c₀).Feas x.1 x.2) (o : OrderedPts L) :
    (valuesT W L).val = L.map (fun x => wide S (gap D) x.1 x.2) ∧ (valuesT W L).cost ≤ prodκ n e κ κp * (L.length + 1) + prodρ n ρ τ := by
  have one : ∀ x ∈ L, (liftT W.low x).val = ((x.1, max x.2 (S.adm x.1)), decide (x.2 < S.adm x.1)) ∧ (liftT W.low x).cost ≤ κ + 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := hW.low _ (rect_feas.1 (hL x hx)).1
    simp only [liftT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1]
    exact ⟨trivial, by omega⟩
  obtain ⟨C1, C2⟩ := each_spec (liftT W.low) L fun x hx => (one x hx).2
  rw [List.map_congr_left fun x hx => (one x hx).1] at C1
  obtain ⟨P1, P2⟩ := diffT_spec hW L (fun x => (x.1, max x.2 (S.adm x.1))) (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := rect_feas.1 (hL x hx)
      exact ⟨h1, le_max_right _ _, max_lt h3 (gS.full _ h1)⟩) (by
      rw [OrderedPts, List.pairwise_iff_getElem] at o
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have := o i j hi hj hij
      have := gS.mono _ _ (rect_feas.1 (hL _ (List.getElem_mem hi))).1 (rect_feas.1 (hL _ (List.getElem_mem hj))).1 this.1
      exact ⟨by omega, by dsimp only; omega⟩)
  simp only [valuesT, val_bind, cost_bind, C1, val_mapL, List.map_map, Function.comp_def, cost_mapL, List.length_map, (zipT_spec _ _ _).1]
  refine ⟨?_, ?_⟩
  · have same : List.Forall₂ (fun x (c : (ℤ × ℤ) × Bool) => c = ((x.1, max x.2 (S.adm x.1)), decide (x.2 < S.adm x.1))) L (L.map fun x => ((x.1, max x.2 (S.adm x.1)), decide (x.2 < S.adm x.1))) := by
      rw [List.forall₂_map_right_iff, List.forall₂_same]; exact fun _ _ => rfl
    refine zip_const same P1 fun x c p h1 h2 => ?_
    rw [h1, h2.1.2]
    unfold wide
    by_cases h : S.adm x.1 ≤ x.2
    · dsimp only; rw [if_pos h, if_neg (by rw [decide_eq_true_eq]; omega), max_eq_left h]
    · dsimp only; rw [if_neg h, if_pos (by rw [decide_eq_true_eq]; omega)]
  · have z := (zipT_spec (fun (c : (ℤ × ℤ) × Bool) (p : Pair ν) => if c.2 then 0 else p.gain) (L.map fun x => ((x.1, max x.2 (S.adm x.1)), decide (x.2 < S.adm x.1))) (diffT W (L.map fun x => (x.1, max x.2 (S.adm x.1)))).val).2
    rw [List.length_map] at z
    have e1 : prodκ n e κ κp * (L.length + 1) = (n * (κ + 4) + e * (κ + 1)) * (L.length + 1) + 8 * (κp * (L.length + 1)) + (κ + 1 + 1) * (L.length + 1) + 2 * (κ * (L.length + 1)) + 22 * (L.length + 1) := by unfold prodκ; ring
    rw [e1, prodρ]
    omega

/-- **The screen of the product**, for its difference extended by zero to all rows and columns. -/
theorem prodScreen_good (hf : ∀ k < n, (f k).Good) (hD : Value f n D) (gS : S.Good) (hS : ∀ i j, Joined f n i j ↔ S.Feas i j) (hc : ∀ x, S.Row x → c₀ ≤ S.adm x) {K : ℕ} (hK : Masks S K (gap D)) (he : S.hi - S.lo ≤ 2 ^ e)
    (hW : W.Good f n S D can Note N κ ρ τ κp) : (prodScreen W n e).Good (rect S c₀) (wide S (gap D)) (prodκ n e κ κp) ((∑ k ∈ Finset.range n, N k) + 2 * K) (prodρ n ρ τ) :=
  ⟨fun _ hL o => valuesT_spec gS hW hL o, fun _ hL o => boxesT_spec hf hD gS hS hc hK he hW hL o⟩

/-- **On the domain of the product.** -/
theorem prodScreen_narrow (hf : ∀ k < n, (f k).Good) (hD : Value f n D) (gS : S.Good) (hS : ∀ i j, Joined f n i j ↔ S.Feas i j) {K : ℕ} (hK : Masks S K (gap D)) (he : S.hi - S.lo ≤ 2 ^ e)
    (hW : W.Good f n S D can Note N κ ρ τ κp) : (prodScreen W n e).Good S (gap D) (prodκ n e κ κp) ((∑ k ∈ Finset.range n, N k) + 2 * K) (prodρ n ρ τ) := by
  have hc : ∀ x, S.Row x → S.adm S.lo ≤ S.adm x := fun x hx => gS.mono _ _ ⟨le_rfl, hx.1.trans_lt hx.2⟩ hx hx.1
  exact (prodScreen_good hf hD gS hS hc hK he hW).narrow hc

end RangeLIS.Curve
