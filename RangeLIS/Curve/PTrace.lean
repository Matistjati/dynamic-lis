import RangeLIS.Curve.PEdges

/-!
# P5, "the full endpoint paths": `traceGood`

**Paper:** `lem:sources`.

`trace_spec`: induction on the tree.  A row of P4 gives the edges behind the cut where a source begins, and the true terminal there; the starting child continues from this terminal.  The price is a sum over the levels, not a product, beyond that of the rows (`solveC`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Visit Joint)
open RangeLIS.Curve.Low (scores)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open Steps

theorem trace_price {E U Lv X κ g f b D S Sal T₁ Y T₂ T₃ Sp T₄ V : ℕ} (hE : 2 ≤ E) (hU : 19 ≤ U) (hL : 1 ≤ Lv) (hX : 1 ≤ X)
    (hrow : 1 + (((κ + 1) * b + 1) + (Y + (b + 1))) ≤ U * (2 * E * Lv) * (X * ((1 + g + f) * (b + D)) + (S + Sal)) + 1) (hb : 1 ≤ b)
    (h1 : T₁ ≤ (κ + 1) * b + 1) (h2 : T₂ ≤ b + 1) (h3 : T₃ ≤ (g + 2 + 1) * b + 1) (h4 : Sp ≤ (2 * (U * Lv * (X * f)) + f + 5) * b + V + 6 * (g + 1)) (h5 : T₄ ≤ b + 1) (hV : V ≤ 2 * (U * Lv * (X * (f * D) + Sal)) + (g + 1)) :
    1 + (T₁ + (Y + (T₂ + (T₃ + (Sp + T₄))))) ≤ 2 * (U * (2 * E * Lv) * (X * ((1 + g + f) * (b + D)) + (S + Sal))) + 1 := by
  set A := U * Lv with hA
  set Z := X * ((1 + g + f) * (b + D)) + (S + Sal) with hZ
  set Y₀ := (1 + g + f) * (b + D) with hY₀
  have y1 : Y₀ ≤ Z := (Nat.le_mul_of_pos_left _ hX).trans (Nat.le_add_right _ _)
  have y2 : f * b ≤ Y₀ := Nat.mul_le_mul (by omega) (by omega)
  have y3 : g * b ≤ Y₀ := Nat.mul_le_mul (by omega) (by omega)
  have y4 : b ≤ Y₀ := (by omega : b ≤ b + D).trans (Nat.le_mul_of_pos_left _ (by omega))
  have y5 : g + 1 ≤ Y₀ := (by omega : g + 1 ≤ 1 + g + f).trans (Nat.le_mul_of_pos_right _ (by omega))
  have k1 : 2 * (A * (X * f)) * b + 2 * (A * (X * (f * D) + Sal)) ≤ 2 * (A * Z) := by
    calc _ = 2 * (A * (X * (f * (b + D)) + Sal)) := by ring
      _ ≤ 2 * (A * Z) := by
        have : X * (f * (b + D)) ≤ X * Y₀ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have k2 : 19 * Z ≤ A * Z := Nat.mul_le_mul_right _ (hU.trans (Nat.le_mul_of_pos_right _ hL))
  have k3 : 4 * (A * Z) ≤ U * (2 * E * Lv) * Z := by
    calc _ = U * (2 * 2 * Lv) * Z := by rw [hA]; ring
      _ ≤ _ := by gcongr
  have e4 : (2 * (A * (X * f)) + f + 5) * b = 2 * (A * (X * f)) * b + f * b + 5 * b := by ring
  have e3 : (g + 2 + 1) * b = g * b + 3 * b := by ring
  rw [e4] at h4
  rw [e3] at h3
  omega

variable {ν : Type} [Inhabited ν] {W : Field} {T : Tools ν} {Note : Role → ℤ → ℤ → ν → Prop} {PG : Role → ℕ} {κ φ n b h F U : ℕ}

/-- A right list of ordered points. -/
structure Asks (W : Field) (lo hi : ℤ) (L : List (ℤ × ℤ)) : Prop where
  order : OrderedPts L
  mem : ∀ q ∈ L, (lo ≤ q.1 ∧ q.1 ≤ hi) ∧ (W.p q.1).2 ≤ q.2 ∧ q.2 ≤ W.e

def traceC (W : Field) (PG : Role → ℕ) (U κ φ n m F : ℕ) (N : Nest m) (w y : ℤ) (l : ℕ) : ℕ := 2 * (U * levels n m * ((κ + 1) * (φ + 1) * ((1 + N.width + m * F) * (l + W.count w y)) + N.allow PG)) + 1

/-- An answer: the trail on the whole route, and the change of the value. -/
def Traced (W : Field) (Note : Role → ℤ → ℤ → ν → Prop) (y : ℤ) (route : ℤ → List Role) (x : ℤ × ℤ) (a : List (Visit ν) × ℤ) : Prop :=
  Trail W Note x.1 x.2 (route x.1) a.1 ∧ a.2 = scores W.now W.p y x.1 x.2 - scores W.P W.p y x.1 x.2

/-- What is known of a source with its terminal at the cut where it begins, and the edges behind. -/
structure Bit.Ok (W : Field) (Note : Role → ℤ → ℤ → ν → Prop) (g : ℕ) (cut a : ℕ → ℤ) (n₁ : ℤ) (id : ℕ → ℕ) (x : ℤ × ℤ) (b : Bit ν) : Prop where
  name : b.1 = x.1
  start : b.2.1 ≤ g ∧ a b.2.1 ≤ x.1 ∧ x.1 ≤ top n₁ a b.2.1 ∧ ∀ k' < b.2.1, x.1 < a k'
  path : ∃ p, (W.src g cut a n₁).row.IsPath x.1 x.2 p ∧ b.2.2.1 = p.getD b.2.1 0
  rest : Trail W Note x.1 x.2 ((List.range' b.2.1 (g - b.2.1)).map (roleOf cut a n₁ id)) b.2.2.2 ∧ From b.2.2.1 x.2 b.2.2.2

/-- The order of these terminals: "S1 gives consistency and order of all coincident cuts". -/
theorem Bit.Ok.order {g : ℕ} {cut a : ℕ → ℤ} {n₁ : ℤ} {id : ℕ → ℕ} {D : ℕ} (hR : (W.src g cut a n₁).row.Good D) {x x' : ℤ × ℤ} {c c' : Bit ν} (h : c.Ok W Note g cut a n₁ id x) (h' : c'.Ok W Note g cut a n₁ id x')
    (hx : (a g ≤ x.1 ∧ x.1 ≤ n₁) ∧ (W.p x.1).2 ≤ x.2 ∧ x.2 ≤ W.e) (hx' : (a g ≤ x'.1 ∧ x'.1 ≤ n₁) ∧ (W.p x'.1).2 ≤ x'.2 ∧ x'.2 ≤ W.e) (ho : x.1 ≤ x'.1 ∧ x.2 ≤ x'.2) : c.1 ≤ c'.1 ∧ c'.2.1 ≤ c.2.1 ∧ (c.2.1 = c'.2.1 → c.2.2.1 ≤ c'.2.2.1) := by
  refine ⟨by rw [h.name, h'.name]; exact ho.1, ?_, fun e => ?_⟩
  · by_contra q
    have := h'.start.2.2.2 c.2.1 (by omega)
    have := h.start.2.1
    omega
  · obtain ⟨p, h1, h2⟩ := h.path
    obtain ⟨p', h3, h4⟩ := h'.path
    rw [h2, h4, ← e]
    exact hR.path_mono (Nat.zero_add _) hx.1.1 ho.1 hx'.1.2 (isPath_iff.1 h1) (isPath_iff.1 h3) hx.2 hx'.2 ho.2 _ h.start.1

/-- **The full endpoint paths at a node.** -/
theorem trace_spec (hF : 1 ≤ F) (hU : 12102 * (lg n + 2) ^ 3 ≤ U) (hd : W.e - W.d < 2 ^ b) (hbn : b ≤ lg n + 1) (hh : h ≤ lg n + 1) : ∀ {m : ℕ} (N : Nest m) {w y lo hi : ℤ}, W.Good lo hi → N.Ok W w y lo hi → N.Below F →
    T.Good W lo hi κ → N.Served W Note κ φ T.desk PG → ∀ L : List (ℤ × ℤ), L.length < 2 ^ h → Asks W lo hi L →
    List.Forall₂ (Traced W Note y N.route) L (N.pathsT T b h L).val ∧ (N.pathsT T b h L).cost ≤ traceC W PG U κ φ n m F N w y L.length
  | m, .zero, w, y, lo, hi, hW, hN, hB, hT, hS, L, hl, hL => by
    obtain ⟨a1, a2, a3⟩ := hN
    have ev : ((Nest.zero : Nest m).pathsT T b h L).val = L.map fun _ => ([], 0) := by cases m <;> rfl
    have ec : ((Nest.zero : Nest m).pathsT T b h L).cost = L.length + 1 := by cases m <;> rfl
    rw [ev, ec]
    constructor
    · refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun q hq => ?_)
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hL.mem q hq
      have e : q.1 = lo := le_antisymm (h2.trans a2) h1
      have s : (W.p q.1).1 = y := by rw [e]; exact a3 (le_antisymm (h1.trans h2) a2)
      refine ⟨?_, by rw [scores_start s, scores_start s]; rfl⟩
      rw [Nest.route]; exact Trail.nil
    · unfold traceC
      have u1 : 1 ≤ U := le_trans (Nat.succ_le_of_lt (by positivity)) hU
      have : L.length ≤ (κ + 1) * (φ + 1) * ((1 + (Nest.zero : Nest m).width + m * F) * (L.length + W.count w y)) :=
        (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      refine Nat.add_le_add_right (this.trans ((Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos u1 (levels_pos n m))).trans (Nat.le_mul_of_pos_left _ (by norm_num))))) _
  | m + 1, .row w' g cut a n₁ id kid, w, y, lo, hi, hW, hN, hB, hT, hS, [], hl, hL => ⟨.nil, Nat.le_add_left _ _⟩
  | m + 1, .row w' g cut a n₁ id kid, w, y, lo, hi, hW, hN, hB, hT, hS, q :: L, hl, hL => by
    have cs := hN.cuts
    have hN' := hN
    obtain ⟨⟨-, rfl, rfl, rfl, -⟩, h3, h4⟩ := hN'
    set L₀ := q :: L with hL₀
    have Lp : 1 ≤ L₀.length := by rw [hL₀, List.length_cons]; omega
    set R := (W.src g cut a n₁).row with hR
    have hRg : R.Good (W.count w (cut g)) := cs.good hW
    -- the row
    set f : ℤ × ℤ → Req := fun q => ⟨q.1, (T.low q.1).val, q.2, q.2⟩ with hf
    set A := L₀.map f with hA
    have Al : A.length = L₀.length := List.length_map _
    have Ar : R.Reqs A := ⟨List.pairwise_map.2 hL.order, fun r hr => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hr
      obtain ⟨h1, h2⟩ := hL.mem q' hq'
      exact ⟨h1, (hT.low _ h1.1 h1.2).1, h2.1, le_rfl, h2.2⟩⟩
    obtain ⟨p1, p2⟩ := row_call hF hU hd hbn hh hW hN hB hT hS (by rw [Al]; exact Lp) (by rw [Al]; exact hl) Ar
    set Y := rowT (T.crew cut a n₁ id fun k => (kid k).solveT T b h) g b h A with hY
    have ways : List.Forall₂ (fun (x : ℤ × ℤ) w => x ∈ L₀ ∧ (f x).Ok R (fun k => Note (roleOf cut a n₁ id k)) w) L₀ Y.val := forall₂_mem (List.forall₂_map_left_iff.1 p1)
    -- the cut where a source begins
    obtain ⟨z1, z2⟩ := zipT_spec (fun (q : ℤ × ℤ) (w : Way ν) => (q.1, w)) L₀ Y.val
    set X₀ := (zipT (fun (q : ℤ × ℤ) (w : Way ν) => (q.1, w)) L₀ Y.val).val with hX₀
    have Xl : X₀.length = L₀.length := by rw [z1, List.length_zipWith, ← ways.length_eq, min_self]
    have tails : List.Forall₂ (fun (x : ℤ × ℤ) (z : ℤ × Way ν) => Bit.Ok W Note g cut a n₁ id x (z.1, (tailT (roleOf cut a n₁ id) a z.1 0 z.2.low z.2.lowN).val) ∧ (tailT (roleOf cut a n₁ id) a z.1 0 z.2.low z.2.lowN).cost ≤ g + 2) L₀ X₀ := by
      rw [z1]
      refine forall₂_zipWith (P := fun x y => x ∈ L₀ ∧ x = y) (fun x x' w h1 h2 => ?_) (List.forall₂_same.2 fun x hx => ⟨hx, rfl⟩) ways
      obtain ⟨hx, rfl⟩ := h1
      obtain ⟨⟨m1, m2⟩, m3⟩ := hL.mem x hx
      obtain ⟨s, hs, s1, s2, s3⟩ := start_exists cs.names m1 m2
      obtain ⟨-, ⟨r2, r3⟩, -⟩ := h2.2.parts
      obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5⟩ := tail_spec (Note := Note) (id := id) (W := W) (cut := cut) (n₁ := n₁) (j := x.2) cs.names s1 s3 g 0 w.low w.lowN (Nat.zero_add g) (Nat.zero_le s) hs h2.2.low h2.2.lowN
      refine ⟨⟨rfl, ?_, ⟨w.low, r2, ?_⟩, ?_, t4⟩, t5⟩
      · simp only [t1]; exact ⟨hs, s1, s2, s3⟩
      · simp only [t1]; exact t2
      · simp only [t1]; exact t3
    set B : List (Bit ν) := X₀.map fun z => (z.1, (tailT (roleOf cut a n₁ id) a z.1 0 z.2.low z.2.lowN).val) with hB'
    have Bl : B.length = L₀.length := by rw [hB', List.length_map, Xl]
    have bits : List.Forall₂ (fun (x : ℤ × ℤ) (c : Bit ν) => x ∈ L₀ ∧ c.Ok W Note g cut a n₁ id x) L₀ B := forall₂_mem (List.forall₂_map_right_iff.2 (tails.imp fun _ _ h => h.1))
    have Bo : B.Pairwise fun c c' => c.1 ≤ c'.1 ∧ c'.2.1 ≤ c.2.1 ∧ (c.2.1 = c'.2.1 → c.2.2.1 ≤ c'.2.2.1) := forall₂_pairwise (fun x x' c c' h h' ho => h.2.order hRg h'.2 (hL.mem x h.1) (hL.mem x' h'.1) ho) bits hL.order
    have Bm : ∀ c ∈ B, ∃ x ∈ L₀, c.Ok W Note g cut a n₁ id x := forall₂_right (fun x c h => ⟨x, h.1, h.2⟩) bits
    -- the starting children
    set QQ : ℕ → ℤ × ℤ → List (Visit ν) × ℤ → Prop := fun k x r => Trail W Note x.1 x.2 ((kid (min k g)).route x.1) r.1 with hQQ
    have width : ∀ k ≤ g, 1 + (kid k).width + m * F ≤ (m + 1) * F := fun k hk => by have := (hB k hk).width hF; rw [add_mul, one_mul]; omega
    obtain ⟨s1, s2⟩ := split_spec (f := fun k => (kid k).pathsT T b h) (Q := QQ) (ℓ := (m + 1) * F) (κ₁ := 2 * (U * levels n m * ((κ + 1) * (φ + 1) * ((m + 1) * F)))) (g := g) (B₀ := B)
      (V := fun k => 2 * (U * levels n m * ((κ + 1) * (φ + 1) * ((m + 1) * F * W.count (west w cut k) (cut k)) + (kid k).allow PG)) + 1) (fun k x r hr => by
        have e : r.1.length = ((kid (min k g)).route x.1).length := by rw [← hr.roles, List.length_map]
        have := (kid (min k g)).route_length (hB _ (min_le_right k g)).below x.1
        have := width _ (min_le_right k g)
        omega) (fun k hk B' hs hb => by
        have Kl : (B'.map Bit.pair).length ≤ L₀.length := by rw [List.length_map, ← Bl]; exact hs.length_le
        obtain ⟨t1, t2⟩ := trace_spec hF hU hd hbn hh (kid k) (hW.sub (down_all (a := a) cs.names hk le_rfl) (top_le cs.names cs.last hk)) (h4 k hk) (hB k hk).below (hT.sub (down_all (a := a) cs.names hk le_rfl) (top_le cs.names cs.last hk)) (hS.2 k hk) (B'.map Bit.pair)
          (Kl.trans_lt hl) ⟨List.pairwise_map.2 ((Bo.sublist hs).imp_of_mem fun {c c'} hc hc' h => ⟨h.1, h.2.2 (by rw [hb c hc, hb c' hc'])⟩), fun x hx => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
            obtain ⟨x, hx, o⟩ := Bm c (hs.subset hc)
            obtain ⟨p, o1, o2⟩ := o.path
            have o3 := o.start
            have o4 := (isPath_iff.1 o1).inside (hL.mem x hx).2 _ o3.1
            rw [← o2] at o4
            rw [hb c hc] at o3
            show (a k ≤ c.1 ∧ c.1 ≤ top n₁ a k) ∧ (W.p c.1).2 ≤ c.2.2.1 ∧ c.2.2.1 ≤ W.e
            rw [o.name]
            exact ⟨⟨o3.2.1, o3.2.2.1⟩, o4⟩⟩
        refine ⟨t1.imp fun x r h => by simp only [hQQ, min_eq_left hk]; exact h.1, t2.trans ?_⟩
        unfold traceC
        rw [List.length_map]
        have := width k hk
        calc _ ≤ 2 * (U * levels n m * ((κ + 1) * (φ + 1) * ((m + 1) * F * (B'.length + W.count (west w cut k) (cut k))) + (kid k).allow PG)) + 1 := by gcongr
          _ = _ := by ring) g B le_rfl (List.Sublist.refl _) (fun c hc => by obtain ⟨x, -, o⟩ := Bm c hc; exact o.start.1) (Bo.imp fun h => h.2.1)
    set E := splitT (fun k => (kid k).pathsT T b h) g B with hE
    have El : E.val.length = L₀.length := s1.length_eq.symm.trans Bl
    obtain ⟨y1, y2⟩ := zipT_spec (fun (e : List (Visit ν)) (w : Way ν) => (e, headV w.runs)) E.val Y.val
    set TT := traverseL (fun x : ℤ × Way ν => (do let t ← tailT (roleOf cut a n₁ id) a x.1 0 x.2.low x.2.lowN; return ((x.1, t) : Bit ν) : Steps (Bit ν))) X₀ with hTT
    have TTv : TT.val = B := by rw [hTT, val_traverseL]; rfl
    set AA := traverseL (fun q : ℤ × ℤ => (do let l ← T.low q.1; return (⟨q.1, l, q.2, q.2⟩ : Req) : Steps Req)) L₀ with hAA
    have AAv : AA.val = A := by rw [hAA, val_traverseL]; rfl
    have ev : ((Nest.row w' g cut a n₁ id kid).pathsT T b h L₀).val = (zipT (fun (e : List (Visit ν)) (w : Way ν) => (e, headV w.runs)) E.val Y.val).val := by
      rw [hL₀, Nest.pathsT, ← hL₀]
      simp only [val_bind]
      rw [← hAA, AAv, ← hY, ← hX₀, ← hTT, TTv]
    have ec : ((Nest.row w' g cut a n₁ id kid).pathsT T b h L₀).cost = 1 + (AA.cost + (Y.cost + ((zipT (fun (q : ℤ × ℤ) (w : Way ν) => (q.1, w)) L₀ Y.val).cost + (TT.cost + (E.cost + (zipT (fun (e : List (Visit ν)) (w : Way ν) => (e, headV w.runs)) E.val Y.val).cost))))) := by
      rw [hL₀, Nest.pathsT, ← hL₀]
      simp only [cost_bind, val_bind, cost_tick]
      rw [← hAA, AAv, ← hY, ← hX₀, ← hTT, TTv]
    constructor
    · rw [ev, y1]
      -- the answers of the children, for the requests
      have s1' : List.Forall₂ (fun (x : ℤ × ℤ) (e : List (Visit ν)) => Trail W Note x.1 x.2 ((Nest.row w' g cut a n₁ id kid).route x.1) e) L₀ E.val := (forall₂_trans bits s1).imp fun x e h => by
        obtain ⟨c, ⟨-, o⟩, r, h1, rfl⟩ := h
        rw [Nest.route, startOf_eq o.start.1 o.start.2.1 o.start.2.2.2]
        have h1 : Trail W Note c.1 c.2.2.1 ((kid (min c.2.1 g)).route c.1) r.1 := h1
        rw [min_eq_left o.start.1, o.name] at h1
        exact h1.append o.rest.1 o.rest.2
      refine forall₂_zipWith (fun x e w h1 h2 => ⟨h1, ?_⟩) s1' ways
      obtain ⟨r1, -⟩ := h2.2.parts
      have e : headV w.runs = R.turn R.g x.1 x.2 := splits_head le_rfl r1.1
      exact e
    · have c1 : AA.cost ≤ (κ + 1) * L₀.length + 1 := cost_traverseL_le _ L₀ κ fun x hx => by
        simp only [cost_bind, cost_pure]; exact (hT.low _ (hL.mem x hx).1.1 (hL.mem x hx).1.2).2
      have c2 : TT.cost ≤ (g + 2 + 1) * L₀.length + 1 := by
        rw [← Xl]
        refine cost_traverseL_le _ X₀ (g + 2) fun x hx => ?_
        simp only [cost_bind, cost_pure]
        exact forall₂_right (p := fun z : ℤ × Way ν => (tailT (roleOf cut a n₁ id) a z.1 0 z.2.low z.2.lowN).cost ≤ g + 2) (fun _ _ h => h.2) tails x hx
      rw [ec]
      rw [El] at y2
      rw [Bl] at s2
      rw [Al] at p2
      unfold traceC
      unfold solveC at p2
      have wd : (Nest.row w' g cut a n₁ id kid).width = g := rfl
      rw [levels_succ, Nest.allow_row, wd] at p2 ⊢
      refine trace_price (by omega) (le_trans (le_trans (by norm_num) (Nat.le_mul_of_pos_right 12102 (by positivity))) hU) (levels_pos n m) (Nat.succ_le_of_lt (by positivity)) p2 Lp c1 z2 c2 s2 y2 ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      gcongr
      exact counts_le g cs.first cs.cuts

/-- **P5, the path operation for P6.** -/
def traceGood : {P // TraceGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => 2 * (12102 * (lg n + 2) ^ 3) + 20 := by cheap
  refine ⟨P, fun ν _ W T Note PG old κ φ n b h m F N w y lo hi hF hW hN hB hT hS hd hbn hhn hh hold L hL ord => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := packT_spec L
  set G := (packT L).val with hG
  set K := G.map Prod.fst with hK
  have feas : ∀ x ∈ L, (lo ≤ x.1 ∧ x.1 ≤ hi) ∧ (W.p x.1).2 ≤ x.2 ∧ x.2 ≤ W.e := fun x hx => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hL x hx
    exact ⟨⟨h1, Int.lt_add_one_iff.1 h2⟩, h3, Int.lt_add_one_iff.1 h4⟩
  have kf := fun x (hx : x ∈ K) => feas x (p3.subset hx)
  have ordK : OrderedPts K := List.Pairwise.sublist p3 ord
  have Kl : K.length < 2 ^ h := by
    have := few_pairs (A := lo + W.d) (B := hi + W.e) ordK p2 fun x hx => by
      obtain ⟨h1, h2⟩ := kf x hx
      have := hW.labels _ h1.1 h1.2
      omega
    have q : (0 : ℤ) < 2 ^ h := by positivity
    zify; omega
  have kl : K.length ≤ L.length := p3.length_le
  have gl : G.length = K.length := (List.length_map _).symm
  set U := 12102 * (lg n + 2) ^ 3 with hU
  obtain ⟨t1, t2⟩ := trace_spec (n := n) (U := U) hF le_rfl hd hbn hh N hW hN hB hT hS K Kl ⟨ordK, kf⟩
  set A := N.pathsT T b h K with hA
  set V := traverseL (fun x : ℤ × ℤ => old x.1 x.2) K with hV
  have Vv : V.val = K.map fun x => (old x.1 x.2).val := val_traverseL _ _
  have Vc : V.cost ≤ (κ + 1) * K.length + 1 := cost_traverseL_le _ K κ fun x hx => (hold _ _ (kf x hx).1.1 (kf x hx).1.2 (kf x hx).2.1 (kf x hx).2.2).2
  obtain ⟨z1, z2⟩ := zipT_spec (fun (e : List (Visit ν) × ℤ) v => (e.1, v + e.2)) A.val V.val
  set Z := zipT (fun (e : List (Visit ν) × ℤ) v => (e.1, v + e.2)) A.val V.val with hZ
  have ans : List.Forall₂ (fun x a => (N.net W y lo hi).Answers W.now Note x.1 x.2 a) K Z.val := by
    rw [z1]
    refine forall₂_zipWith (Q := fun x v => v = scores W.P W.p y x.1 x.2) (fun x e v h1 h2 => ?_) t1 (by
      rw [Vv]; exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x hx => (hold _ _ (kf x hx).1.1 (kf x hx).1.2 (kf x hx).2.1 (kf x hx).2.2).1))
    refine ⟨h1.1.roles, h1.1.joint, h1.1.edge, h1.1.note, ?_⟩
    show v + e.2 = scores W.now W.p y x.1 x.2
    rw [h1.2, h2]; ring
  obtain ⟨u1, u2⟩ := spreadT_spec ans
  rw [p1] at u1 u2
  have ev : (N.tracesT T old b h L).val = (spreadT G Z.val).val := rfl
  have ec : (N.tracesT T old b h L).cost = (packT L).cost + ((G.length + 1) + (A.cost + (V.cost + (Z.cost + (spreadT G Z.val).cost)))) := rfl
  refine ⟨by rw [ev]; exact u1, ?_⟩
  have al : A.val.length = K.length := t1.length_eq.symm
  rw [ec, p4, u2, gl]
  rw [al] at z2
  unfold traceC at t2
  set X := (κ + 1) * (φ + 1) with hX
  set Fa := 1 + N.width + m * F with hFa
  set Lv := levels n m with hLv
  set D := W.count w y with hD
  set S := N.allow PG
  have lv : 1 ≤ Lv := levels_pos n m
  have fa : 1 ≤ Fa := by omega
  have x1 : κ + 1 ≤ X := Nat.le_mul_of_pos_right _ (Nat.succ_pos φ)
  set M := X * (Fa * (L.length + D + 2)) + S with hM
  have m1 : (κ + 1) * (L.length + 1) ≤ M := (Nat.mul_le_mul x1 ((by omega : L.length + 1 ≤ L.length + D + 2).trans (Nat.le_mul_of_pos_left _ fa))).trans (Nat.le_add_right _ _)
  have m2 : L.length + 1 ≤ (κ + 1) * (L.length + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos κ)
  have m3 : (κ + 1) * K.length + κ + 1 ≤ (κ + 1) * (L.length + 1) := by rw [mul_add, mul_one]; have := Nat.mul_le_mul_left (κ + 1) kl; omega
  have m4 : X * (Fa * (K.length + D)) + S ≤ M := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _
  have m5 : 2 * (U * Lv * (X * (Fa * (K.length + D)) + S)) ≤ 2 * U * (Lv * M) := by
    calc _ ≤ 2 * (U * Lv * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m4)
      _ = _ := by ring
  have m6 : M ≤ Lv * M := Nat.le_mul_of_pos_left _ lv
  have m7 : (2 * U + 20) * (Lv * M) ≤ P.unit n 0 * (Lv * M) := Nat.mul_le_mul_right _ (hP n 0)
  have m8 : (2 * U + 20) * (Lv * M) = 2 * U * (Lv * M) + 20 * (Lv * M) := by ring
  have goal : P.unit n 0 * Lv * (X * Fa) * (L.length + 1) + P.unit n 0 * Lv * (X * (Fa * (D + 1)) + S) = P.unit n 0 * (Lv * M) := by rw [hM]; ring
  rw [goal]
  omega

end RangeLIS.Curve.Pass
