import RangeLIS.Curve.QNetLists

/-!
# P6, physical sources: gathering over all starting classes

**Paper:** `lem:row-screen`, `cor:row-long`.

`keep_spec`, `items_spec`: the places of one box at its touched roles; every place has the boxes `roleBox` between the least paths of the two corners.  `fill_spec`: the bucket of a role holds the places of all boxes that use it, in the order of the list (`gath`).  `roles_spec`: one call of the raw test for each role.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open Steps

variable {ν : Type}

deriving instance DecidableEq for Role

/-! ### The touched part of a path -/

theorem keep_spec {T : List Role} (hT : T.Pairwise fun r r' => r.id < r'.id) : ∀ A : List (Visit ν), (∀ w ∈ A, ∀ r ∈ T, r.id = w.role.id → r = w.role) →
    List.Forall₂ (fun w y => y.2 = w ∧ T[y.1]? = some w.role) (A.filter fun w => decide (w.role ∈ T)) (keepT T.toArray A).val ∧ (keepT T.toArray A).cost ≤ (2 * Nat.log 2 (T.length + 1) + 6) * A.length + 1
  | [], _ => ⟨.nil, by simp [keepT]⟩
  | w :: A, h => by
    obtain ⟨i1, i2⟩ := keep_spec hT A fun w' hw' => h w' (List.mem_cons_of_mem _ hw')
    obtain ⟨s1, s2⟩ := seek_spec hT w.role.id
    have ec : (keepT T.toArray (w :: A)).cost = 1 + ((seekT T.toArray w.role.id).cost + (keepT T.toArray A).cost) := by
      simp only [keepT, cost_bind, cost_tick]
      cases (seekT T.toArray w.role.id).val <;> simp
    refine ⟨?_, by rw [ec, List.length_cons, Nat.mul_succ]; omega⟩
    cases e : (seekT T.toArray w.role.id).val with
    | none =>
      have hw : w.role ∉ T := fun hm => by
        obtain ⟨i, hi, hr⟩ := List.getElem_of_mem hm
        have := (s1 i).2 ⟨hi, by rw [hr]⟩
        rw [e] at this; exact absurd this (by simp)
      rw [List.filter_cons_of_neg (by simpa using hw)]
      simp only [keepT, val_bind, e, val_pure]; exact i1
    | some i =>
      obtain ⟨hi, hr⟩ := (s1 i).1 e
      have hr' := h w List.mem_cons_self _ (List.getElem_mem hi) hr
      have hw : w.role ∈ T := hr' ▸ List.getElem_mem hi
      rw [List.filter_cons_of_pos (by simpa using hw)]
      simp only [keepT, val_bind, e, val_pure]
      exact .cons ⟨rfl, by rw [List.getElem?_eq_getElem hi, hr']⟩ i1

/-! ### The places of a box -/

theorem cases_spec {G₁ G₂ G₃ G₄ : Role → ℕ × Visit ν → Prop} : ∀ {R : List Role} {a b c d : List (ℕ × Visit ν)}, List.Forall₂ G₁ R a → List.Forall₂ G₂ R b → List.Forall₂ G₃ R c → List.Forall₂ G₄ R d →
    List.Forall₂ (fun r y => ∃ a b c d, (G₁ r a ∧ G₂ r b ∧ G₃ r c ∧ G₄ r d) ∧ y = (a.1, placeOf ⟨a.2, b.2⟩ ⟨c.2, d.2⟩)) R (casesT a b c d).val ∧ (casesT a b c d).cost = R.length + 1
  | [], _, _, _, _, .nil, .nil, .nil, .nil => ⟨.nil, rfl⟩
  | r :: R, _, _, _, _, .cons h₁ t₁, .cons h₂ t₂, .cons h₃ t₃, .cons h₄ t₄ => by
    obtain ⟨i1, i2⟩ := cases_spec t₁ t₂ t₃ t₄
    simp only [casesT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, i2, List.length_cons]
    exact ⟨.cons ⟨_, _, _, _, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩ i1, by omega⟩

/-- **A right place** of the box with the corners `lo`, `hi` at the role `r`, which has the number `y.1`. -/
structure Item (N : Net) (P : Bool → Finset Dot) (Note : Bool → Role → ℤ → ℤ → ν → Prop) (T : List Role) (lo hi : ℤ × ℤ) (r : Role) (y : ℕ × Case ν) : Prop where
  num : T[y.1]? = some r
  box : ∀ s, y.2.box s = N.roleBox P lo hi r s
  low : ∀ s, Note s r (y.2.box s).r₁ (y.2.box s).c₁ (y.2.note s false)
  high : ∀ s, Note s r (y.2.box s).r₂ (y.2.box s).c₂ (y.2.note s true)

variable {N : Net} {h m : ℕ} {P : Bool → Finset Dot} {Note : Bool → Role → ℤ → ℤ → ν → Prop} {T : List Role}

theorem route_sorted (hN : N.Good h m) {i : ℤ} (h1 : N.a ≤ i) (h2 : i ≤ N.n₁) : (N.route i).Pairwise fun r r' => r.x < r'.x := by
  have hs : ∀ r ∈ N.route i, r.x < r.y := fun r hr => hN.solid r ((hN.whole i h1 h2 r).1 hr).1
  have hl := hN.route i h1 h2
  generalize (N.v i).1 = c at hl
  generalize N.route i = L at hs hl
  induction L generalizing c with
  | nil => exact .nil
  | cons r L ih =>
    refine List.pairwise_cons.2 ⟨fun r' hr' => ?_, ih _ (fun r' hr' => hs r' (List.mem_cons_of_mem _ hr')) hl.2⟩
    have := ((linked_bounds hl.2).2 r' hr').1; have := hs r List.mem_cons_self; omega

/-- "Thus every remaining box has exactly the same ordered set of touched roles for every source it contains.  The order follows the disjoint slot ranges on one such route." -/
theorem route_same (hN : N.Good h m) (hT : ∀ r ∈ T, r ∈ N.roles) {i i' : ℤ} (h1 : N.a ≤ i) (h2 : i ≤ N.n₁) (h1' : N.a ≤ i') (h2' : i' ≤ N.n₁) (e : ∀ r ∈ T, (r.p ≤ i ∧ i ≤ r.q) ↔ (r.p ≤ i' ∧ i' ≤ r.q)) :
    (N.route i).filter (fun r => decide (r ∈ T)) = (N.route i').filter fun r => decide (r ∈ T) := by
  have s := (route_sorted hN h1 h2).filter fun r => decide (r ∈ T)
  have s' := (route_sorted hN h1' h2').filter fun r => decide (r ∈ T)
  have nd : ∀ {L : List Role}, L.Pairwise (fun r r' => r.x < r'.x) → L.Nodup := fun h => List.nodup_iff_pairwise_ne.2 (h.imp fun {a b} q e => by subst e; exact lt_irrefl _ q)
  refine List.Perm.eq_of_pairwise (fun a b _ _ q q' => absurd q (lt_asymm q')) s s' ((List.perm_ext_iff_of_nodup (nd s) (nd s')).2 fun r => ?_)
  rw [List.mem_filter, List.mem_filter, hN.whole i h1 h2, hN.whole i' h1' h2']
  constructor <;> rintro ⟨⟨g1, g2⟩, g3⟩
  · exact ⟨⟨g1, (e r (by simpa using g3)).1 g2⟩, g3⟩
  · exact ⟨⟨g1, (e r (by simpa using g3)).2 g2⟩, g3⟩

/-- One path, its touched part. -/
theorem kept (hN : N.Good h m) (one : ∀ s, PaperText.Below.OneEach (P s)) (hT : T.Pairwise fun r r' => r.id < r'.id) (hr : ∀ r ∈ T, r ∈ N.roles) {s : Bool} {i j : ℤ} (hf : N.shape.Feas i j) {a : List (Visit ν)} {g : ℤ}
    (h : N.Answers (P s) (Note s) i j (a, g)) :
    List.Forall₂ (fun r y => T[y.1]? = some r ∧ (y.2.x = hgt (P s) (N.v i) N.z j r.x ∧ y.2.j = hgt (P s) (N.v i) N.z j r.y) ∧ Note s r y.2.x y.2.j y.2.note) ((N.route i).filter fun r => decide (r ∈ T)) (keepT T.toArray a).val ∧
      (keepT T.toArray a).cost ≤ (2 * Nat.log 2 (T.length + 1) + 6) * m + 1 := by
  have h1 : N.a ≤ i := hf.1.1
  have h2 : i ≤ N.n₁ := Int.lt_add_one_iff.1 hf.1.2
  have rl : a.map Visit.role = N.route i := h.roles
  have inr : ∀ w ∈ a, w.role ∈ N.roles := fun w hw => ((hN.whole i h1 h2 w.role).1 (rl ▸ List.mem_map_of_mem hw)).1
  obtain ⟨k1, k2⟩ := keep_spec hT a fun w hw r hr' e => role_eq hN (hr r hr') (inr w hw) e
  have wh := (way_heights (one s).slotInj hf.2.1 a le_rfl (rl ▸ hN.route i h1 h2) h.joint (fun w hw => hN.solid _ (inr w hw)) h.edge).2
  have la : a.length ≤ m := by rw [← List.length_map (f := Visit.role), rl]; exact hN.visits i h1 h2
  refine ⟨?_, k2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ la) 1)⟩
  have e : (N.route i).filter (fun r => decide (r ∈ T)) = (a.filter fun w => decide (w.role ∈ T)).map Visit.role := by rw [← rl, List.filter_map]; rfl
  rw [e, List.forall₂_map_left_iff]
  have hm : ∀ w ∈ a.filter (fun w => decide (w.role ∈ T)), w ∈ a := fun w hw => (List.mem_filter.1 hw).1
  generalize (keepT T.toArray a).val = Y at k1
  generalize a.filter (fun w => decide (w.role ∈ T)) = B at k1 hm
  induction k1 with
  | nil => exact .nil
  | @cons w y B Y q _ ih =>
    have hw := hm w List.mem_cons_self
    refine .cons ⟨q.2, ?_, ?_⟩ (ih fun w' hw' => hm w' (List.mem_cons_of_mem _ hw'))
    · rw [q.1]; exact (wh w hw).2
    · rw [q.1]; exact h.note w hw

theorem items_spec (hN : N.Good h m) (one : ∀ s, PaperText.Below.OneEach (P s)) (hT : T.Pairwise fun r r' => r.id < r'.id) (hr : ∀ r ∈ T, r ∈ N.roles) {lo hi : ℤ × ℤ} (f1 : N.shape.Feas lo.1 lo.2) (f2 : N.shape.Feas hi.1 hi.2)
    (e : ∀ r ∈ T, (r.p ≤ hi.1 ∧ hi.1 ≤ r.q) ↔ (r.p ≤ lo.1 ∧ lo.1 ≤ r.q)) {p q : Duo ν} (hp : ∀ s, ∃ g, N.Answers (P s) (Note s) lo.1 lo.2 (p.way s, g)) (hq : ∀ s, ∃ g, N.Answers (P s) (Note s) hi.1 hi.2 (q.way s, g)) :
    List.Forall₂ (Item N P Note T lo hi) ((N.route lo.1).filter fun r => decide (r ∈ T)) (itemsT T.toArray ((p, q), true)).val ∧ (itemsT T.toArray ((p, q), true)).cost ≤ (8 * Nat.log 2 (T.length + 1) + 25) * m + 5 := by
  have rs := route_same hN hr f2.1.1 (Int.lt_add_one_iff.1 f2.1.2) f1.1.1 (Int.lt_add_one_iff.1 f1.1.2) e
  obtain ⟨g1, h1⟩ := hp false; obtain ⟨g2, h2⟩ := hp true; obtain ⟨g3, h3⟩ := hq false; obtain ⟨g4, h4⟩ := hq true
  obtain ⟨a1, a2⟩ := kept hN one hT hr f1 h1
  obtain ⟨b1, b2⟩ := kept hN one hT hr f1 h2
  obtain ⟨c1, c2⟩ := kept hN one hT hr f2 h3
  obtain ⟨d1, d2⟩ := kept hN one hT hr f2 h4
  rw [rs] at c1 d1
  obtain ⟨z1, z2⟩ := cases_spec a1 b1 c1 d1
  have lr : ((N.route lo.1).filter fun r => decide (r ∈ T)).length ≤ m := (List.length_filter_le _ _).trans (hN.visits _ f1.1.1 (Int.lt_add_one_iff.1 f1.1.2))
  simp only [itemsT, if_true, val_bind, cost_bind]
  refine ⟨z1.imp fun r y => ?_, ?_⟩
  · rintro ⟨a, b, c, d, ⟨⟨n1, ⟨x1, y1⟩, t1⟩, ⟨-, ⟨x2, y2⟩, t2⟩, ⟨-, ⟨x3, y3⟩, t3⟩, -, ⟨x4, y4⟩, t4⟩, rfl⟩
    refine ⟨n1, ?_, fun s => ?_, fun s => ?_⟩
    · intro s; cases s
      · simp only [placeOf, StoredPair.of, StoredPair.at_, roleBox, Bool.false_eq_true, if_false, x1, y1, x3, y3]
      · simp only [placeOf, StoredPair.of, StoredPair.at_, roleBox, if_true, x2, y2, x4, y4]
    · cases s
      · exact t1
      · exact t2
    · cases s
      · exact t3
      · exact t4
  · rw [z2]
    have : (8 * Nat.log 2 (T.length + 1) + 25) * m = 4 * ((2 * Nat.log 2 (T.length + 1) + 6) * m) + m := by ring
    omega

/-! ### Buckets -/

/-- The places of the box `i` at the role number `k`. -/
def own (i : ℕ) (x : List (ℕ × Case ν)) (k : ℕ) : List (ℕ × Case ν) := ((x.filter fun y => decide (y.1 = k)).map fun y => (i, y.2)).reverse

/-- The places of all boxes at the role number `k`, in order. -/
def gath : ℕ → List (List (ℕ × Case ν)) → ℕ → List (ℕ × Case ν)
  | _, [], _ => []
  | i, x :: I, k => own i x k ++ gath (i + 1) I k

theorem put_spec (i : ℕ) : ∀ (x : List (ℕ × Case ν)) (B : Array (List (ℕ × Case ν))), (∀ y ∈ x, y.1 < B.size) →
    (putT i x B).val.size = B.size ∧ (∀ k, (putT i x B).val.getD k [] = own i x k ++ B.getD k []) ∧ (putT i x B).cost = 2 * x.length + 1
  | [], B, _ => by simp [putT, own]
  | c :: x, B, h => by
    have hc := h c List.mem_cons_self
    obtain ⟨a1, a2, a3⟩ := put_spec i x (B.setIfInBounds c.1 ((i, c.2) :: B.getD c.1 [])) fun y hy => by rw [Array.size_setIfInBounds]; exact h y (List.mem_cons_of_mem _ hy)
    simp only [putT, val_bind, val_writeA, cost_bind, cost_writeA, cost_tick, List.length_cons]
    rw [Array.size_setIfInBounds] at a1
    refine ⟨a1, fun k => ?_, by omega⟩
    rw [a2 k, getD_set _ _ _ _ _ hc]
    by_cases e : k = c.1
    · rw [if_pos e]
      simp only [own]
      rw [List.filter_cons_of_pos (by simp [e]), List.map_cons, List.reverse_cons, List.append_assoc, e]; rfl
    · rw [if_neg e]
      simp only [own]
      rw [List.filter_cons_of_neg (by simpa using fun h => e h.symm)]

theorem fill_spec : ∀ (I : List (List (ℕ × Case ν))) (i : ℕ) (B : Array (List (ℕ × Case ν))), (∀ x ∈ I, ∀ y ∈ x, y.1 < B.size) →
    (fillT i I B).val.size = B.size ∧ (∀ k, (fillT i I B).val.getD k [] = gath i I k ++ B.getD k []) ∧ (fillT i I B).cost = 2 * (I.map List.length).sum + 2 * I.length + 1
  | [], i, B, _ => by simp [fillT, gath]
  | x :: I, i, B, h => by
    obtain ⟨a1, a2, a3⟩ := fill_spec I (i + 1) B fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    obtain ⟨b1, b2, b3⟩ := put_spec i x (fillT (i + 1) I B).val fun y hy => by rw [a1]; exact h x List.mem_cons_self y hy
    simp only [fillT, val_bind, cost_bind, cost_tick, List.map_cons, List.sum_cons, List.length_cons]
    exact ⟨b1.trans a1, fun k => by rw [b2, a2, gath, List.append_assoc], by omega⟩

theorem mem_own {i k : ℕ} {x : List (ℕ × Case ν)} {y : ℕ × Case ν} : y ∈ own i x k ↔ y.1 = i ∧ (k, y.2) ∈ x := by
  simp only [own, List.mem_reverse, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, c⟩, ⟨h1, h2⟩, rfl⟩; subst h2; exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h⟩; exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem mem_gath {k : ℕ} {y : ℕ × Case ν} : ∀ {I : List (List (ℕ × Case ν))} {i : ℕ}, y ∈ gath i I k ↔ ∃ (t : ℕ) (h : t < I.length), y.1 = i + t ∧ (k, y.2) ∈ I[t]
  | [], i => by simp [gath]
  | x :: I, i => by
    rw [gath, List.mem_append, mem_own, mem_gath]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨t, h, h1, h2⟩)
      · exact ⟨0, Nat.succ_pos _, h1, h2⟩
      · exact ⟨t + 1, Nat.succ_lt_succ h, by omega, h2⟩
    · rintro ⟨t, h, h1, h2⟩
      cases t with
      | zero => exact Or.inl ⟨h1, h2⟩
      | succ t => exact Or.inr ⟨t, Nat.lt_of_succ_lt_succ h, by omega, h2⟩

/-- "It is still ordered". -/
theorem gath_pair {R : Case ν → Case ν → Prop} {k : ℕ} : ∀ {I : List (List (ℕ × Case ν))} {i : ℕ}, (∀ x ∈ I, x.Pairwise fun y y' => y.1 ≠ y'.1) → (∀ (t t' : ℕ) (h : t < I.length) (h' : t' < I.length), t < t' → ∀ c c', (k, c) ∈ I[t] → (k, c') ∈ I[t'] → R c c') →
    (gath i I k).Pairwise fun y y' => R y.2 y'.2
  | [], _, _, _ => .nil
  | x :: I, i, h1, h2 => by
    rw [gath, List.pairwise_append]
    refine ⟨?_, gath_pair (fun x' hx' => h1 x' (List.mem_cons_of_mem _ hx')) fun t t' h h' q => h2 (t + 1) (t' + 1) (Nat.succ_lt_succ h) (Nat.succ_lt_succ h') (Nat.succ_lt_succ q), fun y hy y' hy' => ?_⟩
    · have : (own i x k).length ≤ 1 := by
        rw [own, List.length_reverse, List.length_map]
        have p := (h1 x List.mem_cons_self).filter fun y => decide (y.1 = k)
        have q : ∀ y ∈ x.filter (fun y => decide (y.1 = k)), y.1 = k := fun y hy => by simpa using (List.mem_filter.1 hy).2
        generalize x.filter (fun y => decide (y.1 = k)) = F at p q
        match F, p, q with
        | [], _, _ => exact Nat.zero_le _
        | [_], _, _ => exact le_rfl
        | a :: b :: F, p, q => exact absurd ((q a List.mem_cons_self).trans (q b (List.mem_cons_of_mem _ List.mem_cons_self)).symm) ((List.pairwise_cons.1 p).1 b List.mem_cons_self)
      match own i x k, this with
      | [], _ => exact .nil
      | [_], _ => exact List.pairwise_singleton _ _
    · obtain ⟨t, h, -, h3⟩ := mem_gath.1 hy'
      exact h2 0 (t + 1) (Nat.succ_pos _) (Nat.succ_lt_succ h) (Nat.succ_pos _) _ _ (mem_own.1 hy).2 h3

theorem own_total (i K : ℕ) (x : List (ℕ × Case ν)) : ((List.range K).map fun k => (own i x k).length).sum ≤ x.length := by
  have e : ∀ k, (own i x k).length = x.countP fun y => decide (y.1 = k) := fun k => by rw [own, List.length_reverse, List.length_map, List.countP_eq_length_filter]
  simp only [e]
  clear e
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.countP_cons, List.length_cons]
    have : ∀ (f : ℕ → ℕ) (g : ℕ → ℕ) (L : List ℕ), (L.map fun k => f k + g k).sum = (L.map f).sum + (L.map g).sum := fun f g L => by induction L with | nil => rfl | cons k L ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    rw [this]
    refine Nat.add_le_add ih ?_
    have : ((List.range K).map fun k => if decide (a.1 = k) = true then 1 else 0).sum = (List.range K).countP fun k => decide (a.1 = k) := by
      generalize List.range K = L
      induction L with | nil => rfl | cons k L ih => rw [List.map_cons, List.sum_cons, ih, List.countP_cons]; omega
    rw [this]
    have h := List.nodup_iff_count_le_one.1 (List.nodup_range (n := K)) a.1
    rw [List.count] at h
    exact (List.countP_mono_left fun k _ q => by simp only [decide_eq_true_eq, beq_iff_eq] at q ⊢; exact q.symm).trans h

theorem gath_total (K : ℕ) : ∀ (I : List (List (ℕ × Case ν))) (i : ℕ), ((List.range K).map fun k => (gath i I k).length).sum ≤ (I.map List.length).sum
  | [], i => by simp [gath]
  | x :: I, i => by
    have : ∀ (f : ℕ → ℕ) (g : ℕ → ℕ) (L : List ℕ), (L.map fun k => f k + g k).sum = (L.map f).sum + (L.map g).sum := fun f g L => by induction L with | nil => rfl | cons k L ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    simp only [gath, List.length_append, List.map_cons, List.sum_cons]
    rw [this]
    exact Nat.add_le_add (own_total i K x) (gath_total K I (i + 1))

end RangeLIS.Curve.Net
