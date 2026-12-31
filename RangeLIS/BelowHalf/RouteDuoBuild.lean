module

public import RangeLIS.BelowHalf.RouteDuoGood
public import RangeLIS.BelowHalf.RouteCuts

/-!
# Marks on two levels: the installation

* `Next.free`: no cut lies strictly between two neighbours; so every mark at a cut is not inside of a piece.
* `split_desc`: the marks in the order northwest are those from `b` on, those inside of `(a, b]`, and the others. So the oracle of the birth serves the inner families (`Rooted.sub`).
* `inners_spec`: all inner families, by the theorem on one family (`Family.build_spec`). **`Duo.build_spec`**: both levels, `30 κ (m + (g' + r + 1) (T + r + 1))` steps.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ : ℕ}
  {X lo hi : ℤ} {N : Past} {𝓕 : Set Frame} {ps Z : List Point}

/-! ### Cuts -/

theorem Next.bounds : ∀ {bs : List ℤ} {x p q : ℤ}, Grows x bs X → Next x bs p q → x ≤ p ∧ p < q ∧ q ≤ X
  | [], _, _, _, _, h => h.elim
  | b :: bs, x, p, q, g, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨le_rfl, g.1, g.2.le⟩
    · have := Next.bounds g.2 h; exact ⟨g.1.le.trans this.1, this.2⟩

/-- No cut lies strictly between two neighbours. -/
theorem Next.free : ∀ {bs : List ℤ} {x p q : ℤ}, Grows x bs X → Next x bs p q → ∀ c ∈ bs, ¬ (p < c ∧ c < q)
  | [], _, _, _, _, h => h.elim
  | b :: bs, x, p, q, g, h => fun c hc => by
    rcases h with ⟨rfl, rfl⟩ | h
    · rcases List.mem_cons.1 hc with rfl | hc
      · omega
      · have := (g.2.mem c hc).1; omega
    · rcases List.mem_cons.1 hc with rfl | hc
      · have := (Next.bounds g.2 h).1; omega
      · exact Next.free g.2 h c hc

theorem pieces_next : ∀ {bs : List ℤ} {x : ℤ}, ∀ c ∈ pieces x bs, Next x bs c.1 c.2
  | [], _, c, hc => by simp [pieces] at hc
  | b :: bs, x, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (pieces_next c hc)

theorem grows_append {b : ℤ} : ∀ {xs : List ℤ} {a : ℤ}, a < b → xs.Pairwise (· < ·) → (∀ x ∈ xs, a < x ∧ x < b) → Grows a (xs ++ [b]) b
  | [], _, h, _, _ => ⟨h, rfl⟩
  | x :: xs, a, _, h, hx => ⟨(hx x (by simp)).1, grows_append (hx x (by simp)).2 (List.Pairwise.of_cons h) fun y hy => ⟨List.rel_of_pairwise_cons h hy, (hx y (by simp [hy])).2⟩⟩

/-! ### Marks -/

/-- The marks from `b` on, those strictly inside of `(a, b]`, and the others. -/
theorem split_desc {a b : ℤ} (hab : a < b) : ∀ {ps : List Point}, ps.Pairwise (fun p q => q.1 < p.1) →
    ps = ps.filter (fun p => decide (b ≤ p.1)) ++ (inside a b ps ++ ps.filter fun p => decide (p.1 ≤ a))
  | [], _ => rfl
  | p :: ps, h => by
    have ih := split_desc hab (List.Pairwise.of_cons h)
    have hp := fun q hq => List.rel_of_pairwise_cons h (a' := q) hq
    unfold inside at ih ⊢
    by_cases c : b ≤ p.1
    · rw [List.filter_cons_of_pos (by simpa using c), List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega), List.cons_append, ← ih]
    · have e : ps.filter (fun p => decide (b ≤ p.1)) = [] := List.filter_eq_nil_iff.2 fun q hq => by have := hp q hq; simp; omega
      rw [e, List.nil_append] at ih
      rw [List.filter_cons_of_neg (by simpa using c), e, List.nil_append]
      by_cases c' : a < p.1
      · rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_neg (by simp; omega), List.cons_append, ← ih]
      · have e' : ps.filter (fun p => decide (a < p.1 ∧ p.1 < b)) = [] := List.filter_eq_nil_iff.2 fun q hq => by have := hp q hq; simp; omega
        rw [e', List.nil_append] at ih
        rw [List.filter_cons_of_neg (by simp; omega), e', List.filter_cons_of_pos (by simpa using c'), List.nil_append, ← ih]

theorem inside_reverse (a b : ℤ) (ps : List Point) : inside a b ps.reverse = (inside a b ps).reverse := List.filter_reverse ..

/-! ### The inner families -/

/-- The price of one piece of the walk. `q`: the marks inside; `v`: those that are passed. -/
theorem walk_price {κ m m' q v B c₁ c₂ c₃ r g k : ℕ} (hκ : 1 ≤ κ) (hq : q ≤ v) (h1 : c₁ ≤ m + 1) (h2 : c₂ ≤ v + 1) {T : ℕ} (hT : T + q + 1 ≤ B) (h3 : c₃ ≤ 6 * κ * (m + (q + 1 + 1) * (T + q + 1)))
    (h4 : r ≤ 7 * κ * m' + (6 * κ * B + 1) * g + (12 * κ * B + 3) * k + 1) : 1 + (c₁ + (c₂ + (c₃ + r))) ≤ 7 * κ * (m + m') + (6 * κ * B + 1) * (v + g) + (12 * κ * B + 3) * (k + 1) + 1 := by
  have e1 : 6 * κ * (m + (q + 1 + 1) * (T + q + 1)) ≤ 6 * κ * m + 6 * κ * B * v + 12 * κ * B := by
    calc _ ≤ 6 * κ * (m + (v + 2) * B) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul (by omega) hT) _)
      _ = _ := by ring
  have e2 : m ≤ κ * m := Nat.le_mul_of_pos_left _ hκ
  nlinarith

theorem inners_spec (G : K.Good V cov n T κ) (W : World cov n T 0 X lo hi N 𝓕 Z) (hκ : 2 * lg n + 3 ≤ κ) {mk : ℕ → Point → ℤ → Steps ρ} (hmk : Rooted V κ hi X Z ps mk)
    (hr : ps.length ≤ T) (hc : ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) (hh : ∀ p ∈ ps, lo ≤ p.2 ∧ p.2 ≤ hi) {d : ℤ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → b ≤ X → b - a ≤ d → Frame.mk a b lo hi ∈ 𝓕) {h : ℕ} : ∀ (bs : List ℤ) (x : ℤ), 0 ≤ x → Grows x bs X → (∀ a b, Next x bs a b → b - a ≤ d) →
    (∀ a b, Next x bs a b → (inside a b ps).length < h) → let qs := ps.reverse.filter fun p => decide (x ≤ p.1); let Zx := Z.filter fun z => decide (x < z.1)
    let r := inners K mk lo hi x bs qs.length qs Zx
    Match (fun (c : ℤ × ℤ) F => Level V n T lo hi N 𝓕 ps Z c.1 c.2 F ∧ (∀ s ∈ F.slabs, s.age = 0) ∧ F.lines.length < h ∧ F.slabs.length ≤ h) (pieces x bs) r.val ∧
      r.cost ≤ 7 * κ * Zx.length + (6 * κ * (T + ps.length + 1) + 1) * qs.length + (12 * κ * (T + ps.length + 1) + 3) * bs.length + 1
  | [], x, _, _, _, _ => ⟨.nil, by simp [inners]⟩
  | b :: bs, x, h0, hg, hd, hin => by
    intro qs Zx r
    have hsZ := W.good.sorted
    have hbX := hg.2.le
    have desc : ps.Pairwise fun p q => q.1 < p.1 := hc.imp fun h => h.1
    have asc : ps.reverse.Pairwise fun p q => p.1 < q.1 := List.pairwise_reverse.2 desc
    have hx : Next x (b :: bs) x b := Or.inl ⟨rfl, rfl⟩
    -- the lists of this piece
    obtain ⟨u1, u2⟩ := upTo_spec b (hsZ.filter fun z => decide (x < z.1))
    have z2 : (Z.filter fun z => decide (x < z.1)).filter (fun z => decide (b < z.1)) = Z.filter fun z => decide (b < z.1) := by
      rw [List.filter_filter]; refine List.filter_congr fun z _ => ?_
      have := hg.1; rw [Bool.eq_iff_iff]; simp; omega
    have z1 : (Z.filter fun z => decide (x < z.1)).filter (fun z => decide (z.1 ≤ b)) = (Frame.mk x b lo hi).box Z := by
      rw [List.filter_filter]; refine List.filter_congr fun z hz => ?_
      have : lo < z.2 ∧ z.2 ≤ hi := (W.good.inside z hz).2
      rw [Bool.eq_iff_iff]; simp only [WaveLIS.interior, Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [z1] at u1 u2; rw [z2] at u1
    have hlen : Zx.length = ((Frame.mk x b lo hi).box Z).length + (Z.filter fun z => decide (b < z.1)).length := by
      rw [← z1, ← z2, ← List.length_append]
      have := (List.filter_append_perm (fun z : Point => decide (z.1 ≤ b)) (Z.filter fun z => decide (x < z.1))).length_eq
      rw [← this]
      congr 2
      exact List.filter_congr fun z _ => by rw [Bool.eq_iff_iff]; simp
    obtain ⟨t1, t2⟩ := takeIn_spec (a := x) (b := b) hg.1 qs [] qs.length (asc.filter _) rfl
    have q1 : inside x b qs = (inside x b ps).reverse := by
      rw [← inside_reverse]; unfold inside; rw [List.filter_filter]; refine List.filter_congr fun p _ => ?_
      rw [Bool.eq_iff_iff]; simp; omega
    have q2 : qs.filter (fun p => decide (b ≤ p.1)) = ps.reverse.filter fun p => decide (b ≤ p.1) := by
      rw [List.filter_filter]; refine List.filter_congr fun p _ => ?_
      have := hg.1; rw [Bool.eq_iff_iff]; simp; omega
    rw [q1, q2, List.reverse_reverse, List.append_nil] at t1
    rw [q2] at t2
    -- the inner family
    have mem : ∀ p ∈ inside x b ps, p ∈ ps ∧ x < p.1 ∧ p.1 < b := fun p hp => by simpa [inside] using hp
    have hlq : (inside x b ps).length < h := hin x b hx
    have hsp := split_desc hg.1 desc
    have hroot : Rooted V κ hi b ((Frame.mk x b lo hi).box Z) (inside x b ps) fun i => mk ((ps.reverse.filter fun p => decide (b ≤ p.1)).length + i) := by
      refine hmk.sub G (fun z hz => (W.good.inside z hz).2) hbX fun i p hi' => ?_
      have m := mem p (List.mem_of_getElem? hi')
      refine ⟨?_, m.2.1.le, (hh p m.1).1⟩
      rw [List.filter_reverse, List.length_reverse]
      refine (congrArg (fun l : List Point => l[(ps.filter fun p => decide (b ≤ p.1)).length + i]?) hsp).trans ?_
      change (_ ++ _)[_]? = _
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi').1]
      exact hi'
    have cg : Grows x ((inside x b ps).reverse.map Prod.fst ++ [b]) b := by
      refine grows_append hg.1 ?_ fun y hy => ?_
      · rw [List.pairwise_map, List.pairwise_reverse]; exact (desc.filter _)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact (mem p (List.mem_reverse.1 hp)).2
    obtain ⟨b1, b2, b3, b4⟩ := Family.build_spec G (W.sub ⟨h0, hg.1.le, hbX⟩) hκ hroot ((List.length_filter_le _ _).trans hr) (hc.filter _) (fun p hp => hh p (mem p hp).1) cg
      (fun u v huv => by
        have := Next.bounds cg huv
        exact ⟨hf u v (by omega) this.2.1.le (by omega) (by have := hd x b hx; omega), this.1, this.2.2⟩)
      fun p hp => ⟨(mem p hp).2.1.le, (mem p hp).2.2.le⟩
    have bc := build_cols (K := K) (lo := lo) (hi := hi) (x₀ := x) (ps := inside x b ps) (Z := (Frame.mk x b lo hi).box Z)
      (fun i => mk ((ps.reverse.filter fun p => decide (b ≤ p.1)).length + i)) ((inside x b ps).reverse.map Prod.fst ++ [b])
    rw [List.length_append, List.length_map, List.length_reverse, List.length_singleton] at b3 b4
    -- the others
    obtain ⟨i1, i2⟩ := inners_spec G W hκ hmk hr hc hh hf (h := h) bs b (h0.trans hg.1.le) hg.2 (fun a c hac => hd a c (Or.inr hac)) fun a c hac => hin a c (Or.inr hac)
    have hv : r.val = (Family.build K (fun i => mk ((ps.reverse.filter fun p => decide (b ≤ p.1)).length + i)) lo hi x ((inside x b ps).reverse.map Prod.fst ++ [b]) (inside x b ps)
        ((Frame.mk x b lo hi).box Z)).val :: (inners K mk lo hi b bs (ps.reverse.filter fun p => decide (b ≤ p.1)).length (ps.reverse.filter fun p => decide (b ≤ p.1))
          (Z.filter fun z => decide (b < z.1))).val := by
      simp only [r, inners, val_bind, val_pure, Zx, u1, t1]
    have hcost : r.cost = 1 + ((upTo b Zx).cost + ((takeIn x b qs.length qs []).cost + ((Family.build K (fun i => mk ((ps.reverse.filter fun p => decide (b ≤ p.1)).length + i)) lo hi x
        ((inside x b ps).reverse.map Prod.fst ++ [b]) (inside x b ps) ((Frame.mk x b lo hi).box Z)).cost + (inners K mk lo hi b bs (ps.reverse.filter fun p => decide (b ≤ p.1)).length
          (ps.reverse.filter fun p => decide (b ≤ p.1)) (Z.filter fun z => decide (b < z.1))).cost))) := by
      simp only [r, inners, cost_bind, cost_tick, cost_pure, Zx, u1, t1, add_zero]
    rw [hv, hcost]
    refine ⟨.cons ⟨⟨b1, fun s hs p hp hsp => ?_⟩, b2, by rw [← List.length_map (f := Line.src), b1.srcs]; exact hlq, by rw [b3]; omega⟩ i1, ?_⟩
    · have hcol : s.cols ∈ pieces x ((inside x b ps).reverse.map Prod.fst ++ [b]) := by rw [← bc]; exact List.mem_map_of_mem hs
      have nx := pieces_next _ hcol
      have bd := Next.bounds cg nx
      refine Next.free cg nx p.1 (List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.2 (List.mem_filter.2 ⟨hp, ?_⟩)))) hsp
      have h1 : x ≤ s.a := bd.1
      have h2 : s.b ≤ b := bd.2.2
      simp; omega
    · have q3 : (inside x b ps).length + (ps.reverse.filter fun p => decide (b ≤ p.1)).length ≤ qs.length := by
        rw [← List.length_reverse (as := inside x b ps), ← q1, ← q2, ← List.length_append]
        have e : (inside x b qs ++ qs.filter fun p => decide (b ≤ p.1)).length ≤ qs.length := by
          have := split_desc hg.1 (ps := qs.reverse) (List.pairwise_reverse.2 (asc.filter _))
          have := congrArg List.length this
          rw [List.length_append, List.length_append, inside_reverse, List.filter_reverse, List.filter_reverse, List.length_reverse, List.length_reverse, List.length_reverse,
            List.length_reverse] at this
          rw [List.length_append]; omega
        exact e
      obtain ⟨v, hv'⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_left_le q3)
      have q4 : (inside x b ps).length ≤ ps.length := List.length_filter_le _ _
      have q5 : qs.length = v + (ps.reverse.filter fun p => decide (b ≤ p.1)).length := by omega
      have t3 : (takeIn x b qs.length qs []).cost ≤ v + 1 := by
        have t4 : (takeIn x b qs.length qs []).cost + (ps.reverse.filter fun p => decide (b ≤ p.1)).length ≤ qs.length + 1 := t2
        generalize (takeIn x b qs.length qs []).cost = c at *
        omega
      have key := walk_price G.pos.1 (q := (inside x b ps).length) (v := v) (T := T) (by omega) u2 t3 (by omega) b4 i2
      rw [← q5] at key
      rw [hlen, List.length_cons]
      exact key

theorem forall₂_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Match R l l' → ∀ {y}, y ∈ l' → ∃ x ∈ l, R x y
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons (a := a) h t, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, by simp, h⟩
    · obtain ⟨x, hx, h'⟩ := forall₂_right t hy; exact ⟨x, by simp [hx], h'⟩

/-- The sum of the costs. `c`: the chosen marks; `g`: the main pieces. -/
theorem duo_price {κ T m r c g g' k₁ k₂ k₃ : ℕ} (hκ : 1 ≤ κ) (hT : 1 ≤ T) (hc : c ≤ r) (hg : g ≤ g' + c) (h1 : k₁ ≤ g' + 2 * c + 1) (h2 : k₂ ≤ 6 * κ * (m + (g + 1) * (T + r + 1)))
    (h3 : k₃ ≤ 7 * κ * m + (6 * κ * (T + r + 1) + 1) * r + (12 * κ * (T + r + 1) + 3) * g + 1) : 3 * r + 3 + k₁ + k₂ + k₃ ≤ 30 * κ * (m + (g' + r + 1) * (T + r + 1)) := by
  obtain ⟨B, hB⟩ : ∃ B, B = κ * (T + r + 1) := ⟨_, rfl⟩
  have b2 : 2 ≤ B := by rw [hB]; nlinarith
  have x1 : B * (g + 1) ≤ B * (g' + r + 1) := Nat.mul_le_mul_left _ (by omega)
  have x2 : B * (g + r) ≤ B * (g' + r + 1 + r) := Nat.mul_le_mul_left _ (by omega)
  have x3 : B * r + B * (g' + 1) = B * (g' + r + 1) := by ring
  have x4 : 2 * (g' + r + 1) ≤ B * (g' + r + 1) := Nat.mul_le_mul_right _ b2
  have e2 : 6 * κ * (m + (g + 1) * (T + r + 1)) = 6 * (κ * m) + 6 * (B * (g + 1)) := by rw [hB]; ring
  have e3 : 7 * κ * m + (6 * κ * (T + r + 1) + 1) * r + (12 * κ * (T + r + 1) + 3) * g + 1 = 7 * (κ * m) + 6 * (B * r) + r + 12 * (B * g) + 3 * g + 1 := by rw [hB]; ring
  have e4 : 30 * κ * (m + (g' + r + 1) * (T + r + 1)) = 30 * (κ * m) + 30 * (B * (g' + r + 1)) := by rw [hB]; ring
  have x5 : B * g ≤ B * (g' + r + 1) := Nat.mul_le_mul_left _ (by omega)
  have x6 : B * r ≤ B * (g' + r + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [e2] at h2; rw [e3] at h3; rw [e4]
  omega

/-- **The installation of both levels.** -/
theorem Duo.build_spec (G : K.Good V cov n T κ) (W : World cov n T 0 X lo hi N 𝓕 Z) (hκ : 2 * lg n + 3 ≤ κ) {mk : ℕ → Point → ℤ → Steps ρ} (hmk : Rooted V κ hi X Z ps mk)
    (hr : ps.length ≤ T) (hc : ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) (hh : ∀ p ∈ ps, lo ≤ p.2 ∧ p.2 ≤ hi) (hp : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 ≤ X) {d : ℤ} (hd : 0 < d) {g' h : ℕ}
    (hg : X ≤ d * g') (h1 : 1 ≤ h) (hf : ∀ a b, 0 ≤ a → a ≤ b → b ≤ X → b - a ≤ d → Frame.mk a b lo hi ∈ 𝓕) : let r := Duo.build K mk lo hi d X h ps ps.reverse Z
    r.val.Is V n T 0 X lo hi N 𝓕 ps Z ∧ r.val.Young T ∧ r.val.Small h ∧ r.val.main.slabs.length ≤ g' + ps.length / h ∧ r.val.debt κ T = 0 ∧
      r.cost ≤ 30 * κ * (Z.length + (g' + ps.length + 1) * (T + ps.length + 1)) := by
  intro r
  have hsZ := W.good.sorted
  have hX0 : 0 ≤ X := W.good.cols.1
  have desc : ps.Pairwise fun p q => q.1 < p.1 := hc.imp fun h => h.1
  have asc : ps.reverse.Pairwise fun p q => p.1 < q.1 := List.pairwise_reverse.2 desc
  have ascx : (ps.reverse.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.2 asc
  obtain ⟨e1, e2, e3, e4⟩ := every_spec h1 (ps.reverse.map Prod.fst)
  generalize hE : every h (ps.reverse.map Prod.fst) = E at *
  rw [List.length_map, List.length_reverse] at e2 e3
  obtain ⟨⟨c1, c2, c3, c4⟩, c5⟩ := cutsOf_spec hd hX0 (ascx.sublist e1) (fun c hc' => by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 (e1.subset hc'); exact (hp p (List.mem_reverse.1 hp')).2) hg
  generalize hC : cutsOf d X 0 E.val = C at *
  have few : E.val.length ≤ ps.length / h := (Nat.le_div_iff_mul_le h1).2 (by rw [mul_comm]; exact e2)
  have few' : C.val.length ≤ g' + E.val.length := by exact_mod_cast c4
  have fewE : E.val.length ≤ ps.length := few.trans (Nat.div_le_self _ _)
  have hin : ∀ a b, Next 0 C.val a b → (inside a b ps).length < h := fun a b hab => by
    have bd := Next.bounds c1 hab
    have := e4 a b ascx fun y hy hay => (c3 y hy).elim (fun h => by omega) fun h => Next.free c1 hab y h hay
    rwa [List.filter_map, List.length_map, show (ps.reverse.filter ((fun x => decide (a < x ∧ x < b)) ∘ Prod.fst)) = inside a b ps.reverse from rfl, inside_reverse, List.length_reverse] at this
  obtain ⟨m1, m2, m3, m4⟩ := Family.build_spec G W hκ hmk hr hc hh c1 (fun a b hab => by
    have := Next.bounds c1 hab; exact hf a b this.1 this.2.1.le this.2.2 (c2 a b hab)) hp
  obtain ⟨i1, i2⟩ := inners_spec G W hκ hmk hr hc hh hf (h := h) C.val 0 le_rfl c1 c2 hin
  have f1 : (ps.reverse.filter fun p => decide (0 ≤ p.1)) = ps.reverse := List.filter_eq_self.2 fun p hp' => by simpa using (hp p (List.mem_reverse.1 hp')).1
  have f2 : (Z.filter fun z => decide (0 < z.1)) = Z := List.filter_eq_self.2 fun z hz => by simpa using (W.good.inside z hz).1.1
  rw [f1, f2] at i1 i2
  have mc := build_cols (K := K) (lo := lo) (hi := hi) (x₀ := 0) (ps := ps) (Z := Z) mk C.val
  have hv : r.val = ⟨(Family.build K mk lo hi 0 C.val ps Z).val, (inners K mk lo hi 0 C.val ps.reverse.length ps.reverse Z).val⟩ := by
    simp only [r, Duo.build, val_bind, val_pure, val_lenL, val_mapL, hE, hC]
  have hcost : r.cost = 3 * ps.length + 3 + C.cost + (Family.build K mk lo hi 0 C.val ps Z).cost + (inners K mk lo hi 0 C.val ps.reverse.length ps.reverse Z).cost := by
    simp only [r, Duo.build, cost_bind, cost_pure, val_lenL, val_mapL, cost_lenL, cost_mapL, hE, hC, e3, List.length_reverse]; omega
  generalize Family.build K mk lo hi 0 C.val ps Z = F at *
  generalize inners K mk lo hi 0 C.val ps.reverse.length ps.reverse Z = I at *
  have i0 : ∀ E ∈ I.val, (∀ s ∈ E.slabs, s.age = 0) ∧ E.lines.length < h ∧ E.slabs.length ≤ h := fun E hE => by
    obtain ⟨c, -, h⟩ := forall₂_right i1 hE; exact h.2
  have age0 : ∀ ss : List (Slab γ), (∀ s ∈ ss, s.age = 0) → ages ss = 0 := fun ss h => List.sum_eq_zero fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact h s hs
  rw [hv, hcost]
  refine ⟨⟨m1, match_cols.2 (by rw [mc]; exact match_mem i1 fun _ _ _ _ h => h.1)⟩, ⟨fun s hs => by rw [m2 s hs]; exact G.pos.2, fun E hE s hs => by rw [(i0 E hE).1 s hs]; exact G.pos.2⟩,
    fun E hE => (i0 E hE).2, by simp only [m3]; omega, ?_, ?_⟩
  · unfold Duo.debt Family.debt
    simp only [age0 _ m2, Nat.mul_zero, Nat.zero_add]
    exact List.sum_eq_zero fun x hx => by obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hx; rw [age0 _ (i0 E hE).1, Nat.mul_zero]
  · rw [List.length_reverse] at i2
    exact duo_price G.pos.1 G.pos.2 fewE few' c5 m4 i2

end RangeLIS.BelowHalf.Route
