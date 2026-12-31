module

public import RangeLIS.BelowHalf.RouteAge

/-!
# Part 8: the first installation of a route family

`install` goes through the pieces from the right. At the cut `x` a line whose source `p` lies before `x` has so far the pieces after `x`, with the weights `H(p, ·)` up to `x`;
a line that begins later is complete. So every line is right (`Line.Is`) for the pieces that are there; a source may lie at a cut or inside a piece.

* `Rooted`: the vectors that the static oracle of the birth gives.
* **`Family.build_spec`**: the family is right, all ages are `0`, and it takes `6 κ (m + (g + 1) (T + r + 1))` steps for `m` points, `r` sources, `g` pieces.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ : ℕ}
  {x₀ X lo hi : ℤ} {N : Past} {𝓕 : Set Frame} {ps Z : List Point}

/-- Columns that increase strictly, from `x` to `X`. -/
def Grows : ℤ → List ℤ → ℤ → Prop
  | x, [], X => x = X
  | x, b :: bs, X => x < b ∧ Grows b bs X

/-- `a` and `b` are neighbours in `x :: bs`. -/
def Next : ℤ → List ℤ → ℤ → ℤ → Prop
  | _, [], _, _ => False
  | x, b' :: bs, a, b => (a = x ∧ b = b') ∨ Next b' bs a b

theorem Grows.le {X : ℤ} : ∀ {bs : List ℤ} {x : ℤ}, Grows x bs X → x ≤ X
  | [], _, h => le_of_eq h
  | _ :: _, _, h => h.1.le.trans h.2.le

theorem Grows.mem {X : ℤ} : ∀ {bs : List ℤ} {x : ℤ}, Grows x bs X → ∀ b ∈ bs, x < b ∧ b ≤ X
  | b :: bs, x, h, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨h.1, h.2.le⟩
    · have := h.2.mem c hc; exact ⟨h.1.trans this.1, this.2⟩

/-- `mk` gives the vectors of the sources at the birth. -/
def Rooted (V : KitInv ρ γ τ ν) (κ : ℕ) (hi X : ℤ) (Z ps : List Point) (mk : ℕ → Point → ℤ → Steps ρ) : Prop :=
  ∀ i p x, ps[i]? = some p → p.1 ≤ x → x ≤ X → V.vec (mk i p x).val p.2 hi (strip Z p.1 x p.2) ∧ (mk i p x).cost ≤ κ

/-! ### Lists -/

theorem upTo_spec (b : ℤ) : ∀ {Z : List Point}, Sorted Z → (upTo b Z).val = (Z.filter fun z => decide (z.1 ≤ b), Z.filter fun z => decide (b < z.1)) ∧
    (upTo b Z).cost ≤ (Z.filter fun z => decide (z.1 ≤ b)).length + 1
  | [], _ => ⟨rfl, by simp [upTo]⟩
  | z :: Z, hZ => by
    by_cases c : z.1 ≤ b
    · obtain ⟨a1, a2⟩ := upTo_spec b (List.Pairwise.of_cons hZ)
      simp only [upTo, c, ↓reduceIte, val_bind, val_pure, a1, cost_bind, cost_tick, cost_pure, List.filter_cons, decide_true, List.length_cons, not_lt.2 c, decide_false,
        Bool.false_eq_true]
      exact ⟨trivial, by omega⟩
    · have h1 : ∀ y ∈ z :: Z, b < y.1 := fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact not_le.1 c
        · exact (not_le.1 c).trans (List.rel_of_pairwise_cons hZ hy)
      have e1 : (z :: Z).filter (fun z => decide (z.1 ≤ b)) = [] := List.filter_eq_nil_iff.2 fun y hy => by have := h1 y hy; simp; omega
      have e2 : (z :: Z).filter (fun z => decide (b < z.1)) = z :: Z := List.filter_eq_self.2 fun y hy => by simpa using h1 y hy
      rw [e1, e2]
      simp only [upTo, c, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      exact ⟨trivial, by simp⟩

theorem feeds_spec {mk : ℕ → Point → ℤ → Steps ρ} {x : ℤ} : ∀ (ps : List Point) (i : ℕ),
    (∀ k p, ps[k]? = some p → p.1 ≤ x → V.vec (mk (i + k) p x).val p.2 hi (strip Z p.1 x p.2) ∧ (mk (i + k) p x).cost ≤ κ) →
    Match (fun (i : ℤ × ρ) (p : Point) => i.1 = p.2 ∧ V.vec i.2 p.2 hi (strip Z p.1 x p.2)) (feeds mk x i ps).val (begun x ps) ∧ (feeds mk x i ps).cost ≤ (κ + 1) * ps.length + 1
  | [], i, _ => ⟨.nil, by simp [feeds]⟩
  | p :: ps, i, h => by
    obtain ⟨a1, a2⟩ := feeds_spec ps (i + 1) fun k q hq hx => by have := h (k + 1) q (by simpa using hq) hx; rwa [show i + (k + 1) = i + 1 + k by omega] at this
    by_cases c : p.1 ≤ x
    · obtain ⟨b1, b2⟩ := h 0 p rfl c
      simp only [feeds, c, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, begun, List.filter_cons, decide_true]
      exact ⟨.cons ⟨rfl, b1⟩ a1, by rw [Nat.mul_succ]; rw [add_zero] at b2; omega⟩
    · simp only [feeds, c, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, begun, List.filter_cons, decide_false, Bool.false_eq_true]
      exact ⟨a1, by rw [Nat.mul_succ]; omega⟩

/-- At the last column. -/
theorem ends_spec {mk : ℕ → Point → ℤ → Steps ρ} (G : K.Good V cov n T κ) {x : ℤ} : ∀ (ps : List Point) (i : ℕ),
    (∀ k p, ps[k]? = some p → V.vec (mk (i + k) p x).val p.2 hi (strip Z p.1 x p.2) ∧ (mk (i + k) p x).cost ≤ κ) → (∀ p ∈ ps, p.1 ≤ x) →
    let r : Steps (List (Line ρ γ ν)) := ends mk x i ps
    (r.val.map Line.src = ps ∧ ∀ L ∈ r.val, L.Is V x lo hi Z []) ∧ r.cost ≤ (κ + 1) * ps.length + 1
  | [], i, _, _ => ⟨⟨rfl, by simp [ends]⟩, by simp [ends]⟩
  | p :: ps, i, h, hx => by
    obtain ⟨⟨a1, a2⟩, a3⟩ := ends_spec G ps (i + 1) (fun k q hq => by have := h (k + 1) q (by simpa using hq); rwa [show i + (k + 1) = i + 1 + k by omega] at this)
      fun p hp => hx p (by simp [hp])
    obtain ⟨b1, b2⟩ := h 0 p rfl
    rw [add_zero] at b1 b2
    simp only [ends, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, List.map_cons, a1]
    refine ⟨⟨trivial, fun L hL => ?_⟩, by rw [Nat.mul_succ]; omega⟩
    rcases List.mem_cons.1 hL with rfl | hL
    · exact ⟨rfl, b1⟩
    · exact a2 L hL

/-- One more piece before the others, for all lines that have begun. The source of a line that has not may lie inside the new piece. -/
theorem front_spec {x b : ℤ} {g : γ} {ss : List (Slab γ)} {S : Shelf} (hZ : Sorted Z) (G : K.Good V cov n T κ) (hxb : x < b) (hP : Path b ss X) (hL : ∀ s ∈ ss, s.Is V n T lo hi N 𝓕 Z) :
    ∀ (Ls : List (Line ρ γ ν)) (is : List (ℤ × ρ)) (ys : List ν), (∀ L ∈ Ls, L.Is V X lo hi Z ss ∧ lo ≤ L.src.2) →
    Match (fun (i : ℤ × ρ) (p : Point) => i.1 = p.2 ∧ V.vec i.2 p.2 hi (strip Z p.1 x p.2)) is (begun x (Ls.map Line.src)) →
    Match (fun (y : ν) (p : Point) => V.name g ((Frame.mk x b lo hi).box Z) y p.2 (strip Z p.1 x p.2)) ys (begun x (Ls.map Line.src)) →
    let r := front x b g is ys Ls
    (r.val.map Line.src = Ls.map Line.src ∧ ∀ L ∈ r.val, L.Is V X lo hi Z (⟨x, b, g, 0, S⟩ :: ss)) ∧ r.cost ≤ Ls.length + 1 := by
  have rest : ∀ L : Line ρ γ ν, L.Is V X lo hi Z ss → ¬ L.src.1 ≤ x → L.Is V X lo hi Z (⟨x, b, g, 0, S⟩ :: ss) := fun L h hb => by
    unfold Line.Is at h ⊢
    rwa [after, List.filter_cons_of_neg (by simpa using hb), entry, if_neg hb]
  intro Ls
  induction Ls with
  | nil => intro is ys _ _ _; cases is <;> cases ys <;> exact ⟨⟨rfl, by simp [front]⟩, by simp [front]⟩
  | cons L Ls ih =>
    intro is ys h h1 h2
    obtain ⟨hF, hlo⟩ := h L (by simp)
    have h' : ∀ L ∈ Ls, L.Is V X lo hi Z ss ∧ lo ≤ L.src.2 := fun L hL => h L (by simp [hL])
    by_cases c : L.src.1 ≤ x
    · simp only [begun, List.map_cons, List.filter_cons, c, decide_true, ↓reduceIte] at h1 h2
      cases h1 with
      | @cons i _ is _ i1 i2 =>
        cases h2 with
        | @cons y _ ys _ y1 y2 =>
          obtain ⟨⟨a1, a2⟩, a3⟩ := ih is ys h' i2 y2
          simp only [front, c, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.map_cons, List.length_cons, a1]
          refine ⟨⟨trivial, fun M hM => ?_⟩, by omega⟩
          rcases List.mem_cons.1 hM with rfl | hM
          · unfold Line.Is at hF ⊢
            simp only at hF ⊢
            rw [entry_first hP (c.trans hxb.le)] at hF
            rw [after, List.filter_cons_of_pos (by simpa using c), List.map_cons, entry, if_pos c]
            refine ⟨_, _, rfl, ⟨rfl, rfl⟩, i1.2, y1, carries_congr G (after_live hL) (fun t t1 t2 => ?_) hF⟩
            rw [← source_step hZ c hxb.le t1]
            exact thru_congr (fun _ _ _ => rfl) (fun i j j1 _ j2 => (strip_box ⟨x, b, lo, hi⟩ Z (hlo.trans j1) j2).symm) t2
          · exact a2 M hM
    · simp only [begun, List.map_cons, List.filter_cons, c, decide_false, Bool.false_eq_true, ↓reduceIte] at h1 h2
      cases is with
      | nil =>
        have hno : begun x (Ls.map Line.src) = [] := List.forall₂_nil_left_iff.1 h1
        have hr : (front x b g [] ys (L :: Ls)).val = L :: Ls ∧ (front x b g [] ys (L :: Ls)).cost = 1 := by simp [front]
        simp only [hr.1, hr.2]
        refine ⟨⟨trivial, fun M hM => ?_⟩, by omega⟩
        rcases List.mem_cons.1 hM with rfl | hM
        · exact rest _ hF c
        · refine rest _ (h' M hM).1 fun hx => ?_
          have : M.src ∈ begun x (Ls.map Line.src) := List.mem_filter.2 ⟨List.mem_map_of_mem hM, by simpa using hx⟩
          rw [hno] at this; simp at this
      | cons i is =>
        cases ys with
        | nil => rw [show (Ls.map Line.src).filter (fun p => decide (p.1 ≤ x)) = [] from List.forall₂_nil_left_iff.1 h2] at h1; cases h1
        | cons y ys =>
          obtain ⟨⟨a1, a2⟩, a3⟩ := ih (i :: is) (y :: ys) h' h1 h2
          simp only [front, c, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.map_cons, List.length_cons, a1]
          refine ⟨⟨trivial, fun M hM => ?_⟩, by omega⟩
          rcases List.mem_cons.1 hM with rfl | hM
          · exact rest _ hF c
          · exact a2 M hM

/-! ### All pieces -/

theorem install_spec (G : K.Good V cov n T κ) (W : World cov n T x₀ X lo hi N 𝓕 Z) (hκ : 2 * lg n + 3 ≤ κ) {mk : ℕ → Point → ℤ → Steps ρ} (hmk : Rooted V κ hi X Z ps mk)
    (hr : ps.length ≤ T) (hc : ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) (hh : ∀ p ∈ ps, lo ≤ p.2 ∧ p.2 ≤ hi) : ∀ (bs : List ℤ) (x : ℤ), x₀ ≤ x → Grows x bs X →
    (∀ a b, Next x bs a b → Frame.mk a b lo hi ∈ 𝓕) → (∀ p ∈ ps, p.1 ≤ X) → let r := install K mk lo hi ps x bs (Z.filter fun z => decide (x < z.1))
    (Path x r.val.1 X ∧ (∀ s ∈ r.val.1, s.Is V n T lo hi N 𝓕 Z ∧ s.age = 0) ∧ r.val.1.length = bs.length) ∧
      (r.val.2.map Line.src = ps ∧ ∀ L ∈ r.val.2, L.Is V X lo hi Z r.val.1) ∧
      r.cost ≤ 6 * κ * ((Z.filter fun z => decide (x < z.1)).length + (bs.length + 1) * (T + ps.length + 1)) := by
  have hsZ := W.good.sorted
  have h1κ := G.pos.1
  intro bs
  induction bs with
  | nil =>
    intro x h0 hg _ hp
    cases hg
    have hx := hp
    obtain ⟨⟨a1, a2⟩, a3⟩ := ends_spec (lo := lo) G (x := X) (Z := Z) (hi := hi) ps 0 (fun k p hk => by rw [zero_add]; exact hmk k p X hk (hx p (List.mem_of_getElem? hk)) le_rfl) hx
    simp only [install, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_nil]
    refine ⟨⟨rfl, by simp, trivial⟩, ⟨a1, a2⟩, ?_⟩
    nlinarith [Nat.mul_le_mul h1κ (le_refl ps.length)]
  | cons b bs ih =>
    intro x h0 hg hf hp
    have hb : b ≤ X := hg.2.le
    obtain ⟨u1, u2⟩ := upTo_spec b (hsZ.filter fun z => decide (x < z.1))
    have e2 : (Z.filter fun z => decide (x < z.1)).filter (fun z => decide (b < z.1)) = Z.filter fun z => decide (b < z.1) := by
      rw [List.filter_filter]; refine List.filter_congr fun z _ => ?_
      have := hg.1; rw [Bool.eq_iff_iff]; simp; omega
    have e1 : (Z.filter fun z => decide (x < z.1)).filter (fun z => decide (z.1 ≤ b)) = (Frame.mk x b lo hi).box Z := by
      rw [List.filter_filter]; refine List.filter_congr fun z hz => ?_
      have : lo < z.2 ∧ z.2 ≤ hi := (W.good.inside z hz).2
      rw [Bool.eq_iff_iff]; simp only [WaveLIS.interior, Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [e1] at u1 u2; rw [e2] at u1
    have hlen : (Z.filter fun z => decide (x < z.1)).length = ((Frame.mk x b lo hi).box Z).length + (Z.filter fun z => decide (b < z.1)).length := by
      rw [← e1, ← e2, ← List.length_append]
      have := (List.filter_append_perm (fun z : Point => decide (z.1 ≤ b)) (Z.filter fun z => decide (x < z.1))).length_eq
      rw [← this]
      congr 2
      exact List.filter_congr fun z _ => by rw [Bool.eq_iff_iff]; simp
    obtain ⟨⟨a1, a2, a3⟩, ⟨a5, a6⟩, a7⟩ := ih b (h0.trans hg.1.le) hg.2 (fun a c h => hf a c (Or.inr h)) hp
    generalize hR : install K mk lo hi ps b bs (Z.filter fun z => decide (b < z.1)) = R at *
    have hF : (Frame.mk x b lo hi) ∈ 𝓕 := hf x b (Or.inl ⟨rfl, rfl⟩)
    have hgood : (Frame.mk x b lo hi).Good n ((Frame.mk x b lo hi).box Z) := box_good W.good ⟨hg.1.le, h0, hb⟩ ⟨rfl, rfl⟩
    have hz := W.small _ hF
    obtain ⟨i1, i2⟩ := feeds_spec (V := V) (Z := Z) (hi := hi) (κ := κ) (mk := mk) (x := x) ps 0 fun k p hk hx => by rw [zero_add]; exact hmk k p x hk hx (hg.1.le.trans hb)
    generalize hI : feeds mk x 0 ps = I at *
    have hbeg : ∀ p ∈ begun x ps, p ∈ ps ∧ p.1 ≤ x := fun p hp => by simpa [begun] using hp
    have hfd := feeds_ok (lo := lo) (hi := hi) hsZ (b := b) (hc.filter _) (fun p hp => hh p (hbeg p hp).1) fun p hp => (hbeg p hp).2
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := G.build hgood hz (by rw [i1.length_eq]; exact (List.length_filter_le _ _).trans hr) (W.sure _ hF 0 _ (Nat.zero_le _) (W.now _ hF)) hfd (List.forall₂_map_right_iff.2 i1)
    generalize hB : K.build ⟨x, b, lo, hi⟩ I.val ((Frame.mk x b lo hi).box Z) = Bd at *
    obtain ⟨f1, f2⟩ := Shelf.fill_spec hg.1.le hgood.cols.2 hgood.sorted fun z hz => (hgood.inside z hz).1
    generalize hS : Shelf.fill x b ((Frame.mk x b lo hi).box Z) = Fl at *
    obtain ⟨⟨r1, r2⟩, r3⟩ := front_spec (S := Fl.val) hsZ G hg.1 a1 (fun s hs => (a2 s hs).1) R.val.2 I.val Bd.val.2
      (fun L hL => ⟨a6 L hL, (hh _ (by rw [← a5]; exact List.mem_map_of_mem hL)).1⟩) (by rw [a5]; exact i1) (by rw [a5]; exact List.forall₂_map_right_iff.1 b3)
    have hl2 : R.val.2.length = ps.length := by have := congrArg List.length a5; simpa using this
    rw [hl2] at r3
    simp only [install, val_bind, val_pure, cost_bind, cost_tick, cost_pure, u1, hR, hI, hB, hS, List.length_cons]
    refine ⟨⟨⟨⟨rfl, hg.1⟩, a1⟩, fun s hs => ?_, by rw [a3]⟩, ⟨r1.trans a5, r2⟩, ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨⟨hF, b1, by change N (Frame.mk x b lo hi) 0 _; rw [b2]; exact W.now _ hF, _, f1, by change _ ≤ _ + 0; omega⟩, rfl⟩
      · exact a2 s hs
    · rw [hlen]
      generalize ((Frame.mk x b lo hi).box Z).length = m at *
      have f3 : (lg n + 3) * (m + 1) ≤ κ * (m + 1) := Nat.mul_le_mul_right _ (by omega)
      have h3 := Nat.mul_le_mul h1κ (le_refl m)
      have h4 := Nat.mul_le_mul h1κ (le_refl ps.length)
      have h5 : 6 * κ * (m + (Z.filter fun z => decide (b < z.1)).length + (bs.length + 1 + 1) * (T + ps.length + 1)) =
        6 * κ * ((Z.filter fun z => decide (b < z.1)).length + (bs.length + 1) * (T + ps.length + 1)) + 6 * κ * (m + T + ps.length + 1) := by ring
      rw [h5]
      nlinarith

/-- **The first installation of a family.** -/
theorem Family.build_spec (G : K.Good V cov n T κ) (W : World cov n T x₀ X lo hi N 𝓕 Z) (hκ : 2 * lg n + 3 ≤ κ) {mk : ℕ → Point → ℤ → Steps ρ}
    (hmk : Rooted V κ hi X Z ps mk) (hr : ps.length ≤ T) (hc : ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) (hh : ∀ p ∈ ps, lo ≤ p.2 ∧ p.2 ≤ hi) {cuts : List ℤ}
    (hg : Grows x₀ cuts X) (hf : ∀ a b, Next x₀ cuts a b → Frame.mk a b lo hi ∈ 𝓕) (hp : ∀ p ∈ ps, x₀ ≤ p.1 ∧ p.1 ≤ X) : let r := Family.build K mk lo hi x₀ cuts ps Z
    r.val.Is V n T x₀ X lo hi N 𝓕 ps Z ∧ (∀ s ∈ r.val.slabs, s.age = 0) ∧ r.val.slabs.length = cuts.length ∧
      r.cost ≤ 6 * κ * (Z.length + (cuts.length + 1) * (T + ps.length + 1)) := by
  have e : (Z.filter fun z => decide (x₀ < z.1)) = Z := List.filter_eq_self.2 fun z hz => by simpa using (W.good.inside z hz).1.1
  obtain ⟨⟨a1, a2, a3⟩, ⟨a5, a6⟩, a7⟩ := install_spec G W hκ hmk hr hc hh cuts x₀ le_rfl hg hf fun p h => (hp p h).2
  rw [e] at a1 a2 a3 a5 a6 a7
  simp only [Family.build, val_bind, val_pure, cost_bind, cost_pure, add_zero]
  exact ⟨⟨⟨rfl, rfl⟩, a1, fun s hs => (a2 s hs).1, ⟨hc, hh, hp⟩, a5, a6⟩, fun s hs => (a2 s hs).2, a3, a7⟩

/-! ### For rows of finer pieces, and for families without sources inside -/

/-- **The same first vectors for the columns `(a, b]`** and a stretch `qs` of the sources that begins after `k` others. -/
theorem Rooted.sub (G : K.Good V cov n T κ) {mk : ℕ → Point → ℤ → Steps ρ} (h : Rooted V κ hi X Z ps mk) (hZ : ∀ z ∈ Z, lo < z.2 ∧ z.2 ≤ hi) {a b : ℤ} (hb : b ≤ X) {k : ℕ} {qs : List Point}
    (hq : ∀ i p, qs[i]? = some p → ps[k + i]? = some p ∧ a ≤ p.1 ∧ lo ≤ p.2) : Rooted V κ hi b ((Frame.mk a b lo hi).box Z) qs fun i => mk (k + i) := fun i p x hi' hx hxb => by
  obtain ⟨h1, h2, h3⟩ := hq i p hi'
  obtain ⟨a1, a2⟩ := h (k + i) p x h1 hx (hxb.trans hb)
  refine ⟨G.vec_congr a1 fun t _ t2 => ?_, a2⟩
  have e := box_within (F := ⟨p.1, x, p.2, t⟩) (a := a) (b := b) hZ ⟨h2, hxb⟩
  rw [← strip_box ⟨p.1, x, p.2, t⟩ Z le_rfl le_rfl, ← e]
  exact strip_box ⟨p.1, x, p.2, t⟩ ((Frame.mk a b lo hi).box Z) le_rfl le_rfl

end RangeLIS.BelowHalf.Route
