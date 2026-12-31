import RangeLIS.Curve.MTextRegions

/-!
# Paper, §13: `lem:regions` (b), terms and pivots, and (c), density

**Paper:** `lem:regions`.

The statement is quoted in `MTextRegions`.  (c) is `lem_regions_c`: for a large region with `V ≥ M S ρ`, for a small triangle with `V = M ⌊S/M⌋` and the quota `⌊S/M⌋`.
"In use": from the birth to the last date, both included.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open Finset
open RangeLIS.PaperText.Below (Pt OneEach tr span bits btw mem_btw)
open RangeLIS.Curve.Sample (drawn missing)

variable {G : History} {w S Qs : ℕ} {rec : ℕ → Finset ℤ}

/-! ### What lem:cells promises -/

/-- `Λ = T₀(x₁, z₂)`. -/
def lam (P₀ : Finset Pt) (a b : ℤ) (R : Box) : ℕ := tr P₀ a b R.r₁ R.c₂

/-- **The box `c` is divided as in lem:cells**, with the threshold `V`, into at most `K` rectangles; `true` marks the high ones.  `P₀`: the points at the birth, `(a, b]`: the slab. -/
structure Divided (P₀ : Finset Pt) (a b : ℤ) (M V K : ℕ) (c : Box) (L : List (Box × Bool)) : Prop where
  few : L.length ≤ K
  inside : ∀ R ∈ L, R.1.Within c ∧ R.1.r₁ ≤ R.1.r₂ ∧ R.1.c₁ ≤ R.1.c₂
  one : ∀ x z, c.Has x z → L.countP (fun R => decide (R.1.Has x z)) = 1
  low : (L.filter fun R => !R.2).length ≤ 1 ∧ ∀ R ∈ L, R.2 = false → lam P₀ a b R.1 < 2 * V
  high : ∀ R ∈ L, R.2 = true → V ≤ lam P₀ a b R.1
  /-- eq:loss with `δ = 1/M` -/
  loss : ∀ R ∈ L, R.2 = true → ∀ x z, R.1.Has x z → M * lam P₀ a b R.1 ≤ M * tr P₀ a b x z + 2 * lam P₀ a b R.1

/-! ### Terms and pivots -/

/-- eq:pivots: a layer has at most `M m_*/Λ` pivots. -/
theorem drawn_card (M : ℕ) (P₀ : Finset Pt) (a b x₁ z₂ : ℤ) (χ : ℕ) : (drawn M P₀ a b x₁ z₂ χ).card * tr P₀ a b x₁ z₂ ≤ M * (span P₀ a b x₁ z₂).card := by
  unfold drawn Sample.layerAt
  dsimp only
  split_ifs with h
  · exact h
  · simp

/-- The span has no more points than the region has records: "the height of each is a record". -/
theorem span_held {P₀ : Finset Pt} {a b : ℤ} {R c : Box} {H : Finset ℤ} (one : OneEach P₀) (hw : R.Within c) (hP : ∀ p ∈ P₀, a < p.1 → p.1 ≤ b → c.Sees p.2 → p.2 ∈ H) : (span P₀ a b R.r₁ R.c₂).card ≤ held H c := by
  refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp p' hp' e => ?_
  · obtain ⟨h1, h2, h3⟩ := mem_btw.1 hp
    have h4 : a < p.1 ∧ R.r₁ < p.2 := h2
    have h5 : p.1 ≤ b ∧ p.2 ≤ R.c₂ := h3
    have s : c.Sees p.2 := by unfold Box.Sees; unfold Box.Within at hw; omega
    exact mem_filter.2 ⟨hP p h1 h4.1 h5.1 s, s⟩
  · exact one p (mem_btw.1 hp).1 p' (mem_btw.1 hp').1 (Or.inr e)

/-- **How the regions at a date are divided.**  A large region `g` with the points `P g` at its birth: by lem:cells with `V g ≥ M S ρ`, that is `V g · S ≥ M m`; `A g R γ` is the layer number `γ` of a high rectangle, drawn with one of the random numbers (the own one, or that of the layer whose copy it is).  A small triangle: `small g` terms and pivots, as lem:small counts them. -/
structure Laid (G : History) (rec : ℕ → Finset ℤ) (S M K Q u : ℕ) (a b : ℤ) (s : ℕ) (P : Gen → Finset Pt) (V : Gen → ℕ) (L : Gen → List (Box × Bool)) (A : Gen → Box → Fin Q → Finset Pt) (small : Gen → ℕ) : Prop where
  one : ∀ g ∈ G.V s, OneEach (P g)
  /-- the heights of the points are records -/
  known : ∀ g ∈ G.V s, ∀ p ∈ P g, a < p.1 → p.1 ≤ b → g.dom.Sees p.2 → p.2 ∈ rec g.birth
  cells : ∀ g ∈ larges G s, Divided (P g) a b M (V g) K g.dom (L g)
  thr : ∀ g ∈ larges G s, M * held (rec g.birth) g.dom ≤ V g * S
  layers : ∀ g ∈ larges G s, ∀ R ∈ L g, ∀ γ, ∃ χ, A g R.1 γ = drawn M (P g) a b R.1.r₁ R.1.c₂ χ
  tiny : ∀ g ∈ smalls G s, small g * S ≤ u * (S + held (rec g.birth) g.dom)

/-- The terms and pivots of a large region, with repetitions. -/
def weigh {Q : ℕ} (L : List (Box × Bool)) (A : Box → Fin Q → Finset Pt) : ℕ := (L.map fun R => 1 + if R.2 then ∑ γ, (A R.1 γ).card else 0).sum

/-- "By eq:pivots a layer has at most `M S² ρ/Λ ≤ M S² ρ/V ≤ S` pivots." -/
theorem layer_le {P₀ : Finset Pt} {a b : ℤ} {M V K χ : ℕ} {c : Box} {L : List (Box × Bool)} {H : Finset ℤ} (d : Divided P₀ a b M V K c L) (one : OneEach P₀) (hP : ∀ p ∈ P₀, a < p.1 → p.1 ≤ b → c.Sees p.2 → p.2 ∈ H)
    (hV : M * held H c ≤ V * S) (h0 : 0 < V) {R : Box × Bool} (hR : R ∈ L) (ht : R.2 = true) : (drawn M P₀ a b R.1.r₁ R.1.c₂ χ).card ≤ S := by
  have h1 := drawn_card M P₀ a b R.1.r₁ R.1.c₂ χ
  have h2 := span_held one (d.inside R hR).1 hP
  have h3 : V ≤ tr P₀ a b R.1.r₁ R.1.c₂ := d.high R hR ht
  refine Nat.le_of_mul_le_mul_right ?_ h0
  calc _ ≤ (drawn M P₀ a b R.1.r₁ R.1.c₂ χ).card * tr P₀ a b R.1.r₁ R.1.c₂ := Nat.mul_le_mul_left _ h3
    _ ≤ M * held H c := h1.trans (Nat.mul_le_mul_left _ h2)
    _ ≤ S * V := by rw [Nat.mul_comm S]; exact hV

theorem sum_le_mul {α : Type} (f : α → ℕ) (c : ℕ) : ∀ L : List α, (∀ x ∈ L, f x ≤ c) → (L.map f).sum ≤ L.length * c
  | [], _ => by simp
  | x :: L, h => by
    have := sum_le_mul f c L fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h1 := h x List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem mem_larges {s : ℕ} {g : Gen} : g ∈ larges G s ↔ g ∈ G.V s ∧ ¬ g.dom.Small := by unfold larges; rw [List.mem_filter, decide_eq_true_eq]
theorem mem_smalls {s : ℕ} {g : Gen} : g ∈ smalls G s ↔ g ∈ G.V s ∧ g.dom.Small := by unfold smalls; rw [List.mem_filter, decide_eq_true_eq]

/-- **lem:regions (b), second claim**: the terms and pivots at the date `s`, with repetitions, are at most `F · (1 + m/S)`, with `F = (Q + 1) K · levels + u (2 levels + 1)`; here multiplied by `S`. -/
theorem lem_regions_b {M K Q u m s : ℕ} {a b : ℤ} {P : Gen → Finset Pt} {V : Gen → ℕ} {L : Gen → List (Box × Bool)} {A : Gen → Box → Fin Q → Finset Pt} {small : Gen → ℕ}
    (h : G.Good w) (r : Ruled G S Qs rec) (hM : 1 ≤ M) (hm : ∀ s, held (rec s) (tri G.d G.e) ≤ m) (c : Laid G rec S M K Q u a b s P V L A small) :
    (((larges G s).map fun g => weigh (L g) (A g)).sum + ((smalls G s).map small).sum) * S ≤ ((Q + 1) * K * G.levels + u * (2 * G.levels + 1)) * (S + m) := by
  have S1 := r.pos.1
  have big : ∀ g ∈ larges G s, weigh (L g) (A g) ≤ (Q + 1) * K * S := fun g hg => by
    obtain ⟨g1, g2⟩ := mem_larges.1 hg
    have rl := r.large s g g1 g2
    have V0 : 0 < V g := by
      rcases Nat.eq_zero_or_pos (V g) with e | e
      · have := c.thr g hg
        rw [e, Nat.zero_mul] at this
        have : 0 < M * held (rec g.birth) g.dom := Nat.mul_pos hM (by omega)
        omega
      · exact e
    refine (sum_le_mul _ (1 + Q * S) _ fun R hR => ?_).trans ?_
    · split_ifs with ht
      · refine Nat.add_le_add_left ((sum_le_sum fun γ _ => ?_).trans (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])) 1
        obtain ⟨χ, e⟩ := c.layers g hg R hR γ
        rw [e]
        exact layer_le (c.cells g hg) (c.one g g1) (c.known g g1) (c.thr g hg) V0 hR ht
      · omega
    · calc _ ≤ K * (S + Q * S) := Nat.mul_le_mul (c.cells g hg).few (by omega)
        _ = _ := by ring
  have cnt : (larges G s).length * S ^ 2 ≤ G.levels * m := by
    have h1 : ∀ L : List Gen, (∀ g ∈ L, S ^ 2 ≤ held (rec g.birth) g.dom) → L.length * S ^ 2 ≤ (L.map fun g => held (rec g.birth) g.dom).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons g L ih =>
        have := ih fun g hg => hL g (List.mem_cons_of_mem _ hg)
        have := hL g List.mem_cons_self
        rw [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]; omega
    exact (h1 _ fun g hg => (r.large s g (mem_larges.1 hg).1 (mem_larges.1 hg).2).le).trans ((sum_filter_le _ _ _).trans (sum_held h r (hm s)))
  have num : (smalls G s).length ≤ (larges G s).length + 1 := by
    have e := (h.parts s).length_eq
    rw [List.length_map, List.countP_map] at e
    have e1 : (larges G s).length = (G.V s).countP ((fun b => decide (¬ b.Small)) ∘ Gen.dom) := by unfold larges; rw [List.countP_eq_length_filter]; rfl
    have e2 : (smalls G s).length + (larges G s).length = (G.V s).length := by
      unfold smalls larges
      have := List.length_eq_length_filter_add (l := G.V s) fun g => decide g.dom.Small
      simp only [decide_not]
      omega
    omega
  have p1 : ((larges G s).map fun g => weigh (L g) (A g)).sum * S ≤ (Q + 1) * K * (G.levels * m) :=
    calc _ ≤ (larges G s).length * ((Q + 1) * K * S) * S := Nat.mul_le_mul_right _ (sum_le_mul _ _ _ big)
      _ = (Q + 1) * K * ((larges G s).length * S ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cnt
  have p2 : ((smalls G s).map small).sum * S ≤ u * ((smalls G s).length * S + G.levels * m) := by
    have h1 : ∀ L : List Gen, (∀ g ∈ L, small g * S ≤ u * (S + held (rec g.birth) g.dom)) → (L.map small).sum * S ≤ u * (L.length * S + (L.map fun g => held (rec g.birth) g.dom).sum) := by
      intro L hL
      induction L with
      | nil => simp
      | cons g L ih =>
        have i1 := ih fun g hg => hL g (List.mem_cons_of_mem _ hg)
        have i2 := hL g List.mem_cons_self
        rw [List.map_cons, List.sum_cons, List.length_cons, List.map_cons, List.sum_cons]
        calc _ = small g * S + (L.map small).sum * S := by ring
          _ ≤ _ := Nat.add_le_add i2 i1
          _ = _ := by ring
    exact (h1 _ c.tiny).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((sum_filter_le _ _ _).trans (sum_held h r (hm s))) _))
  have p3 : (smalls G s).length * S ≤ S + G.levels * m := by
    have : (larges G s).length * S ≤ (larges G s).length * S ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
    have := Nat.mul_le_mul_right S num
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  calc _ = ((larges G s).map fun g => weigh (L g) (A g)).sum * S + ((smalls G s).map small).sum * S := by ring
    _ ≤ (Q + 1) * K * (G.levels * m) + u * (S + G.levels * m + G.levels * m) := Nat.add_le_add p1 (p2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right p3 _)))
    _ ≤ (Q + 1) * K * G.levels * (S + m) + u * ((2 * G.levels + 1) * (S + m)) := by
      refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ ?_)
      · rw [Nat.mul_assoc _ G.levels]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      · nlinarith [Nat.zero_le (G.levels * S), Nat.zero_le m]
    _ = _ := by ring

/-! ### (c) -/

open Ind (Truth Place Shows)

/-- **lem:regions (c)**: "With these `V` the high rectangles of all regions are dense while they are in use."  `D₁`: the birth of the region `g`; `D`: any later date at which it is in use, its last one included.  Every high rectangle of a division with the threshold `V`: in a large region `V ≥ M S ρ`; in a small triangle `V = M Q_s`, with the quota `Q_s = ⌊S/M⌋`. -/
theorem lem_regions_c {W : Truth} {I : Place} {B now D₁ D V K : ℕ} {g : Gen} {c : Box} {L : List (Box × Bool)} (hW : W.Ok B) (hI : I.Ok W) (hG : Shows W I G now) (h : G.Good w) (r : Ruled G S Qs rec) (hn : now ≤ W.es.length)
    (h0 : I.D₀ ≤ D₁) (h1 : D₁ ≤ D) (h2 : D ≤ now) (hb : I.loc W D₁ = g.birth) (use : g ∈ G.V (I.loc W D) ∨ G.Ends g (I.loc W D)) (hc : c.Within g.dom) (hV : 1 ≤ V)
    (thr : if g.dom.Small then V = Sample.bins W.n * Qs else Sample.bins W.n * held (rec g.birth) g.dom ≤ V * S)
    (d : Divided (I.file W D₁) I.a I.b (Sample.bins W.n) V K c L) {R : Box × Bool} (hR : R ∈ L) (ht : R.2 = true) {x z : ℤ} (hx : R.1.Has x z) (hxz : x ≤ z) :
    bits W.n ^ 3 * missing (Sample.bins W.n) W.χ (I.file W D₁) (I.file W D) I.a I.b R.1.r₁ R.1.c₂ x z < W.Q := by
  have S1 := r.pos.1
  have rw' := (d.inside R hR).1.trans hc
  have alive : ∃ s, g ∈ G.V s := by
    rcases use with k | ⟨s, -, k, -⟩
    · exact ⟨_, k⟩
    · exact ⟨s, k⟩
  obtain ⟨s, hs⟩ := alive
  have gw := (h.proper hs).2
  have lab : I.d ≤ R.1.r₁ ∧ R.1.c₂ ≤ I.e := by
    have := rw'.trans gw
    unfold Box.Within tri at this
    have := hG.ends
    dsimp only at *; omega
  have cnt : G.count R.1 g.birth (I.loc W D) ≤ quota S Qs rec g := by
    have a : G.count R.1 g.birth (I.loc W D) ≤ G.count g.dom g.birth (I.loc W D) := List.countP_mono_left fun s _ k => decide_eq_true (rw'.sees (of_decide_eq_true k))
    refine a.trans ?_
    rcases use with k | k
    · exact (r.open _ g k).le
    · exact (r.met h k).le
  have life : Sample.bins W.n * quota S Qs rec g ≤ V := by
    unfold quota
    split_ifs at thr ⊢ with k
    · exact thr.ge
    · refine Nat.le_of_mul_le_mul_right (le_trans ?_ thr) (Nat.lt_of_lt_of_le Nat.zero_lt_one S1)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have lm : V ≤ tr (I.file W D₁) I.a I.b R.1.r₁ R.1.c₂ := d.high R hR ht
  obtain ⟨⟨x1, x2⟩, z1, z2⟩ := id hx
  refine hW.dense ⟨I.g, D₁, D, I.a, I.b, R.1.r₁, R.1.c₂⟩ ⟨⟨h1, h2.trans hn⟩, hI.slab, ⟨hI.labels.1.trans lab.1, lab.2.trans hI.labels.2.2⟩, hV.trans lm, ?_⟩ x z x1 hxz z2 (d.loss R hR ht x z hx)
  have e := hG.count_loc (b := R.1) lab h0 h1 h2
  rw [hb] at e
  show Sample.bins W.n * _ ≤ tr (I.file W D₁) I.a I.b R.1.r₁ R.1.c₂
  exact (Nat.mul_le_mul_left _ (e.symm.le.trans cnt)).trans (life.trans lm)

end RangeLIS.Curve.MText
