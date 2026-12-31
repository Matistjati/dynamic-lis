import RangeLIS.Short.SweepCongr

/-!
# Short proof: the cold start of one term of a view

**Paper:** `lem:cold-desk`, in the words of the contract: a term `τ` of a group (`TermView`) that is fresh (`Fresh`: its kept rows are given), with profiles that are read directly.

| words of the text | here |
|---|---|
| "after `≲ 1 + m_*` time", "`≲ 1 + m_* + W`", for all layers of the term | `cold_term`: `L^a' (1 + size + points)` |
| "for all names `i` with `f_i < f`" | the names `i₀ … i₁`; **there can be none** |
| (D2), (D3) | `TermDesk.Good` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Store (Vec)
open DynLIS.CubeOuter (lg)
open Pass (Term)

/-- (b), layer by layer. -/
def coldLayersT (d : ℕ) (t : Term) (i₀ i₁ : ℤ) (rows : List ℤ) (f : Entry) : List LayerView → Steps (List (LayerDesk (Vec × Sw) BelowHalf.Dual.Roots))
  | [] => do tick; return []
  | l :: ls => do
    tick
    let D ← coldLayerT d t i₀ i₁ l.W rows (fun p => return (l.mk' p).2) f l.fst.old l.snd.old
    let r ← coldLayersT d t i₀ i₁ rows f ls
    return D :: r

/-- **The cold start of one term**, for the names `i₀ … i₁` with the profiles `f`. -/
def coldTermT (n : ℕ) (i₀ i₁ : ℤ) (f : Entry) (τ : TermView) : Steps TermDesk := match τ.body with
  | .ord s => do
    let E ← coldOrdT (lg n) τ.box i₀ i₁ τ.rows f s.old
    return ⟨E.embed .site DeskVer.site?, fun _ => blankOld .none', fun _ => blankOld .none', fun _ _ _ _ _ => return (0, 0)⟩
  | .high ls => do
    let D ← coldLayersT (lg n) τ.box i₀ i₁ τ.rows f ls
    return ⟨blankOld .none', fun q => lateOld .none' (do let E ← nthT D q; return E.map fun E => E.one.embed .site DeskVer.site?), fun q => lateOld .none' (do let E ← nthT D q; return E.map fun E => E.two.embed .pivot DeskVer.pivot?),
      fun q e x u v => do
        let E ← nthT D q
        match E with
        | some E => if e then E.hi x u v else E.lo x u v
        | none => return (0, 0)⟩

variable {b : ℕ} {W : Truth} {J : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {τ : TermView}

/-- A layer has at most `n` pivots. -/
theorem layer_small {l : LayerView} {t : Term} {k : ℕ} (g : l.Good W J u D ω κ cφ cρ fin t k) (h0 : 0 ≤ t.X₀) (h1 : t.C₁ ≤ W.n) (hc : t.X₀ ≤ t.C₁) : l.ps.size ≤ W.n := by
  by_contra hn
  have up : ∀ k : ℕ, (k : ℤ) + 1 ≤ l.ps.size → t.X₀ + k + 1 ≤ (l.mk' (k + 1)).2 := fun k => by
    induction k with
    | zero => intro hk; have := (g.inside 1 le_rfl (show (1 : ℤ) ≤ (l.ps.size : ℤ) by push_cast at hk; omega)).1; simp only [Nat.cast_zero, zero_add, add_zero]; omega
    | succ k ih => intro hk; push_cast at hk ⊢; have a := ih (by omega); have b := g.up (k + 1) (k + 1 + 1) (by omega) (by omega) (by show _ ≤ (l.ps.size : ℤ); omega); omega
  have a := up (l.ps.size - 1) (by omega)
  have b := (g.inside l.ps.size (by omega) le_rfl).2
  rw [show ((l.ps.size - 1 : ℕ) : ℤ) = l.ps.size - 1 by omega] at a
  rw [show (l.ps.size : ℤ) - 1 + 1 = l.ps.size by ring] at a
  omega

/-- The kept rows of a fresh term are those of its span, and `points` counts the span. -/
theorem span_ok (hW : W.Ok b) (hJ : J.Ok W) (h : τ.Good W J u D ω κ cφ cρ fin) (hf : Fresh W J u τ) :
    SpanOk W.n (lg W.n) (ptsOf W J u) τ.box τ.rows ∧ (coldSpan (ptsOf W J u) τ.box).length ≤ τ.points := by
  obtain ⟨r1, r2, r3⟩ := place_range hJ
  obtain ⟨⟨x0, x, x1, c0, c1⟩, c⟩ := h.box
  have k := h.kind
  have wide : ((W.n : ℕ) : ℤ) < 2 ^ lg W.n := by
    have : W.n < 2 ^ lg W.n := lt_trans (by omega) (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (W.n + 2))
    exact_mod_cast this
  have k' : τ.box.X₀ ≤ τ.box.C₀ ∧ τ.box.X₁ ≤ τ.box.C₁ := by split_ifs at k <;> omega
  refine ⟨⟨x, c, k'.1, k'.2, by omega, ⟨by omega, Nat.le_succ _⟩, hf.rows.1, fun y => ?_⟩, ?_⟩
  · rw [hf.rows.2 y]
    simp only [Clock.mem_pts]; rfl
  · refine le_trans (le_of_eq ?_) hf.points
    have nd : (coldSpan (ptsOf W J u) τ.box).Nodup := (List.Nodup.of_map _ (pts_ok (I := J) (u := u) hW).2).filter _
    rw [← List.toFinset_card_of_nodup nd]
    congr 1
    ext p
    rw [List.mem_toFinset, span_mem, Finset.mem_filter, Clock.mem_pts]

/-- All layers. -/
theorem cold_layers {d : ℕ} {t : Term} {i₀ i₁ : ℤ} {rows : List ℤ} {f : Entry} {c : ℕ} {P : LayerView → LayerDesk (Vec × Sw) BelowHalf.Dual.Roots → Prop} {m : ℕ} : ∀ ls : List LayerView,
    (∀ l ∈ ls, let K := coldLayerT d t i₀ i₁ l.W rows (fun p => return (l.mk' p).2) f l.fst.old l.snd.old; P l K.val ∧ K.cost ≤ c * (1 + m + l.ps.size)) →
    let r := coldLayersT d t i₀ i₁ rows f ls
    (r.val.length = ls.length ∧ ∀ (q : ℕ) (l : LayerView), ls[q]? = some l → ∃ E, r.val[q]? = some E ∧ P l E) ∧ r.cost ≤ c * (ls.length * (1 + m) + (ls.map fun l => l.ps.size).sum) + ls.length + 1
  | [], _ => ⟨⟨by simp [coldLayersT], fun q l h => by simp at h⟩, by simp [coldLayersT]⟩
  | l :: ls, h => by
    obtain ⟨a1, a2⟩ := h l (by simp)
    obtain ⟨⟨b0, b1⟩, b2⟩ := cold_layers ls fun l' hl => h l' (by simp [hl])
    refine ⟨⟨by simp only [coldLayersT, val_bind, val_pure, List.length_cons, b0], fun q l' hq => ?_⟩, ?_⟩
    · cases q with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq
        exact ⟨_, rfl, a1⟩
      | succ q => exact b1 q l' (by simpa using hq)
    · simp only [coldLayersT, cost_bind, cost_pure, cost_tick, List.length_cons, List.map_cons, List.sum_cons]
      have : c * ((ls.length + 1) * (1 + m) + (l.ps.size + (ls.map fun l => l.ps.size).sum)) = c * (1 + m + l.ps.size) + c * (ls.length * (1 + m) + (ls.map fun l => l.ps.size).sum) := by ring
      omega

/-- **lem:cold-desk for a term of a view.**  `a₁` is the exponent of the reads of the view, `a₂` that of the profiles. -/
theorem cold_term (a₁ a₂ : ℕ) : ∃ a', ∀ (b : ℕ) (W : Truth) (J : Place) (u D κ cφ cρ : ℕ) (fin : Prop) (τ : TermView) (i₀ i₁ : ℤ) (F : Mat) (f : Entry), W.Ok b → J.Ok W → τ.Good W J u D (L W.n ^ a₁) κ cφ cρ fin → Fresh W J u τ → i₁ - i₀ ≤ W.n →
    Profiles i₀ i₁ τ.box.X₀ τ.box.X₁ (Om W.n) F → f.Reads (full i₀ i₁ τ.box.X₀ τ.box.X₁) F (L W.n ^ a₂) →
    let r := coldTermT W.n i₀ i₁ f τ
    r.val.Good W J u i₀ i₁ F (L W.n ^ a') τ ∧ r.cost ≤ L W.n ^ a' * (1 + τ.size + τ.points) := by
  obtain ⟨a, ha⟩ : ∃ a, a = a₁ + a₂ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := lem_cold_desk a
  refine ⟨e + a + 3, fun b W J u D κ cφ cρ fin τ i₀ i₁ F f hW hJ h hf hi hF hr' => ?_⟩
  have up₁ : L W.n ^ a₁ ≤ L W.n ^ a := pow_mono _ (by omega)
  have hr : f.Reads (full i₀ i₁ τ.box.X₀ τ.box.X₁) F (L W.n ^ a) := hr'.mono (pow_mono _ (by omega))
  obtain ⟨hS, hm⟩ := span_ok hW hJ h hf
  obtain ⟨z1, z2⟩ := pts_ok (I := J) (u := u) hW
  obtain ⟨r1, r2, r3⟩ := place_range hJ
  have hΩ : 1 ≤ Om W.n := by have := Om_wide W.n; omega
  have L6 := Text.six_le W.n
  obtain ⟨k1, k2⟩ := he W.n (lg W.n) (ptsOf W J u) J.a J.b (Om W.n) τ.box i₀ i₁ τ.rows F f z1 z2 r1 hΩ hS hi hF hr
  have ea : 1 ≤ L W.n ^ a := Text.one_le_pow _ _
  have ee : 1 ≤ L W.n ^ e := Text.one_le_pow _ _
  have eL : L W.n ^ (e + a + 3) = L W.n ^ e * L W.n ^ a * (L W.n * L W.n * L W.n) := by ring
  have L3 : 36 * 6 ≤ L W.n * L W.n * L W.n := Nat.mul_le_mul (Nat.mul_le_mul L6 L6) L6
  have top : 4 * (L W.n ^ e * L W.n ^ a) ≤ L W.n ^ (e + a + 3) := by rw [eL, mul_comm 4]; exact Nat.mul_le_mul_left _ (by omega)
  have p1 : L W.n ^ e ≤ L W.n ^ e * L W.n ^ a := Nat.le_mul_of_pos_right _ ea
  have p2 : L W.n ^ a ≤ L W.n ^ e * L W.n ^ a := Nat.le_mul_of_pos_left _ ee
  have hs := h.size.1
  intro r
  cases eb : τ.body with
  | ord s =>
    obtain ⟨⟨I, g⟩, c⟩ := k1 s.old ((h.ord s eb).old.mono up₁)
    have er : r = (do let E ← coldOrdT (lg W.n) τ.box i₀ i₁ τ.rows f s.old
                      return ⟨E.embed .site DeskVer.site?, fun _ => blankOld .none', fun _ => blankOld .none', fun _ _ _ _ _ => return (0, 0)⟩) := by simp only [r, coldTermT, eb]
    rw [er]
    simp only [val_bind, val_pure, cost_bind, cost_pure, add_zero]
    constructor
    · unfold TermDesk.Good; simp only [eb]
      exact ⟨_, (old_embed (e := DeskVer.site) (p := DeskVer.site?) (fun _ => rfl) g).mono (by omega)⟩
    · refine c.trans (Nat.mul_le_mul (by omega) (by omega))
  | high ls =>
    obtain ⟨-, l1, l2', good, -, -⟩ := h.high ls eb
    have l2 := l2'.trans up₁
    obtain ⟨⟨x0, x, x1, c0, c1⟩, cc⟩ := h.box
    have hc : τ.box.X₀ ≤ τ.box.C₁ := by have := hS.low; omega
    obtain ⟨⟨m0, m1⟩, m2⟩ := cold_layers (d := lg W.n) (t := τ.box) (i₀ := i₀) (i₁ := i₁) (rows := τ.rows) (f := f) (c := L W.n ^ e) (m := (coldSpan (ptsOf W J u) τ.box).length)
      (P := fun l E => ∃ I₁ I₂, E.Good τ.box l.W i₀ i₁ F (l.at_ W J u).fl (l.at_ W J u).sl I₁ I₂ (L W.n ^ e)) ls fun l hl => by
        have g := good l hl
        exact k2 l.ps.size l.mk' _ l.fst.old l.snd.old (layer_small g (by omega) (by omega) hc) g.marks (fun p p1 p2 => by have := g.inside p p1 p2; omega) (fun p _ _ => ⟨rfl, Nat.zero_le _⟩) (g.fst.old.mono up₁) (g.snd.old.mono up₁)
    have er : r = (do let D ← coldLayersT (lg W.n) τ.box i₀ i₁ τ.rows f ls
                      return ⟨blankOld .none', fun q => lateOld .none' (do let E ← nthT D q; return E.map fun E => E.one.embed .site DeskVer.site?), fun q => lateOld .none' (do let E ← nthT D q; return E.map fun E => E.two.embed .pivot DeskVer.pivot?),
                        fun q e x u v => do
                          let E ← nthT D q
                          match E with
                          | some E => if e then E.hi x u v else E.lo x u v
                          | none => return (0, 0)⟩) := by simp only [r, coldTermT, eb]
    rw [er]
    simp only [val_bind, val_pure, cost_bind, cost_pure, add_zero]
    constructor
    · unfold TermDesk.Good; simp only [eb]
      intro q l hq _
      obtain ⟨E, e1, I₁, I₂, g⟩ := m1 q l hq
      have hql : q < ls.length := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hq; exact absurd hq (by simp)
      obtain ⟨n1, n2⟩ := nthT_spec (coldLayersT (lg W.n) τ.box i₀ i₁ τ.rows f ls).val q
      rw [e1] at n1
      have n2 : (nthT (coldLayersT (lg W.n) τ.box i₀ i₁ τ.rows f ls).val q).cost ≤ 2 * L W.n ^ a := n2.trans (by rw [m0]; omega)
      have lk : ∀ {υ : Type} (g : LayerDesk (Vec × Sw) BelowHalf.Dual.Roots → υ), (do let E ← nthT (coldLayersT (lg W.n) τ.box i₀ i₁ τ.rows f ls).val q; return E.map g : Steps (Option υ)).val = some (g E) := fun g => by
        rw [val_bind, n1]; rfl
      refine ⟨⟨_, (late_good (c := 2 * L W.n ^ a) (lk _) (by rw [cost_bind, cost_pure]; omega) (old_embed (e := DeskVer.site) (p := DeskVer.site?) (fun _ => rfl) g.one)).mono (by omega)⟩,
        ⟨_, (late_good (c := 2 * L W.n ^ a) (lk _) (by rw [cost_bind, cost_pure]; omega) (old_embed (e := DeskVer.pivot) (p := DeskVer.pivot?) (fun _ => rfl) g.two)).mono (by omega)⟩, fun x hx => ?_⟩
      constructor <;> intro p p' h1 h2 h3
      · have := g.lo x hx p p' h1 h2 h3
        simp only [val_bind, cost_bind, n1]
        exact ⟨this.1, by have := this.2; simp only [Bool.false_eq_true, if_false]; omega⟩
      · have := g.hi x hx p p' h1 h2 h3
        simp only [val_bind, cost_bind, n1]
        exact ⟨this.1, by have := this.2; simp only [if_true]; omega⟩
    · have hcount : 1 + (ls.map fun l => l.ps.size).sum ≤ τ.size := by have := hs; unfold TermView.count at this; rw [eb] at this; exact this
      refine m2.trans ?_
      set m := (coldSpan (ptsOf W J u) τ.box).length
      set s := (ls.map fun l => l.ps.size).sum
      have q1 : ls.length * (1 + m) + s ≤ L W.n ^ a * (1 + τ.size + τ.points) := by
        have a1 := Nat.mul_le_mul_right (1 + m) l2
        have a2 : s ≤ L W.n ^ a * s := Nat.le_mul_of_pos_left _ ea
        calc _ ≤ L W.n ^ a * (1 + m) + L W.n ^ a * s := by omega
          _ = L W.n ^ a * (1 + m + s) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      have q2 := Nat.mul_le_mul_left (L W.n ^ e) q1
      have q3 : ls.length + 1 ≤ 2 * (L W.n ^ e * L W.n ^ a) := by omega
      have q4 := Nat.mul_le_mul_right (1 + τ.size + τ.points) top
      have q5 : L W.n ^ e * L W.n ^ a ≤ L W.n ^ e * L W.n ^ a * (1 + τ.size + τ.points) := Nat.le_mul_of_pos_right _ (by omega)
      have q6 : L W.n ^ e * (L W.n ^ a * (1 + τ.size + τ.points)) = L W.n ^ e * L W.n ^ a * (1 + τ.size + τ.points) := by ring
      have q7 : 4 * (L W.n ^ e * L W.n ^ a) * (1 + τ.size + τ.points) = 4 * (L W.n ^ e * L W.n ^ a * (1 + τ.size + τ.points)) := by ring
      omega

end RangeLIS.Short
