import RangeLIS.Curve.KFromCell

/-!
# `HighFrom` and `LowFrom`: the parts of the step about the large cells

**Paper:** `lem:high-step`, `lem:low-step`.

`cells_from`: the common part, for a contract `CellOk` of one kind (`high`) with the children `X`.
* the claims: the contract at the present date `D`, with the constant `K'` itself;
* `paid`: the contract at the date of the last command, with a smaller constant `K₀`, for `≤ K₁` cells; every prefix of the life, also the one that ends with the closing event;
* `ended`: the contract at the end of the life; the events are paid by the `p` records, since `S ·` events `≤ p` (`Living.quota`), and `p` by the records at the closing date (`Ruled.grow`).

`high_from`, `low_from`: the two statements of `CState.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {B : ℕ} {T : Tools}

/-- **The large cells of one kind.** -/
theorem cells_from {high : Bool} {mine : Stage → Option (ℕ × ℕ)} {goal : Num → ℕ → Truth → Place → Meaning → Gen → Term → Plot → Maker → ℕ → ℕ → Bool → Prop} {life : Maker → Truth → Place → Plot → ℕ → Bool → ℕ}
    (hO : CellOk B high mine goal life) (hL : LivesPart B T) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K₁ K' : ℕ) (A A' X : Maker) (Z : Spec A) (Z' : Spec A') (ZX : Spec X) (W : Truth) (r : Script (composeMake T B st.N A A')),
      Big B b p st κ₀ K₁ K' → K ≤ K₁ → (∀ k, mine st = some k → Holds B p (p.num k.2) k κ₀ K X ZX) → Setting B p st κ₀ ((sense T B).of st.N Z Z') W r → Frame (sense T B) st.N K₁ Z Z' W r →
      (∀ q v shut, (if high then ((T.high A).at W r.I q v shut).cost else ((T.low A').at W r.I q v shut).cost) = life X W r.I q v shut) →
      let M := meaning W r
      (∀ k D, r.Upto k D → ∀ s ≤ r.I.loc W D, ∀ g ∈ M.G.V s, ¬ g.dom.Small → ∀ C ∈ g.terms, (GroupSt.terms (r.play W.seed k)).high C = high →
        ∃ c v shut, c.1 = high ∧ CellIs W r k D g C c v shut ∧ goal st.N K' W r.I M g C c.2 X D v shut) ∧
      (∀ k D, r.Upto k D → ∀ g ∈ M.G.made (r.I.loc W D), ¬ g.dom.Small →
        (billOf W r).paid k g high ≤ K' * (st.N.S + held (M.recs g.birth) g.dom) + K' * st.N.S * M.G.count g.dom g.birth (M.G.last g (r.I.loc W D))) ∧
      (∀ g v, M.G.Ends g v → ¬ g.dom.Small → (billOf W r).ended g high ≤ K' * (st.N.S + held (M.recs v) g.dom)) ∧
      ∀ s, ∀ g ∈ M.G.V s, ¬ g.dom.Small → ∀ C ∈ g.terms, M.low C = !high →
        M.PC C = (if high then highPC st.N (held (M.recs g.birth) g.dom) else lowPC st.N (held (M.recs g.birth) g.dom)) ∧ M.AC C = if high then highAC st.N (held (M.recs g.birth) g.dom) else lowAC st.N (held (M.recs g.birth) g.dom) := by
  obtain ⟨b₁, hO⟩ := hO
  obtain ⟨b₂, hL⟩ := hL
  refine ⟨b₁ + b₂ + 4, fun p st κ₀ K K₁ K' A A' X Z Z' ZX W r hb hK hk hr hF hlife => ?_⟩
  have L : Lived W r := hL p st κ₀ K₁ K' A A' Z Z' W r (hb.split (by omega : b₂ + 4 ≤ _)).choose_spec.2.1 hr trivial
  obtain ⟨K₀, hb₀, hb', num, K1⟩ := hb.split (by omega : b₁ + 4 ≤ _)
  classical
  have rt : Script.Right (A := composeMake T B st.N A A') r ((sense T B).of st.N Z Z') W p.S κ₀ := hr.right
  have G : (meaning W r).G.Good K₁ := hF.good
  have Sh : Shows W r.I (meaning W r).G r.now := hF.shows
  obtain ⟨Qs, Ru, -, -⟩ := hF.ruled
  -- the contract for one cell
  have use : ∀ {K₂ : ℕ}, Big B b₁ p st κ₀ K₁ K₂ → ∀ {k D : ℕ}, r.Upto k D → ∀ {g : Gen} {C : Term} {c : Bool × Plot} {v : ℕ} {shut : Bool}, ¬ g.dom.Small → CellIs W r k D g C c v shut → c.1 = high →
      goal st.N K₂ W r.I (meaning W r) g C c.2 X D v shut ∧ life X W r.I c.2 v false ≤ dueT st.N K₂ W r.I c.2 v ∧
        (shut = true → life X W r.I c.2 v true ≤ dueT st.N K₂ W r.I c.2 v + K₂ * (st.N.S + held ((meaning W r).recs (r.I.loc W v)) g.dom)) := fun {K₂} hb₂ {k D} hu {g C c v shut} hS h e => by
    obtain ⟨a1, a2, a3⟩ := hO p st κ₀ K K₁ K₂ X ZX W r.I (meaning W r) g C c.2 D v shut hb₂ hK hk hr.truth.1 hr.truth.2 (rank_at hr.rank hu.le.2.1 hu.le.2.2) h.living hS h.dom (e ▸ h.facts) (e ▸ h.PC) (e ▸ h.AC)
    exact ⟨a1, a2, fun q => (a3 q).trans (Nat.add_le_add_right a2 _)⟩
  refine ⟨fun k D hu s hs g hg hS C hC hh => ?_, fun k D hu g hg hS => ?_, fun g v he hS => ?_, fun s g hg hS C hC hl => ?_⟩
  · obtain ⟨P, u, v, shut, -, -, -, a⟩ := L.cells rt hu hs hg hS
    obtain ⟨c, -, h⟩ := a C hC
    have e : c.1 = high := by rw [← hh]; exact (cell_hi h.cell).symm
    exact ⟨c, v, shut, e, h, (use hb' hu hS h e).1⟩
  · obtain ⟨hu', le, el⟩ := upto_date rt hu
    obtain ⟨s, hs, hg⟩ := Finset.mem_biUnion.1 hg
    have hs : s ≤ r.I.loc W (dateOf r k) := by have := Finset.mem_range.1 hs; rw [el]; omega
    have hg := List.mem_toFinset.1 hg
    obtain ⟨P, u, v, shut, h, len, a, -⟩ := L.cells rt hu' hs hg hS
    have cl := (hF.few s g hg hS).1
    have ev : r.I.until_ W (meaning W r).G g (dateOf r k) = v := h.living.until_
    show 4 * lifeCost W r g high (r.I.until_ W (meaning W r).G g (dateOf r k)) false ≤ _
    rw [ev, ← el]
    refine le_trans (Nat.mul_le_mul_left 4 (lifeCost_le h hS (X := K₀ * (st.N.S + held ((meaning W r).recs g.birth) g.dom) + K₀ * st.N.S * (meaning W r).G.count g.dom g.birth ((meaning W r).G.last g (r.I.loc W (dateOf r k)))) fun c hc e => ?_))
      (dues_num num (len.trans_le cl))
    obtain ⟨C, hC, x⟩ := a c hc
    rw [hlife]
    refine (use hb₀ hu' hS x e).2.1.trans ?_
    unfold dueT
    rw [x.living.recs.1]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (x.living.count_le Sh G hu'.le.2.1 hu'.le.2.2 hs hg)) _
  · have hu := upto_all rt
    have h0 := rt.span.1
    have hv : v ≤ r.I.loc W r.now := by
      by_contra q
      obtain ⟨a, rfl, a1, a2⟩ := he
      rw [(Sh.stopped a (by omega)).1] at a1
      exact a2 (by rw [(Sh.stopped (a + 1) (by omega)).1]; exact a1)
    obtain ⟨lv, out⟩ := ends_date G h0 he hv
    obtain ⟨a, ea, hg, -⟩ := id he
    obtain ⟨P, u, w, shut, h, len, cs, -⟩ := L.cells rt hu (show a ≤ r.I.loc W r.now by omega) hg hS
    have cl := (hF.few a g hg hS).1
    have ew : r.I.until_ W (meaning W r).G g r.now = w := h.living.until_
    have hsh : shut = true := by
      cases shut with
      | true => rfl
      | false => exact absurd (h.living.shut).1 out
    rw [ew] at lv
    refine (Nat.mul_le_mul_left 4 (Nat.sub_le _ _)).trans ?_
    show 4 * lifeCost W r g high (r.I.until_ W (meaning W r).G g r.now) true ≤ _
    rw [ew]
    have grow : held ((meaning W r).recs g.birth) g.dom ≤ held ((meaning W r).recs v) g.dom := (held_grow Ru g.dom (G.ends_birth he).le).1
    refine le_trans (Nat.mul_le_mul_left 4 (lifeCost_le h hS (X := K₀ * (st.N.S + held ((meaning W r).recs g.birth) g.dom) + K₀ * held ((meaning W r).recs g.birth) g.dom + K₀ * (st.N.S + held ((meaning W r).recs v) g.dom)) fun c hc e => ?_)) ?_
    · obtain ⟨C, hC, x⟩ := cs c hc
      rw [hlife]
      refine ((use hb₀ hu hS x e).2.2 hsh).trans ?_
      unfold dueT
      have q := x.living.quota
      rw [if_neg hS] at q
      have q1 : st.N.S * (r.I.sub c.2.dom c.2.D).loc W w ≤ c.2.p := (Nat.mul_comm _ _).trans_le q.2
      rw [x.living.recs.1] at q1
      rw [x.living.recs.1, lv, Nat.mul_assoc K₀ st.N.S]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ q1) _) _
    · -- `p ≤ h` records
      calc 4 * ((plotsOf T ⟨st.N, W.seed, bits W.n, r.I⟩ P u).length * (K₀ * (st.N.S + held ((meaning W r).recs g.birth) g.dom) + K₀ * held ((meaning W r).recs g.birth) g.dom + K₀ * (st.N.S + held ((meaning W r).recs v) g.dom)))
          ≤ 4 * (K₁ * (K₀ * (st.N.S + held ((meaning W r).recs v) g.dom) + K₀ * (st.N.S + held ((meaning W r).recs v) g.dom) + K₀ * (st.N.S + held ((meaning W r).recs v) g.dom))) := by
            gcongr
            · exact len.trans_le cl
            · exact grow.trans (Nat.le_add_left _ _)
        _ = 12 * (K₁ * K₀) * (st.N.S + held ((meaning W r).recs v) g.dom) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · -- the rows of the table, in the last state
    have hu := upto_all rt
    obtain ⟨a, ha, hg'⟩ : ∃ a ≤ r.I.loc W r.now, g ∈ (meaning W r).G.V a := by
      rcases le_total s (r.I.loc W r.now) with q | q
      · exact ⟨s, q, hg⟩
      · exact ⟨_, le_rfl, by rw [← (Sh.stopped s q).1]; exact hg⟩
    obtain ⟨P, u, v, shut, -, -, -, x⟩ := L.cells rt hu ha hg' hS
    obtain ⟨c, -, h⟩ := x C hC
    have e : c.1 = high := by have := h.low.symm.trans hl; simpa using this
    rw [← h.living.recs.1, h.PC, h.AC, e]; exact ⟨rfl, rfl⟩

/-- A row of the table of D1, from its definition with a division. -/
theorem row_le {K' a p m : ℕ} (hK : 1 ≤ K') : a * p / m * m ≤ K' * a * p :=
  (Nat.div_mul_le_self _ _).trans (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hK)

/-- **D4 in the group.** -/
theorem high_from (B : ℕ) (T : Tools) : HighFrom B T := by
  intro hL hO
  obtain ⟨b, H⟩ := cells_from hO hL
  refine ⟨b + 4, fun p st κ₀ K K₁ K' A A' Z Z' W r hb hK kids hr hF => ?_⟩
  obtain ⟨-, -, hb', -, K1⟩ := hb.split le_rfl
  obtain ⟨h1, h2, h3, h4⟩ := H p st κ₀ K K₁ K' A A' A Z Z' Z W r hb' hK kids.high hr hF fun _ _ _ => rfl
  refine ⟨⟨fun k D hu s hs g hg C hC hk => ?_, ?_, ?_, ?_⟩, fun s g hg hS C hC hl => ?_⟩
  · have hh : (GroupSt.terms (r.play W.seed k)).high C = true := hk.2
    obtain ⟨c, v, shut, e, h, a⟩ := h1 k D hu s hs g hg hk.1 C hC hh
    refine (if_pos hh).mpr ?_
    have hc := h.cell
    rw [if_pos e] at hc
    exact HighTerm.alike (kit_high hc h.size (bits W.n)).2 a.1
  · intro M k D hu g hg b' hk
    obtain ⟨hS, rfl⟩ := hk
    exact h2 k D hu g hg hS
  · intro M g v he b' hk
    obtain ⟨hS, rfl⟩ := hk
    exact h3 g v he hS
  · intro M k D hu s hs g hg C hC hk hh
    exact absurd (hk.2.symm.trans hh) (by simp)
  · obtain ⟨e1, e2⟩ := h4 s g hg hS C hC hl
    refine ⟨?_, ?_⟩
    · exact (congrArg (· * st.N.S ^ 2) e1).trans_le (row_le K1)
    · exact (congrArg (· * st.N.S) e2).trans_le ((Nat.div_mul_le_self _ _).trans (Nat.le_mul_of_pos_left _ K1))

/-- **D5 in the group.** -/
theorem low_from (B : ℕ) (T : Tools) : LowFrom B T := by
  intro hL hO
  obtain ⟨b, H⟩ := cells_from hO hL
  refine ⟨b + 4, fun p st κ₀ K K₁ K' A A' Z Z' W r hb hK kids hr hF => ?_⟩
  obtain ⟨-, -, hb', -, K1⟩ := hb.split le_rfl
  obtain ⟨h1, h2, h3, h4⟩ := H p st κ₀ K K₁ K' A A' A' Z Z' Z' W r hb' hK kids.low hr hF fun _ _ _ => rfl
  -- the claims and the references of one low cell
  have cell : ∀ k D, r.Upto k D → ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, ¬ g.dom.Small → ∀ C ∈ g.terms, (GroupSt.terms (r.play W.seed k)).high C = false →
      FlatTerm K' W r.I (meaning W r) (GroupSt.terms (r.play W.seed k)) D g C ∧ Renews st.N K' W r.I (meaning W r) (GroupSt.terms (r.play W.seed k)) D g C := fun k D hu s hs g hg hS C hC hh => by
    obtain ⟨c, v, shut, e, h, a⟩ := h1 k D hu s hs g hg hS C hC hh
    have hc := h.cell
    rw [if_neg (by rw [e]; exact Bool.false_ne_true)] at hc
    have al := (kit_low hc (n := W.n) (bits W.n)).2
    exact ⟨FlatTerm.alike al a.1.1, Renews.alike al a.1.2⟩
  refine ⟨⟨fun k D hu s hs g hg C hC hk => ?_, ?_, ?_, ?_⟩, fun s g hg hS C hC hl => ?_⟩
  · have hh : (GroupSt.terms (r.play W.seed k)).high C = false := hk.2
    exact (if_neg (fun x => Bool.false_ne_true (hh.symm.trans x))).mpr (cell k D hu s hs g hg hk.1 C hC hh).1
  · intro M k D hu g hg b' hk
    obtain ⟨hS, rfl⟩ := hk
    exact h2 k D hu g hg hS
  · intro M g v he b' hk
    obtain ⟨hS, rfl⟩ := hk
    exact h3 g v he hS
  · intro M k D hu s hs g hg C hC hk hh
    exact (cell k D hu s hs g hg hk.1 C hC hh).2
  · obtain ⟨e1, e2⟩ := h4 s g hg hS C hC hl
    refine ⟨?_, ?_⟩
    · exact (congrArg (· * st.N.S ^ 2) e1).trans_le (row_le K1)
    · exact (congrArg (· * st.N.S) e2).trans_le (row_le K1)

end RangeLIS.Curve.Ind.Comp
