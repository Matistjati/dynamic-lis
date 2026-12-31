import RangeLIS.PaperText.ELiveTime
import RangeLIS.PaperText.ESharedMain
import RangeLIS.BelowHalf.LiveUse
import RangeLIS.BelowHalf.SelColdMain

/-!
# `E*.lean`, part 34: `lem:live`, the start: the initial functions from the shared selector of `lem:shared`

"for the initial weights and scores the best rows in any interval of rows can be found in `Õ(1)` time (`lem:shared`)". `lem_live` asks for readers `B` of the initial `g`, slack and witness.
Here they are made from the tree of `lem_shared`, as in the paragraph "Start".
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Meet (Shape Sits)
open RangeLIS.BelowHalf.Sel (Src Seed)
open DynLIS.CubeOuter (lg Price)

variable {F : Frame} {σ : ℤ → ℤ → ℤ} {K : ℤ} {l : ℤ → ℤ} {ω : ℤ → ℤ → ℤ}

theorem reads_mono {C : RangeLIS.BelowHalf.Store.Cold} {κ κ' : ℕ} {lo hi : ℤ} {f : ℤ → ℤ} (h : C.Reads κ lo hi f) (hk : κ ≤ κ') : C.Reads κ' lo hi f :=
  ⟨h.val, fun i a b => (h.cost i a b).trans hk, fun i j a b c => (h.least_cost i j a b c).trans hk⟩

/-! ### The rows of one input -/

/-- **The frame of an input that begins at the row `l`** (a section of an earlier version of the text, "For one input"): "For each term input `i` uses only the starts `s ≥ l_i`. Let `s_∘` be the first start of the term that it uses. …
We omit … columns before the first remaining row". So `s_∘ = max l r₀`, the rows are `s_∘ … r₁`, and the columns begin with the first one at which row `s_∘` is feasible. -/
def rowsFrom (F : Frame) (l : ℤ) : Frame := sub F (max l F.r₀) F.r₁ (max (F.a (max l F.r₀)) F.c₀) F.c₁

/-- the patches and their ends can be restricted to it: `Frame.ByPatch.sub`, `RowEnds.clip`, `ColEnds.clip` -/
theorem rowsFrom_inside (F : Frame) (l : ℤ) : Inside F (max l F.r₀) F.r₁ (max (F.a (max l F.r₀)) F.c₀) F.c₁ := ⟨⟨le_max_right _ _, le_rfl⟩, le_max_right _ _, le_rfl⟩

/-- **"then every row has a feasible column and every column a feasible row, as `lem:live` demands"** -/
theorem rowsFrom_full (hF : F.Mono) (hfull : F.Full) (hr : F.r₀ ≤ F.r₁) {l : ℤ} (hl : l ≤ F.r₁) : (rowsFrom F l).Mono ∧ (rowsFrom F l).Full ∧ (rowsFrom F l).r₀ ≤ (rowsFrom F l).r₁ := by
  have R : ∀ s, (rowsFrom F l).Row s → F.Row s := fun s h => (rowsFrom_inside F l).row h
  refine ⟨hF.sub (rowsFrom_inside F l), ⟨fun s hs => ?_, fun z hz => ?_⟩, max_le hl hr⟩
  · obtain ⟨z, hz⟩ := hfull.1 s (R s hs)
    have r0 : F.Row (max l F.r₀) := ⟨le_max_right _ _, max_le hl hr⟩
    have := hF _ s r0 (R s hs) hs.1
    exact ⟨z, hs, ⟨max_le (this.trans hz.2.2) hz.2.1.1, hz.2.1.2⟩, hz.2.2⟩
  · exact ⟨max l F.r₀, ⟨le_rfl, max_le hl hr⟩, hz, (le_max_left _ _).trans hz.1⟩

/-- an input to which all rows belong has the whole frame -/
theorem rowsFrom_all (hF : F.Mono) (hfull : F.Full) (hr : F.r₀ ≤ F.r₁) (hc : F.c₀ ≤ F.c₁) {l : ℤ} (hl : l ≤ F.r₀) : rowsFrom F l = F := by
  obtain ⟨s, hs⟩ := hfull.2 F.c₀ ⟨le_rfl, hc⟩
  have := hF F.r₀ s ⟨le_rfl, hr⟩ hs.1 hs.1.1
  have := hs.2.2
  unfold rowsFrom sub
  rw [max_eq_right hl, max_eq_right (by omega)]

/-- only the rows of a shape matter for the first feasible columns -/
theorem good_congr {B : Dual.Base} {κ : ℕ} {S S' : Shape} {M : ℤ → ℤ → ℤ} {b G g u : ℤ → ℤ} (h : B.Good κ S M b G g u) (h1 : S'.lo = S.lo) (h2 : S'.hi = S.hi) (h3 : S'.stop = S.stop)
    (h4 : ∀ z, S.Row z → S'.adm z = S.adm z) : B.Good κ S' M b G g u := by
  have row : ∀ z, S'.Row z ↔ S.Row z := fun z => by unfold Shape.Row; rw [h1, h2]
  have feas : ∀ z x, S'.Feas z x ↔ S.Feas z x := fun z x => by
    unfold Shape.Feas; rw [row, h3]; exact and_congr_right fun r => by rw [h4 z r]
  have hlo : S.lo = B.lo := by rw [h.shape]; rfl
  have hhi : S.hi = B.hi + 1 := by rw [h.shape]; rfl
  have hst : S.stop = B.x1 + 1 := by rw [h.shape]; rfl
  have r0 : S.Row S.lo := ⟨le_rfl, by have := h.some; omega⟩
  have a0 : S'.adm S'.lo = S.adm S.lo := by rw [h1, h4 _ r0]
  have col : ∀ x, S'.Col x ↔ S.Col x := fun x => by unfold Shape.Col; rw [a0, h3]
  have sits : ∀ z x, Sits S' M G z x ↔ Sits S M G z x := fun z x => by simp only [Sits, feas]
  exact { shape := by
            obtain ⟨p, q, r, s⟩ := S'
            simp only at h1 h2 h3
            unfold Dual.Base.shape; rw [h1, h2, h3, hlo, hhi, hst]
          some := h.some
          begins := by rw [h.begins, ← hlo, h4 _ r0]
          good := ⟨fun s t hs ht l => by rw [h4 _ ((row s).1 hs), h4 _ ((row t).1 ht)]; exact h.good.mono s t ((row s).1 hs) ((row t).1 ht) l,
            fun z hz => by rw [h4 _ ((row z).1 hz), h3]; exact h.good.full z ((row z).1 hz)⟩
          adm := fun z hz => by rw [h4 _ ((row z).1 hz)]; exact h.adm z ((row z).1 hz)
          rising := fun s t j k hs hst' ht hjk hk => h.rising s t j k ((row s).1 hs) hst' ((feas t j).1 ht) hjk (by rw [← h3]; exact hk)
          top := ⟨fun z x hz => h.top.le z x ((feas z x).1 hz), fun x hx => by
            obtain ⟨z, a, b⟩ := h.top.hit x ((col x).1 hx); exact ⟨z, (feas z x).2 a, b⟩⟩
          coldB := h.coldB
          coldG := h.coldG
          coldU := h.coldU
          coldZ := h.coldZ
          gap := fun z x hs => h.gap z x ((sits z x).1 hs)
          sit := fun z hz => (sits z _).2 (h.sit z ((row z).1 hz))
          up := fun s t hs ht l => h.up s t ((row s).1 hs) ((row t).1 ht) l }

/-- **The start of a live maximum** for the input `i` of a shared selector (a section of an earlier version of the text, "Start": "all initial values are computed when they are needed, from the initial weights and scores"; a section of an earlier version of the text,
"For one input"). There is one tree `T`, built once for all inputs. Input `i` begins at any row `l i`. If `l i` is behind the last row, "the term is ignored" (`none`). Otherwise it is set up in `Õ(1)` steps, and
`B` has the readers that `lem_live` asks for, `Õ(1)` steps each, for the frame `rowsFrom F (l i)`. The weights are `ω_i(s) - d` for any number `d`; the text takes `d = ω_i(s_∘)`.
Difference: none. For `l i ≤ r₀` the frame is `F` (`rowsFrom_all`). -/
theorem _root_.RangeLIS.PaperText.lem_live_base : ∃ C e : ℕ, ∀ (n κ : ℕ) (F : Frame) (σ : ℤ → ℤ → ℤ) (K : ℤ) (l : ℤ → ℤ) (ω : ℤ → ℤ → ℤ) (R : Src), F.Mono → F.Full → F.Crossing σ → Inputs F K l ω → Reads R κ F σ K l ω →
    F.r₀ ≤ F.r₁ → K ≤ n → F.r₁ - F.r₀ ≤ n → F.c₁ - F.c₀ ≤ n → let T := (RangeLIS.BelowHalf.Sel.Tree.build R (selFrame F K) (allRows F)).val
      ∀ (i d : ℤ), 1 ≤ i → i ≤ K → let r := Seed.make R (selFrame F K) i d
        let F' := rowsFrom F (l i)
        r.cost ≤ C * lg n ^ e * (κ + 1) ∧ (F.r₁ < l i → r.val = none) ∧ (l i ≤ F.r₁ → ∃ s, r.val = some s ∧ let B := Dual.base s R (selFrame F K) T F'.c₀
          (∃ G g u, B.Good (C * lg n ^ e * (κ + 1)) (shapeOf F') σ (fun s => ω i s - d) G g u) ∧ B.hi - B.lo ≤ n ∧ B.x1 - B.x0 ≤ n) := by
  obtain ⟨P, hP⟩ := RangeLIS.BelowHalf.Sel.selGood
  obtain ⟨Q, hQ⟩ := RangeLIS.BelowHalf.Sel.coldGood
  refine ⟨Q.c * (P.c + 1 + 1) + (P.c + 1), P.e + Q.e, fun n κ F σ K l ω R hF hfull hσ hI hR hr h1 h2 h3 => ?_⟩
  have L1 : 1 ≤ lg n := Nat.le_add_left _ _
  have L2 : 1 ≤ lg n ^ P.e := Nat.pow_pos L1
  have price : ∀ k, k ≤ (P.c + 1) * lg n ^ P.e * (κ + 1) → Q.unit n k ≤ Q.c * (P.c + 1 + 1) * lg n ^ (P.e + Q.e) * (κ + 1) := fun k hk => by
    have a : 1 ≤ lg n ^ P.e * (κ + 1) := Nat.mul_pos L2 (Nat.succ_pos κ)
    calc Q.unit n k = Q.c * lg n ^ Q.e * (k + 1) := rfl
      _ ≤ Q.c * lg n ^ Q.e * ((P.c + 1) * lg n ^ P.e * (κ + 1) + lg n ^ P.e * (κ + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [pow_add]; ring
  have own : κ ≤ (P.c + 1) * lg n ^ P.e * (κ + 1) := by
    calc κ ≤ 1 * (κ + 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos _) L2)
  have up : Q.c * (P.c + 1 + 1) * lg n ^ (P.e + Q.e) * (κ + 1) ≤ (Q.c * (P.c + 1 + 1) + (P.c + 1)) * lg n ^ (P.e + Q.e) * (κ + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have own' : κ ≤ (Q.c * (P.c + 1 + 1) + (P.c + 1)) * lg n ^ (P.e + Q.e) * (κ + 1) := by
    calc κ ≤ 1 * (κ + 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (Nat.pow_pos L1))
  have fits : RangeLIS.BelowHalf.Sel.Fits (selFrame F K) (adm F) n := ⟨by unfold selFrame; dsimp only; omega, hr, h2, by unfold selFrame adm; dsimp only; omega⟩
  have reads : R.Reads κ (selFrame F K) (matW F K l ω) (matS F σ) l (adm F) :=
    ⟨fun i s h => hR.w i s h.1.1 h.1.2 h.2.1 h.2.2, fun s z h => hR.s s z h, fun i a b => hR.l i a b, fun s a b => hR.a s ⟨a, b⟩⟩
  obtain ⟨-, right⟩ := hP n κ (selFrame F K) R (matW F K l ω) (matS F σ) l (adm F) (allRows F) (osc F σ) (family hF hσ hI) fits reads runs_all osc_ok
  intro T i d i1 i2 r F'
  -- one bound for reading a score and for asking the tree
  set k := max κ (P.unit n κ)
  have hk : k ≤ (P.c + 1) * lg n ^ P.e * (κ + 1) := max_le own (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have right' : RangeLIS.BelowHalf.Sel.Right R (selFrame F K) T (matW F K l ω) (matS F σ) k := fun i x a b b1 b2 b3 => by
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := right i x a b b1 b2 b3
    exact ⟨⟨c1, c2.trans (le_max_right _ _)⟩, c3, c4.trans (le_max_right _ _)⟩
  obtain ⟨cost, res⟩ := hQ n κ k (selFrame F K) R T (matW F K l ω) (matS F σ) l (adm F) i d (family hF hσ hI) fits reads (le_max_left _ _) right' i1 i2
  change r.cost ≤ _ at cost
  refine ⟨cost.trans ((price κ own).trans up), fun out => ?_, fun hl => ?_⟩
  · change match r.val with
      | none => _
      | some s => _ at res
    cases e : r.val with
    | none => rfl
    | some s =>
      rw [e] at res
      have b := ((res.1 s.lo).2 ⟨le_rfl, RangeLIS.BelowHalf.Dual.make_some e⟩).1
      have b1 : s.lo ≤ F.r₁ := b.2.1.2
      have b2 : l i ≤ s.lo := b.2.2
      omega
  have rows : ∀ s, F.Row s → l i ≤ s → (matW F K l ω).ok i s ∧ ∃ x, (matS F σ).ok s x := fun s hs hl => ⟨⟨⟨i1, i2⟩, hs, hl⟩, hfull.1 s hs⟩
  change match r.val with
    | none => _
    | some s => _ at res
  cases e : r.val with
  | none =>
    rw [e] at res
    obtain ⟨a, x, b⟩ := rows F.r₁ ⟨hr, le_rfl⟩ hl
    exact absurd ⟨a, b⟩ (res F.r₁ x)
  | some s =>
    rw [e] at res
    obtain ⟨range, G, g, u, good⟩ := res
    have some' := RangeLIS.BelowHalf.Dual.make_some e
    have lo : s.lo = max (l i) F.r₀ := by
      have a := (range (max (l i) F.r₀)).1 (rows _ ⟨le_max_right _ _, max_le hl hr⟩ (le_max_left _ _))
      have b := ((range s.lo).2 ⟨le_rfl, some'⟩).1.2
      have b1 : F.r₀ ≤ s.lo := b.1.1
      have b2 : l i ≤ s.lo := b.2
      omega
    have hi : s.hi = F.r₁ := by
      have a := (range F.r₁).1 (rows _ ⟨hr, le_rfl⟩ hl)
      have b := ((range s.hi).2 ⟨some', le_rfl⟩).1.2.1.2
      omega
    refine ⟨s, rfl, ⟨G, g, u, ?_⟩, ?_, ?_⟩
    · have q := (price k hk).trans up
      have B := RangeLIS.BelowHalf.Dual.base_good (κ := max κ (Q.unit n k)) { good with
        coldB := reads_mono good.coldB (le_max_right _ _)
        coldG := reads_mono good.coldG (le_max_right _ _)
        ext := fun x a b => ⟨(good.ext x a b).1.trans (le_max_right _ _), (good.ext x a b).2⟩
        coldGap := ⟨reads_mono good.coldGap.1 (le_max_right _ _), good.coldGap.2⟩
        coldU := reads_mono good.coldU (le_max_right _ _) } some' fun z z1 z2 => by
          have := hR.a z ⟨by omega, by omega⟩
          exact ⟨this.1, this.2.trans (le_max_left _ _)⟩
      have m := max_le own' q
      have c0 : F'.c₀ = adm F s.lo := by rw [lo]; rfl
      rw [← c0] at B
      refine good_congr (S := s.shape (selFrame F K) (adm F)) { B with
        adm := fun z hz => ⟨(B.adm z hz).1, (B.adm z hz).2.trans m⟩
        coldB := reads_mono B.coldB m
        coldG := reads_mono B.coldG m
        coldU := reads_mono B.coldU m
        coldZ := ⟨reads_mono B.coldZ.1 m, B.coldZ.2⟩ } ?_ ?_ ?_ ?_
      · change max (l i) F.r₀ = s.lo; exact lo.symm
      · change F.r₁ + 1 = s.hi + 1; rw [hi]
      · rfl
      · intro z hz
        have hz1 : s.lo ≤ z := hz.1
        have hz2 : z < s.hi + 1 := hz.2
        have mo := hF s.lo z ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hz1
        change max (F.a z) F'.c₀ = max (F.a z) F.c₀
        rw [c0]; unfold adm; omega
    · change s.hi - s.lo ≤ n; omega
    · change F.c₁ - F'.c₀ ≤ n
      have : F.c₀ ≤ F'.c₀ := le_max_right _ _
      omega

end E
end RangeLIS.PaperText
