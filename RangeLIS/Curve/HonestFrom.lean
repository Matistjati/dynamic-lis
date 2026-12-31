import RangeLIS.Curve.HonestPart
import RangeLIS.Curve.CInvM

/-!
# D6: the facts about the logs, from their contract

**Paper:** `lem:setup`.

`log_part`: `LogPart B T` from `LogOk`, `CutOk`, `SmallOk` (of the last two only the shape of the terms), with the invariant `track_run` of the composition.
`honest_of`: **`HonestPart B (compose T B) (sense T B)` from these three contracts.**
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

namespace Honest

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {k m D S κ₀ K K₂ : ℕ} {Z : Spec (composeMake T B N A A')} {v : Ev}

/-- What the contract of the logs says at the clock reading `m`, only the prices. -/
structure Costs (T : Tools) (W : Truth) (r : Script (composeMake T B N A A')) (K₂ : ℕ) : Prop where
  birth : (T.log.birth (fxOf W r.I N) r.Z).cost ≤ K₂ * (r.Z.length + N.S) ∧ (T.log.put (mkOf W r 0) (T.log.birth (fxOf W r.I N) r.Z).val.1).cost ≤ K₂ * (r.Z.length + N.S)
  event : ∀ m D v, (r.I.dated W r.I.D₀ r.now)[m]? = some (D, v) → let e := T.log.event (fxOf W r.I N) D v (logX T W r.I N r.now r.Z (mkOf W r) m)
    let p := K₂ * N.S + K₂ * (e.val.2.2.map fun x => N.S + held (r.I.recs W r.now (m + 1)) x.1.dom).sum
    e.cost ≤ p ∧ (T.log.put (mkOf W r (m + 1)) e.val.1).cost ≤ p
  sees : ∀ m ≤ r.I.loc W r.now, ∀ y, (T.log.sees (logX T W r.I N r.now r.Z (mkOf W r) m) y).val = (actX T W r.I N r.now r.Z (mkOf W r) m).filter (fun g => decide (g.dom.Sees y)) ∧ (T.log.sees (logX T W r.I N r.now r.Z (mkOf W r) m) y).cost ≤ K₂

theorem twice {a b x y : ℕ} (h1 : a ≤ K₂ * x + K₂ * y) (h2 : b ≤ K₂ * x + K₂ * y) : a + b ≤ 2 * K₂ * x + 2 * K₂ * y := by
  have e1 : 2 * K₂ * x = 2 * (K₂ * x) := by ring
  have e2 : 2 * K₂ * y = 2 * (K₂ * y) := by ring
  omega

theorem LogFacts.mono {K K' : ℕ} (h : LogFacts K W r) (hK : K ≤ K') : LogFacts K' W r where
  first := h.first
  birth := h.birth.trans (Nat.mul_le_mul_right _ hK)
  event m D v hm := ⟨(h.event m D v hm).1, (h.event m D v hm).2.1, (h.event m D v hm).2.2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hK) (Nat.mul_le_mul_right _ hK))⟩
  sees m D L hm y := ⟨(h.sees m D L hm y).1, (h.sees m D L hm y).2.trans hK⟩

theorem row_le {α : Type} (f : α → ℕ) {L R : List α} (h : (L ++ R).map f = List.range (L ++ R).length) : L.map f = List.range L.length := by
  have := congrArg (List.take L.length) h
  rw [List.map_append, List.take_left' (List.length_map _), List.take_range, List.length_append, Nat.min_eq_left (Nat.le_add_right _ _)] at this
  exact this

/-- The names of the first generations and terms. -/
theorem named_le {mk : ℕ → List Gen} {plans : ℕ → List Plan} {n : ℕ} (h : Named S K mk plans n) (hm : m ≤ n) : Named S K mk plans m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have e : ∃ R, (List.range (m + j + 1)).flatMap mk = (List.range (m + 1)).flatMap mk ++ R := ⟨((List.range j).map (m + 1 + ·)).flatMap mk, by rw [← List.flatMap_append, ← List.range_add]; congr 2; omega⟩
  obtain ⟨R, e⟩ := e
  have h2 := h.names; have h3 := h.terms
  simp only at h2 h3
  rw [e] at h2 h3
  rw [List.flatMap_append] at h3
  exact ⟨fun s hs => h.fits s (hs.trans hm), row_le _ h2, row_le _ h3⟩

/-- **The facts, from the invariant.** -/
theorem facts (hr : r.Right Z W S κ₀) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hF : Fresh T A A' W r.I N r.now K) (hK : Known T W r.I N r.now r.Z (mkOf W r) K K₂ (meaning W r).G) (hC : Costs T W r K₂) : LogFacts (2 * K₂) W r := by
  classical
  have hD := hr.span.1
  have hG : (meaning₀ W r).G.Good K₂ := hK.good hD
  have run := track_run hr hF hK.logs
  have act : ∀ m ≤ r.I.loc W r.now, actX T W r.I N r.now r.Z (mkOf W r) m = (meaning₀ W r).G.V m := fun m hm => hK.V hD hm le_rfl
  have now_ : ∀ {D}, r.I.D₀ ≤ D → D ≤ r.now → r.I.loc W D ≤ r.I.loc W r.now := fun h h' => Place.loc_mono h h'
  obtain ⟨H₀, t₀⟩ := run 0 (Nat.zero_le _)
  have c0 : clockAt r 0 = 0 := rfl
  rw [c0] at t₀
  have b0 : (bases (r.play W.seed 0)).map Base.g = mkOf W r 0 := by
    have := t₀.all
    rw [Nat.zero_add, List.range_one, List.flatMap_singleton] at this; exact this
  refine ⟨fun g => ?_, ?_, fun k D v hc => ?_, fun k D L hc y => ?_⟩
  · rw [b0, ← hK.logs.new 0 (Nat.zero_le _) t₀.named g, act 0 (Nat.zero_le _)]
    exact ⟨fun h => ⟨h, Nat.le_zero.1 (hG.birth_le h)⟩, And.left⟩
  · have f0 : (r.play W.seed 0).fx = fxOf W r.I N := t₀.inv.nums
    simp only
    rw [f0, b0]
    have := hC.birth
    have e : 2 * K₂ * (r.Z.length + N.S) = 2 * (K₂ * (r.Z.length + N.S)) := by ring
    omega
  · obtain ⟨hv, cs⟩ := clock_get (M := composeMake T B N A A') hr hc
    obtain ⟨-, -, e3, -, -⟩ := event_clock hr hsh hc
    obtain ⟨l1, l2, -⟩ := event_loc hD hv
    dsimp only at l1 l2
    generalize em : clockAt r k = m at *
    have hl := (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨H, t⟩ := run k hl.le
    obtain ⟨H', t'⟩ := run (k + 1) hl
    rw [em] at t
    rw [cs] at t'
    have hm1 : m + 1 ≤ r.I.loc W r.now := by rw [← l1]; have ins := hr.inside _ (List.mem_of_getElem? hc); exact now_ ins.1 ins.2
    have hm : m ≤ r.I.loc W r.now := (Nat.le_succ m).trans hm1
    have lm : r.I.loc W (r.dateAt k) = m := by omega
    have fx : (r.play W.seed k).fx = fxOf W r.I N := t.inv.nums
    have lg : GroupSt.logs (r.play W.seed k) = logX T W r.I N r.now r.Z (mkOf W r) m := t.logs
    have oe := outX_eq (T := T) (N := N) (Z := r.Z) (mk := mkOf W r) hv
    obtain ⟨n1, n2, -⟩ := hK.logs.next m hm t.named _ hv
    have n3 := hK.logs.close m hm t.named _ hv t'.named
    have V1 : (logG (T.log.kit (logX T W r.I N r.now r.Z (mkOf W r) (m + 1))) W r.I D).V (m + 1) = (meaning₀ W r).G.V (m + 1) := by rw [← l2]; exact act (m + 1) hm1
    dsimp only at n1 n2 n3
    rw [V1] at n3
    rw [act m hm] at n1
    rw [oe] at n1 n2 n3
    have new : ((bases (r.play W.seed (k + 1))).drop (GroupSt.gens (r.play W.seed k)).size).map Base.g = mkOf W r (m + 1) := by
      have a1 := t'.all
      rw [List.range_succ (n := m + 1), List.flatMap_append, ← t.all, List.flatMap_singleton] at a1
      have a2 : ((bases (r.play W.seed k)).map Base.g).length = (GroupSt.gens (r.play W.seed k)).size := by rw [List.length_map]; exact bases_len (r.play W.seed k)
      have a1 : (bases (r.play W.seed (k + 1))).map Base.g = (bases (r.play W.seed k)).map Base.g ++ mkOf W r (m + 1) := a1
      rw [List.map_drop, a1, ← a2, List.drop_left]
    have co := hC.event m D v hv
    refine ⟨?_, fun g => ?_, ?_⟩
    · rw [fx, lg, lm, l1]
      exact ⟨n1, n2, n3⟩
    · rw [lm, l1]
      refine Iff.trans ?_ (new ▸ Iff.rfl : g ∈ mkOf W r (m + 1) ↔ _)
      rw [← hK.logs.new (m + 1) hm1 t'.named g, act (m + 1) hm1]
      refine and_congr_right fun h1 => ⟨fun h2 => ?_, fun h2 h3 => ?_⟩
      · by_contra h3
        have := hG.birth_le h1
        exact h2 (hG.since h1 (by omega) (Nat.le_succ m))
      · have := hG.birth_le h3; omega
    · have e : logCost W r k = (T.log.event (fxOf W r.I N) D v (logX T W r.I N r.now r.Z (mkOf W r) m)).cost + (T.log.put (mkOf W r (m + 1)) (T.log.event (fxOf W r.I N) D v (logX T W r.I N r.now r.Z (mkOf W r) m)).val.1).cost := by
        unfold logCost
        simp only [hc]
        rw [fx, lg, ← new]
        unfold bases
        rw [← List.map_drop, List.map_map]; rfl
      rw [e, fx, lg, l1]
      exact twice co.1 co.2
  · have hl := (List.getElem?_eq_some_iff.1 hc).1
    have ins := hr.inside _ (List.mem_of_getElem? hc)
    have cl := upto_clock (M := composeMake T B N A A') hr (upto_cmd hr hc rfl)
    obtain ⟨H, t⟩ := run k hl.le
    rw [cl] at t
    have hm := now_ ins.1 ins.2
    have lg : GroupSt.logs (r.play W.seed k) = logX T W r.I N r.now r.Z (mkOf W r) (r.I.loc W D) := t.logs
    obtain ⟨s1, s2⟩ := hC.sees _ hm y
    rw [lg, ← act _ hm]
    exact ⟨s1, s2.trans (Nat.le_mul_of_pos_left _ (by norm_num))⟩

/-- The prices, from the contract. -/
theorem costs_of (hl : LogOk B T.log) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (W : Truth) (r : Script (composeMake T B st.N A A')) (Y : Spec (composeMake T B st.N A A')) (S : ℕ),
    Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → r.Right Y W S κ₀ → Fresh T A A' W r.I st.N r.now K → Known T W r.I st.N r.now r.Z (mkOf W r) K K' (meaning W r).G → Costs T W r K' := by
  obtain ⟨b, hb⟩ := hl
  refine ⟨b, fun p st κ₀ K K' A A' W r Y S hB hW hn hr hF hK => ?_⟩
  obtain ⟨⟨-, f1⟩, f2⟩ := hb p st κ₀ K K' W r.I r.now r.Z (mkOf W r) hB hW hn hr.place hr.span.1 hr.span.2 hr.list
  have run := track_run hr hF hK.logs
  -- the names of the new generations at every clock reading
  have named : ∀ m ≤ r.I.loc W r.now, Named st.N.S K (mkOf W r) (plansX T W r.I st.N r.now r.Z (mkOf W r)) m := fun m hm => named_le hK.named hm
  refine ⟨⟨f1, (f2 0 (Nat.zero_le _) (named 0 (Nat.zero_le _))).2.2.2.2.1 rfl⟩, fun m D v hv => ?_, fun m hm y => (f2 m hm (named m hm)).2.2.2.1 y⟩
  have hm1 : m + 1 ≤ r.I.loc W r.now := by rw [← Comp.dated_len hr.span.1]; exact (List.getElem?_eq_some_iff.1 hv).1
  have hm : m ≤ r.I.loc W r.now := (Nat.le_succ m).trans hm1
  obtain ⟨-, -, -, a4, a5⟩ := (f2 m hm (named m hm)).2.2.2.2.2 _ hv
  have oe : T.log.out (fxOf W r.I st.N) r.Z (r.I.dated W r.I.D₀ r.now) (mkOf W r) m = _ := outX_eq (T := T) (N := st.N) (Z := r.Z) (mk := mkOf W r) hv
  dsimp only at a4 a5
  rw [oe] at a4 a5
  exact ⟨a4, (a5 (named (m + 1) hm1)).1⟩

end Honest

open RangeLIS.Curve.Ind.Comp.Honest

/-- **The facts about the logs, as a part of the step.** -/
theorem log_part {T : Tools} {B : ℕ} (hl : LogOk B T.log) (hc : CutOk B T.cut) (hs : SmallOk B T.small) : LogPart B T := by
  obtain ⟨b₁, h₁⟩ := fresh_of hc hs; obtain ⟨b₂, h₂⟩ := known_of hl; obtain ⟨b₃, h₃⟩ := costs_of hl
  let c := b₁ + 1
  let d := b₂ + b₃
  refine ⟨c + d + c * d + 1, fun p st κ₀ K K' A A' Z Z' W r hB hS F => ?_⟩
  obtain ⟨hW, hn⟩ := hS.truth
  have hr := hS.right
  have b7 := seven_bits p.n
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans (hB.read.1.trans hB.read.2)
  let K₁ := up (bits p.n) c K
  have hK₁ : K ≤ K₁ := le_up (by omega) (by omega)
  let K₂ := up (bits p.n) d K₁
  have up2 : 2 * K₂ ≤ K' := by
    refine le_trans ?_ hB.up
    have e : K₂ = (2 * bits p.n) ^ (d + c * d) * K ^ (c * d) := up_pow _ _ _ _ _
    calc 2 * K₂ ≤ (2 * bits p.n) * ((2 * bits p.n) ^ (d + c * d) * K ^ (c * d)) := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
      _ = (2 * bits p.n) ^ (d + c * d + 1) * K ^ (c * d) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hK (by omega))
  have hF := h₁ p st κ₀ K K₁ A A' W r.I r.now ⟨(big_less hB (show b₁ ≤ _ by omega)).par, hB.deep, (big_less hB (show b₁ ≤ _ by omega)).place, (big_less hB (show b₁ ≤ _ by omega)).read, up_mono (by omega) hK (Nat.le_succ b₁) le_rfl⟩ hW hn hr.place hr.span.2
  have big : ∀ b ≤ d, Big B b p st κ₀ K₁ K₂ := fun b hb => by
    have h := big_less hB (show b ≤ c + d + c * d + 1 by omega)
    exact ⟨h.par, h.deep, h.place, ⟨h.read.1, h.read.2.trans hK₁⟩, up_mono (by omega) (hK.trans hK₁) hb le_rfl⟩
  have known := h₂ p st κ₀ K₁ K₂ A A' W r _ _ (big b₂ (by omega)) hW hn hr hF
  have costs := h₃ p st κ₀ K₁ K₂ A A' W r _ _ (big b₃ (by omega)) hW hn hr hF known
  exact (facts hr F.shows hF known costs).mono up2

/-- **Every step of the composition is in one account**, from the contracts of the logs, the cut and the small triangles. -/
theorem honest_of {T : Tools} {B : ℕ} (hl : LogOk B T.log) (hc : CutOk B T.cut) (hs : SmallOk B T.small) : HonestPart B (compose T B) (sense T B) := honest_part T B (log_part hl hc hs)

end RangeLIS.Curve.Ind.Comp
