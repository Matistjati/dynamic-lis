import RangeLIS.Short.AdvanceGi
import RangeLIS.Short.AdvanceCost
import RangeLIS.Short.AdvanceFresh
import RangeLIS.Short.AdvanceBirth

/-!
# Short proof: the clause `advance`

**Paper:** `lem:advance`: "After it the calculation is finished, too, and its desk for the new date is ready, except for the terms of suspended units".  `inv_advance`: the invariant at the save `u` becomes the invariant at `D` for all later views, and the finished helper of the last profiles is right with an exponent `a₀` that belongs to the birth only.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve hiding Term Place wide
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Vec)

/-- A desk may be dearer. -/
theorem Desk.Good.mono {υ : Type} {K : Desk υ} {C : Calc} {W : Truth} {u ω ω' : ℕ} {G : ℕ → GView} (h : K.Good C W u ω G) (l : ω ≤ ω') : K.Good C W u ω' G where
  prof f hf := (h.prof f hf).mono l
  terms f a b c j τ e := by
    have t := h.terms f a b c j τ e
    unfold Desk.TermOk at t ⊢
    cases eb : τ.body with
    | ord m => rw [eb] at t; obtain ⟨I, g⟩ := t; exact ⟨I, g.mono l⟩
    | high ls =>
      rw [eb] at t
      intro q l' hq hs
      obtain ⟨⟨I, g⟩, ⟨I', g'⟩, c⟩ := t q l' hq hs
      exact ⟨⟨I, g.mono l⟩, ⟨I', g'.mono l⟩, fun x hx => ⟨(c x hx).1.dear l, (c x hx).2.dear l⟩⟩

section
variable {s s' : ASt} {C : Calc} {W : Truth}

theorem GainsAt.move {a : ℕ} {V : Dic Vec} {dt : ℕ → ℤ → ℕ} (h : GainsAt s a V C dt) (e : s'.C = s.C ∧ s'.I = s.I ∧ s'.d = s.d ∧ s'.p = s.p) : GainsAt s' a V C dt := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  unfold GainsAt ASt.rowKey at h ⊢
  rw [e1, e2, e3, e4]; exact h

theorem Terms.move {n κ a : ℕ} {T : Dic TRec} {G : ℕ → GView} {A : ℕ → ℕ → Prop} {dc : ℕ → ℕ} {dt : ℕ → ℤ → ℕ} (h : Terms n κ a s T C W G A dc dt) (e : s'.C = s.C ∧ s'.I = s.I ∧ s'.d = s.d ∧ s'.p = s.p) : Terms n κ a s' T C W G A dc dt := by
  obtain ⟨-, e2, e3, e4⟩ := e
  unfold Terms ASt.Has ASt.termKey at h ⊢
  rw [e2, e3, e4]; exact h

theorem ASt.Size.move (h : s.Size C) (e : s'.C = s.C ∧ s'.I = s.I ∧ s'.d = s.d ∧ s'.p = s.p) : s'.Size C := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  exact ⟨by rw [e1, e2]; exact h.same, by rw [e3, e4]; exact h.p, by rw [e4]; exact h.groups, by rw [e4]; exact h.names, by rw [e4]; exact h.heights⟩
end

theorem last_price {A B l d q : ℕ} (A1 : 1 ≤ A) (B1 : 1 ≤ B) (l6 : 6 ≤ l) (hd : d ≤ 2 * l) (hq : q ≤ B) : A + 2 * d + 1 + q ≤ A * B * (l * l * l) ∧ q ≤ A * B * (l * l * l) ∧ 2 ≤ A * B * (l * l * l) := by
  have h1 : A ≤ A * B := Nat.le_mul_of_pos_right _ B1
  have h2 : B ≤ A * B := Nat.le_mul_of_pos_left _ A1
  have h3 : 36 * l ≤ l * l * l := by nlinarith
  have h4 : A * B * (36 * l) ≤ A * B * (l * l * l) := Nat.mul_le_mul_left _ h3
  generalize A * B * (l * l * l) = R at h4 ⊢
  generalize A * B = M at h1 h2 h4
  have h5 : M + 4 * l + 1 + M ≤ M * (36 * l) := by nlinarith
  exact ⟨by omega, by omega, by omega⟩

set_option maxHeartbeats 800000 in
/-- **Clause `advance`.**  `a₀` depends on `β` only; `K₀` on `a`; the time on `K`. -/
theorem inv_advance {gi : Intervals} (hgi : IntervalsOk gi) (b β : ℕ) : ∃ a₀, ∀ a, ∃ K₀, ∀ K ≥ K₀, ∃ m, ∀ {C : Calc} {W : Truth} {u D : ℕ} {X : Parts} {s : ASt} {src : ℕ → List PaperText.Below.Pt} {v : List PaperText.Below.Pt} {i₀ : ℤ},
    AInv b β K C W u X.group (fun f j => ((X.group f).term j).val ≠ none) s → C.Ok W D → C.I.D₀ ≤ u → u ≤ D → 1 ≤ (C.I.own W u D).length → OfKind C W false v i₀ → X.Good C W u D (L W.n ^ a) (L W.n ^ a) (L W.n ^ a) (L W.n ^ a) True src → C.t ≤ W.n →
    Path (C.shape C.I C.t) (C.I.own W u D).length (C.F u C.t) (C.F D C.t) →
    let k := (C.I.own W u D).length
    let r := s.advance gi W.n X k
    AInv b β K C W D X.group (fun f j => ((X.group f).term j).val ≠ none) r.val ∧
      r.val.last.Good (C.shape C.I C.t) (C.F u C.t) (C.F D C.t) k (L W.n ^ a₀) (L W.n ^ a₀) (L W.n ^ a₀ * k) (L W.n ^ a₀ * k) True ∧
      r.cost ≤ L W.n ^ m * ((1 + v.length) * (C.t * k) + layerSum C X.group) := by
  obtain ⟨Q, h₁⟩ := advance_stores
  obtain ⟨β', hQ⟩ := LegRects.unit_square Q
  refine ⟨β + β' + 3, fun a => ?_⟩
  obtain ⟨P, q, h₂⟩ := h₁ a
  refine ⟨q + a + 3, fun K hK => ?_⟩
  obtain ⟨E, h₃⟩ := inv_desk β K a
  obtain ⟨lam, h₄⟩ := gi_ok hgi b a (a + E) (by omega)
  obtain ⟨m, h₅⟩ := advance_text P Q q K lam
  refine ⟨m, fun {C W u D X s src v i₀} i ok d1 d2 k1 kind pt ht hp => ?_⟩
  have L6 := Text.six_le W.n
  obtain ⟨hW, hn⟩ := i.truth
  have o1 : 1 ≤ L W.n ^ a := Nat.one_le_pow _ _ (by omega)
  have ds := (h₃ i (fun f f1 f2 => ⟨D, _, _, _, True, src f, pt.group f f1 f2, rfl⟩) fun _ _ _ _ h => h).mono (show L W.n ^ E ≤ L W.n ^ (a + E) from Text.pow_mono _ (by omega))
  have g := h₄ s C W u D X src hW hn ok ⟨d1, d2⟩ ht i.names k1 i.size ds pt
  simp only [OfKind, Bool.false_eq_true, if_false] at kind
  obtain ⟨-, -, last, s0, s1, -, -⟩ := kind
  have six : 6 * s.d + 3 ≤ L W.n ^ K := by
    have d := i.digits
    have : L W.n ^ 3 ≤ L W.n ^ K := Text.pow_mono _ (by omega)
    have e : L W.n ^ 3 = L W.n * L W.n * L W.n := by ring
    have : 36 * L W.n ≤ L W.n * L W.n * L W.n := by nlinarith
    omega
  have mv : Moves W.n (L W.n ^ a) (L W.n ^ K) s C W u D X src := ⟨ok, ⟨d1, d2⟩, pt, i.size, s0, i.range, ⟨o1, Text.pow_mono _ (by omega), six⟩, k1⟩
  have key := h₂ gi (L W.n ^ lam) W.n (clk W.n u) (L W.n ^ a) (L W.n ^ K) (L W.n ^ β) s C W u D X src mv g le_rfl (Text.pow_mono _ (by omega)) i.names i.born i.gains
    ⟨i.terms.1, fun f f1 f2 f3 j _ τ e => i.terms.2 f f1 f2 f3 j (by show ((X.group f).term j).val ≠ none; rw [e]; simp) τ e⟩
  dsimp only at key
  intro k r
  have ep : (C.i₁ + 1 - C.fst C.t).toNat = v.length := by omega
  rw [ep, show (C.I.own W u D).length = k from rfl, show s.advance gi W.n X k = r from rfl] at key
  obtain ⟨⟨e1, e2, e3, e4, e5⟩, V, T, S, c⟩ := key
  have st : clk W.n u + v.length * (C.t * (60 * ((W.n + 1) * k))) ≤ clk W.n D := clk_step (by omega) (own_dates W C.I u D) d2 (by have := i.names; omega) ht
  replace V := V.later st
  replace T := T.later st
  clear_value r
  have ee : r.val.C = s.C ∧ r.val.I = s.I ∧ r.val.d = s.d ∧ r.val.p = s.p := ⟨e1, e2, e3, e4⟩
  refine ⟨?_, ?_, c.trans (h₅ W.n C.t k v.length _ ok.cuts.1.1 k1)⟩
  · exact
    { truth := i.truth
      ok := ⟨D, ok, d1.trans d2, le_rfl⟩
      size := i.size.move ee
      digits := by rw [e3]; exact i.digits
      names := i.names
      born := by have := i.born; unfold Born at this ⊢; rw [e5]; exact this
      gains := V.move ee
      terms := ⟨T.1, fun f f1 f2 f3 j _ τ e => (T.move ee).2 f f1 f2 f3 j trivial τ e⟩ }
  · have d := i.digits
    have q1 := hQ W.n (W.n + (W.n + 1) * (W.n + 1)) (by nlinarith)
    have eL : L W.n ^ (β + β' + 3) = L W.n ^ β * L W.n ^ β' * (L W.n * L W.n * L W.n) := by rw [pow_add, pow_add, pow_succ, pow_two]
    obtain ⟨p1, p2, p3⟩ := last_price (Nat.one_le_pow β (L W.n) (by omega)) (Nat.one_le_pow β' (L W.n) (by omega)) L6 d q1
    rw [← eL] at p1 p2 p3
    exact (S k hp k1).larger p1 p2 (Nat.mul_le_mul_right _ p3) (Nat.mul_le_mul_right _ p2)

/-- **The kit of leg calculations is right**, for every program that does what lem:group-intervals says. -/
theorem legKitOf_ok {gi : Intervals} (hgi : IntervalsOk gi) : (legKitOf gi).Ok := fun b => by
  obtain ⟨β, h₁⟩ := birth_ok
  obtain ⟨γ, h₂⟩ := prof_cheap β
  obtain ⟨a₀, h₃⟩ := inv_advance hgi b β
  refine ⟨γ + a₀, fun a => ?_⟩
  obtain ⟨K₀, h₄⟩ := h₃ a
  obtain ⟨e, h₅⟩ := inv_cold β a
  obtain ⟨K, eK⟩ : ∃ K, K = K₀ + e := ⟨_, rfl⟩
  obtain ⟨m, h₆⟩ := h₄ K (by omega)
  obtain ⟨E, h₇⟩ := inv_desk β K a
  refine ⟨γ + a₀ + (β + 2) + e + m + E, by omega, fun C W u G T s => AInv b β K C W u G T s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun C W u G T s i hG hT => (h₇ i hG hT).mono (Text.pow_mono _ (by omega))
  · exact fun C W u G T s i => (h₂ i C.t le_rfl).mono (Text.pow_mono _ (by omega))
  · exact fun C W u G G' T T' s i F sub => inv_follows i F sub
  · intro C W now trans src i₀ G hW hn ok cuts kind hs ht r
    obtain ⟨i, c⟩ := h₁ b K C W now trans src i₀ G hW hn ok cuts kind hs ht
    exact ⟨i, c.trans (Nat.mul_le_mul_right _ (Text.pow_mono _ (by omega)))⟩
  · intro C W u G T s f j τ i _ _ hG f1 f2 ej hf r
    obtain ⟨i', c⟩ := h₅ (K := K) (by omega) i hG f1 f2 ej hf
    exact ⟨i', c.trans (Nat.mul_le_mul_right _ (Text.pow_mono _ (by omega)))⟩
  · intro C W u D X s src trans v i₀ k ω i hW hn ok d1 d2 k1 kind tr hv pt ht hp r
    subst tr
    obtain ⟨i', S, c⟩ := h₆ i ok d1 d2 k1 kind pt ht hp
    have up : L W.n ^ a₀ ≤ L W.n ^ (γ + a₀) := Text.pow_mono _ (by omega)
    exact ⟨fun G' T F sub => inv_follows i' F sub, S.larger up up (Nat.mul_le_mul_right _ up) (Nat.mul_le_mul_right _ up), c.trans (Nat.mul_le_mul_right _ (Text.pow_mono _ (by omega)))⟩

end RangeLIS.Short
