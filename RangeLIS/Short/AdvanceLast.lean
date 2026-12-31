import RangeLIS.Short.AdvanceNames
import RangeLIS.Short.AdvanceEdgesAll

/-!
# Short proof: lem:advance for the stores, and the finished helper

`prof_spec`: the profiles are read from the static scores and the store.  `advance_stores`: the whole program `advance`: afterwards all profiles, live maxima and (D3) belong to the date `D`; and the finished helper of the last profiles is right ("At the last cut the changes of all `p` sources are `≲ p(1+k)` signed rectangles.  Lemma signed prepares them").
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (Price lg)

/-- The static scores of the birth are the profiles of the date `D₀`. -/
def Born (s : ASt) (C : Calc) (β : ℕ) : Prop := ∀ f ≤ C.t, ∀ i z, C.fst f ≤ i → i ≤ C.i₁ → C.I.d ≤ z → z ≤ C.I.e → (s.born (C.cut f) i z).val = C.F C.I.D₀ f i z ∧ (s.born (C.cut f) i z).cost ≤ β

/-- **The profiles of the desk.** -/
theorem prof_spec : ∃ P : Price, ∀ (n a β : ℕ) (s : ASt) (C : Calc) (W : Truth) (now D : ℕ), C.Ok W now → s.Size C → C.I.e - C.I.d ≤ n → Born s C β → GainsAt s a s.gain C (fun _ _ => D) →
    ∀ f ≤ C.t, (s.prof f).Reads (C.shape C.I f) (C.F D f) (β + 2 * s.d + 1 + P.unit n 0) := by
  obtain ⟨P, h⟩ := row_read
  refine ⟨P, fun n _ β s C W now D ok sz hn hb hg f hf i z fe => ?_⟩
  obtain ⟨⟨i1, i2⟩, z1, z2⟩ := feas_full.1 fe
  obtain ⟨b1, b2⟩ := hb f hf i z i1 i2 z1 z2
  obtain ⟨r1, r2⟩ := h n (2 * s.d) (s.rowKey f i) s.gain C.I.d C.I.e (s.born (C.cut f) i z).val z _ (hg.2 f hf i i1 i2) hn z1 z2
  have e : s.prof f i z = (do let u ← s.born (C.cut f) i z; rowT s.gain (2 * s.d) (s.rowKey f i) u z) := by unfold ASt.prof rowT; rw [sz.same.1]; rfl
  rw [e]
  simp only [val_bind, cost_bind]
  exact ⟨by rw [r1, b1]; ring, by omega⟩

/-- The program `advance` in one line; `T`, `N`, `A` are the results of its three parts. -/
theorem advance_run (s : ASt) (gi : Intervals) (n k : ℕ) (X : Parts) (T : Steps (Dic TRec)) (N : Steps (Dic BelowHalf.Store.Vec × Dic TRec × List Rect)) (A : Steps RectIndex) (hT : s.edgesT X s.C.t 1 s.terms = T)
    (hN : s.namesT gi n k X (s.C.i₁ + 1 - s.C.fst s.C.t).toNat (s.C.fst s.C.t) s.gain T.val [] = N) (hA : rectsT (s.C.fst s.C.t) s.C.i₁ s.I.d s.I.e N.val.2.2 = A) :
    (s.advance gi n X k).val = { s with gain := N.val.1, terms := N.val.2.1, last := ⟨({ s with last := idleLast } : ASt).prof s.C.t, ({ s with gain := N.val.1, terms := N.val.2.1, last := idleLast } : ASt).prof s.C.t, sumScreen [A.val.testT], A.val.testT⟩ } ∧
      (s.advance gi n X k).cost = T.cost + (N.cost + A.cost) := by
  unfold ASt.advance
  dsimp only
  simp only [val_bind, cost_bind, val_pure, cost_pure, hT, hN, hA, add_zero, and_self]

/-- **lem:advance on the stores.**  `e`: the exponent of the reads of the views; `Λ`: the factor of lem:group-intervals. -/
theorem advance_stores : ∃ Q : Price, ∀ e : ℕ, ∃ (P : Price) (q : ℕ), ∀ (gi : Intervals) (Λ n a ω κ β : ℕ) (s : ASt) (C : Calc) (W : Truth) (u D : ℕ) (X : Parts) (src : ℕ → List PaperText.Below.Pt), Moves n ω κ s C W u D X src → GiOk gi Λ n s C W u D X → ω ≤ L n ^ e → L n ^ q ≤ κ →
    C.i₁ - C.fst C.t ≤ n → Born s C β → GainsAt s a s.gain C (fun _ _ => u) → Terms n κ a s s.terms C W X.group (fun _ _ => True) (fun _ => u) (fun _ _ => u) →
    let k := (C.I.own W u D).length
    let p := (C.i₁ + 1 - C.fst C.t).toNat
    let r := s.advance gi n X k
    (r.val.C = s.C ∧ r.val.I = s.I ∧ r.val.d = s.d ∧ r.val.p = s.p ∧ r.val.born = s.born) ∧
      GainsAt s (a + p * (C.t * (60 * ((n + 1) * k)))) r.val.gain C (fun _ _ => D) ∧ Terms n κ (a + p * (C.t * (60 * ((n + 1) * k)))) s r.val.terms C W X.group (fun _ _ => True) (fun _ => D) (fun _ _ => D) ∧
      (∀ c, Path (C.shape C.I C.t) c (C.F u C.t) (C.F D C.t) → 1 ≤ c → r.val.last.Good (C.shape C.I C.t) (C.F u C.t) (C.F D C.t) c (β + 2 * s.d + 1 + Q.unit (n + (n + 1) * (n + 1)) 0) (Q.unit (n + (n + 1) * (n + 1)) 0) (2 * c) (Q.unit (n + (n + 1) * (n + 1)) 0 * c) True) ∧
      r.cost ≤ L n ^ q * layerSum C X.group + p * (C.t * ((14 * (κ + 1) * Λ + 301 * (κ + 1) ^ 5 * (P.unit n κ + 1)) * k) + 14 * (κ + 1) * k) + C.t * (6 * (κ + 1) ^ 3 * k) + Q.unit (n + (n + 1) * (n + 1)) 0 * (p * (13 * κ * k) + 1) + 2 := by
  obtain ⟨P, h₁⟩ := names_spec
  obtain ⟨P₁, g₁⟩ := rectGood
  obtain ⟨P₂, g₂⟩ := comparisonGood
  obtain ⟨P₃, g₃⟩ := prof_spec
  obtain ⟨Q, hQ⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + P₂.unit n κ + P₃.unit n κ := by cheap
  refine ⟨Q, fun e => ?_⟩
  obtain ⟨q, h₂⟩ := edgesAll_spec e
  refine ⟨P, q, fun gi Λ n cl ω κ β s C W u D X src mv hgi hω hκ nn hb hV hT => ?_⟩
  have pr := hQ (n + (n + 1) * (n + 1)) 0
  beta_reduce at pr
  have u3 : P₃.unit n 0 ≤ P₃.unit (n + (n + 1) * (n + 1)) 0 := unit_grow P₃ (by omega)
  have k1 := mv.some_
  have de : C.I.d ≤ C.I.e := mv.calc_.place.1.labels.2.1
  have ne : C.fst C.t ≤ C.i₁ := mv.calc_.suffix.2.2
  set k := (C.I.own W u D).length with ek
  set p := (C.i₁ + 1 - C.fst C.t).toNat with ep
  have pn : p ≤ n + 1 := by omega
  -- (D3)
  have a := h₂ n cl ω κ s C W u D X src (fun _ _ => u) mv hω hκ C.t 1 s.terms (by omega) le_rfl ⟨hT.1, fun f f1 f2 f3 j x τ y => by
    obtain ⟨r, r1, r2⟩ := hT.2 f f1 f2 f3 j x τ y
    exact ⟨r, r1, recOk_congr r2 (if_neg (by omega)) (fun _ _ _ => rfl) fun _ _ _ => rfl⟩⟩
  -- the names
  have dt0 : ∀ f ≤ C.t, ∀ j, C.fst C.t ≤ j → C.fst f ≤ j → j ≤ C.i₁ → dat u D (C.fst C.t) 1 f j = u := fun f hf j j0 j1 j2 => by
    have f0 : f ≠ 0 := fun q => by rw [q, mv.first] at j1; omega
    unfold dat; exact if_neg (by omega)
  dsimp only at a
  have b := h₁ gi Λ n ω κ s C W u D X src (fun _ => D) mv hgi p cl (C.fst C.t) s.gain (s.edgesT X C.t 1 s.terms).val [] (by omega) le_rfl
    (hV.congr fun f hf j j1 j2 => dt0 f hf j ((first_le mv.calc_ hf le_rfl).trans j1) j1 j2)
    (a.1.congr fun f f1 f2 j j1 j2 => dt0 f f2 j ((first_le mv.calc_ (by omega) le_rfl).trans j1) ((first_le mv.calc_ (Nat.sub_le f 1) f2).trans j1) j2) (fun _ h => nomatch h)
  dsimp only at b
  intro k' p' r
  have F := advance_run s gi n k X (s.edgesT X C.t 1 s.terms) (s.namesT gi n k X p (C.fst C.t) s.gain (s.edgesT X C.t 1 s.terms).val []) (rectsT (C.fst C.t) C.i₁ C.I.d C.I.e (s.namesT gi n k X p (C.fst C.t) s.gain (s.edgesT X C.t 1 s.terms).val []).val.2.2)
    (by rw [mv.size.same.1]) (by rw [mv.size.same.1]) (by rw [mv.size.same.1, mv.size.same.2])
  rw [show s.advance gi n X k = r from rfl] at F
  obtain ⟨rv, rc⟩ := F
  rw [show s.C.t = C.t by rw [mv.size.same.1]] at rv
  clear_value r
  rw [← ek] at b
  generalize s.edgesT X C.t 1 s.terms = T' at a b rv rc
  generalize s.namesT gi n k X p (C.fst C.t) s.gain T'.val [] = N at b rv rc
  obtain ⟨b1, b2, b3, b4, ⟨b5, b6⟩, b7⟩ := b
  simp only [List.length_nil, Nat.zero_add] at b5 b6
  have few : N.val.2.2.length ≤ (n + 1) * (n + 1) := b5.trans (Nat.mul_le_mul_right _ pn)
  have change' : ∀ i z, (full (C.fst C.t) C.i₁ C.I.d C.I.e).Feas i z → C.F D C.t i z - C.F u C.t i z = rectSum N.val.2.2 i z := fun i z fe => by
    obtain ⟨⟨i1, i2⟩, z1, z2⟩ := feas_full.1 fe
    rw [b4 i z z1 z2, if_pos ⟨i1, i2⟩]
    simp [rectSum, Calc.gap]
  have ac : (rectsT (C.fst C.t) C.i₁ C.I.d C.I.e N.val.2.2).cost ≤ P₁.unit (n + (n + 1) * (n + 1)) 0 * (N.val.2.2.length + 1) :=
    (g₁ n _ _ _ _ N.val.2.2 ne nn de mv.range b3).1.trans (Nat.mul_le_mul_right _ (unit_grow P₁ (by omega)))
  have scr := fun c h c1 => leg_screen g₁ g₂ (c := c) ne nn de mv.range b3 change' h c1 few
  generalize rectsT (C.fst C.t) C.i₁ C.I.d C.I.e N.val.2.2 = A at ac scr rv rc
  rw [rv]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, b1, b2, fun c h c1 => ?_, ?_⟩
  · obtain ⟨-, s2, s3⟩ := scr c h c1
    have old := g₃ n cl β { s with last := idleLast } C W D u mv.calc_ ⟨mv.size.same, mv.size.p, mv.size.groups, mv.size.names, mv.size.heights⟩ mv.range hb hV C.t le_rfl
    have new := g₃ n _ β { s with gain := N.val.1, terms := N.val.2.1, last := idleLast } C W D D mv.calc_ ⟨mv.size.same, mv.size.p, mv.size.groups, mv.size.names, mv.size.heights⟩ mv.range hb b1 C.t le_rfl
    exact Side.Good.larger ⟨fun i z f => (old i z f).imp id fun x => x.trans (by dsimp only; omega), h.near, s3, fun _ i z f => (new i z f).imp id fun x => x.trans (by dsimp only; omega), fun _ b hb => (s2 b hb).imp id fun x => x.trans (by omega)⟩ le_rfl (by omega) le_rfl (Nat.mul_le_mul_right _ (by omega))
  · rw [rc]
    have a2 := a.2
    have c1 : P₁.unit (n + (n + 1) * (n + 1)) 0 * (N.val.2.2.length + 1) ≤ Q.unit (n + (n + 1) * (n + 1)) 0 * (p * (13 * κ * k) + 1) := Nat.mul_le_mul (by omega) (by omega)
    have e1 : (∑ f' ∈ Finset.Icc 1 C.t, ((X.group f').marked.val.map fun j => ((((X.group f').term j).val.map TermView.count).getD 0)).sum) = layerSum C X.group := rfl
    rw [e1, ← ek] at a2
    change _ ≤ L n ^ q * layerSum C X.group + p * (C.t * ((14 * (κ + 1) * Λ + 301 * (κ + 1) ^ 5 * (P.unit n κ + 1)) * k) + 14 * (κ + 1) * k) + C.t * (6 * (κ + 1) ^ 3 * k) + Q.unit (n + (n + 1) * (n + 1)) 0 * (p * (13 * κ * k) + 1) + 2
    have c2 := ac.trans c1
    clear c1 ac scr
    omega

end RangeLIS.Short
