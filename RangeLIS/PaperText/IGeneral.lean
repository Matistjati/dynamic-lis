import RangeLIS.PaperText.EGeneralTime

/-!
# `lem:general` (a) with the bounds of the text

The program is the library's (`shortsAt`).  Its contract `ShortGoodS` is weaker than what is proved about it: the build takes `Õ(m+1)` steps and not only `Õ(m+S)` (`K9.short_build`),
and an event returns at most `1606 S` products and not only `Õ(S)` (`K9.short_event`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.PaperText.E DynLIS.CubeOuter DynLIS.CubeBlock
open DynLIS.CubeBlock.K3 (Cheap)
open DynLIS.CubeBlock.K9 (size unit_bound short_build short_event)

/-- The library's short transfer: its contract, the cost of its build, and the number of the products of an event. -/
theorem short_parts : ∃ (PS R : Price) (sinv : ℕ → ℕ → ℤ → ℤ → _ → Win → DirectLIS.Grid → ℕ → Prop), ∀ (T n : ℕ) (l r : ℤ),
    ShortGoodS (shortsAt n l r) (sinv T n l r) PS T n l r ∧
    (∀ (w : Win) (Y : DirectLIS.Grid), WaveLIS.Sorted Y → Small n l r Y → w.k = 0 → Low T w Y l r →
      ((shortsAt n l r).build w (w.pts Y l r)).cost ≤ (w.pts Y l r).length + 2 + R.unit (size n) 1 * ((w.pts Y l r).length + 1)) ∧
    ∀ (s : _) (w : Win) (lo hi : DirectLIS.Grid) (z : WaveLIS.Point) (add : Bool) (age : ℕ), sinv T n l r s w (if add then lo else hi) age → age < T → w.Holds z.2 →
      Fit n z.2 → Grew lo hi z l r → ((shortsAt n l r).event s z add).val.2.2.length ≤ 1606 * T := by
  obtain ⟨_, hD⟩ := domGood
  obtain ⟨R, hT⟩ := stripGood hD (toggleStmt unitStmt)
  obtain ⟨PS, hS⟩ := faceShort hT unitStmt (toggleStmt unitStmt)
  exact ⟨PS, R, _, fun T n l r => ⟨hS T n l r, fun w Y hY sm k0 low => (short_build hT hY sm k0 low).2,
    fun s w lo hi z add age hs ha hz hf g => (short_event hT unitStmt (toggleStmt unitStmt) hs ha hz hf g).2.2.2.1⟩⟩

/-- **`lem:general` (a)**: "If `k = 0`, a structure for `T` can be built in `Õ(m+1)` time and changed in `Õ(S)` time for an event.  The change returns `O(S)` products `X × Z` of two intervals.
Their union is exactly the set of the pairs `(x,z)` with `T↑(x,z) > T↓(x,z)`. … a single value is read in `Õ(1)` time, in *every* state since the build."
`s t` is the state after `t` events; one unit is `C · lg n ^ e`; the products are at most `1606 S`.  Difference to the text: none. -/
theorem lem_general_a_full : ∃ C e : ℕ, ∀ (n S T : ℕ) (a b α β : ℤ) (P : ℕ → Finset E.Pt), 1 ≤ S → History a b α β S T P → len (P 0) ≤ 800 * S → Fits n a b α β (P 0) →
    ∀ X, E.Lists T P X → let O := shortsAt n a b
    ∃ s : ℕ → _, s 0 = (O.build (win α β 0) (X 0)).val ∧ (O.build (win α β 0) (X 0)).cost ≤ C * lg n ^ e * ((P 0).card + 1) ∧
      (∀ t ≤ T, ∀ x z, α ≤ x → x ≤ z → z ≤ β → (O.read (s t) x z).val = ch (P t) (a, x) (b, z) ∧ (O.read (s t) x z).cost ≤ C * lg n ^ e) ∧
      ∀ t < T, ∃ (c : E.Pt) (add : Bool), IsEvent P t c add ∧ let r := O.event (s t) c add
        s (t + 1) = r.val.2.1 ∧ r.cost ≤ C * lg n ^ e * S ∧ r.val.2.2.length ≤ 1606 * S ∧
        ∀ x z, α ≤ x → x ≤ z → z ≤ β → (ch (P t) (a, x) (b, z) ≠ ch (P (t + 1)) (a, x) (b, z) ↔ ∃ B ∈ r.val.2.2, B.Row x ∧ B.Col z) := by
  classical
  obtain ⟨PS, R, sinv, good⟩ := short_parts
  obtain ⟨Q, hQ⟩ := unit_bound R 2 2
  obtain ⟨W, hW⟩ : Cheap fun n κ => PS.unit n κ + Q.unit n κ := by cheap
  refine ⟨W.c, W.e, fun n S T a b α β P hS hh hl hn X hX => ?_⟩
  obtain ⟨g0', g1', g2'⟩ := good S n a b
  obtain ⟨read, build, event⟩ := g0' hS
  have unit : W.unit n 0 = W.c * lg n ^ W.e := by rw [Price.unit, zero_add, mul_one]
  have le1 : PS.unit n 0 ≤ W.unit n 0 := (Nat.le_add_right _ _).trans (hW n 0)
  have le2 : R.unit (size n) 1 + 2 ≤ W.unit n 0 := by
    have h1 := hQ n; have h2 := hW n 0; have h3 := K3.unit_eq R (size n) 1
    beta_reduce at h2
    omega
  rw [← unit]
  have low := hX.low hh (k := 0) (by simpa using hl)
  have pts : ((win α β 0).pts (X 0) a b).length = (P 0).card := by rw [hX.pts hh, hX.length]
  obtain ⟨b1, -⟩ := build (win α β 0) (X 0) (hX 0 (Nat.zero_le _)).1 (hn.small hX hh) rfl (by rw [pts]; exact hn.points) low
  have b2 := g1' (win α β 0) (X 0) (hX 0 (Nat.zero_le _)).1 (hn.small hX hh) rfl low
  rw [pts] at b2
  rw [hX.pts hh] at b1 b2
  choose! cs ad g0 g1 g2 using fun t (ht : t < T) => hX.grew hh ht
  let s : ℕ → _ := fun t => Nat.rec (motive := fun _ => _) ((shortsAt n a b).build (win α β 0) (X 0)).val (fun t s => ((shortsAt n a b).event s (cs t) (ad t)).val.2.1) t
  have fit : ∀ t < T, Fit n (cs t).2 := fun t ht => ⟨hn.keys.1.trans (g1 t ht).1.le, (g1 t ht).2.trans hn.keys.2⟩
  have inv : ∀ t ≤ T, sinv S n a b (s t) (win α β 0) (X t) t := by
    intro t
    induction t with
    | zero => exact fun _ => b1
    | succ t ih => exact fun ht => (event (s t) _ (X t) t (X (t + 1)) (cs t) (ad t) (ih (by omega)) (lt_of_lt_of_le ht hh.few) (win_holds.2 (g1 t ht)) (fit t ht) (g2 t ht)).2.1
  refine ⟨s, rfl, b2.trans ?_, fun t ht x z h1 h2 h3 => ?_, fun t ht => ⟨cs t, ad t, g0 t ht, rfl, ?_⟩⟩
  · calc (P 0).card + 2 + R.unit (size n) 1 * ((P 0).card + 1) ≤ (R.unit (size n) 1 + 2) * ((P 0).card + 1) := by ring_nf; omega
      _ ≤ _ := Nat.mul_le_mul_right _ le2
  · have := read (s t) _ (X t) t (inv t ht) x z h2 (win_covers.2 ⟨h1, h3⟩)
    rw [hX.score hh ht] at this
    exact ⟨this.1, this.2.trans le1⟩
  · obtain ⟨-, -, e3, -, e5⟩ := event (s t) _ (X t) t (X (t + 1)) (cs t) (ad t) (inv t ht.le) (ht.trans_le hh.few) (win_holds.2 (g1 t ht)) (fit t ht) (g2 t ht)
    have e4 : ((shortsAt n a b).event (s t) (cs t) (ad t)).val.2.2.length ≤ 1606 * S :=
      g2' (s t) (win α β 0) (if ad t then X t else X (t + 1)) (if ad t then X (t + 1) else X t) (cs t) (ad t) t
        (by have := inv t ht.le; cases ad t <;> exact this) (ht.trans_le hh.few) (win_holds.2 (g1 t ht)) (fit t ht) (by have := g2 t ht; cases had : ad t <;> simpa [had] using this)
    refine ⟨e5.trans (Nat.mul_le_mul_right _ le1), e4, fun x z h1 h2 h3 => ?_⟩
    have := e3.1 x z h2 (win_covers.2 ⟨h1, h3⟩)
    cases had : ad t <;> simp only [had, Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> rw [hX.score hh ht.le, hX.score hh (t := t + 1) ht] at this
    · exact ⟨fun h => (this.1 (by exact_mod_cast h)).imp fun B q => ⟨q.1, q.2.2, q.2.1⟩, fun ⟨B, q1, q2, q3⟩ => by exact_mod_cast this.2 ⟨B, q1, q3, q2⟩⟩
    · exact ⟨fun h => (this.1 (by exact_mod_cast h.symm)).imp fun B q => ⟨q.1, q.2.2, q.2.1⟩, fun ⟨B, q1, q2, q3⟩ => by exact_mod_cast (this.2 ⟨B, q1, q3, q2⟩).symm⟩

end RangeLIS.PaperText.Below
