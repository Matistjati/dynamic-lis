import RangeLIS.Short.OldRowText
import RangeLIS.Curve.RTurned
import RangeLIS.Curve.RBSolo

/-!
# Old rows: where the old state comes from

**Paper (short proof):** `lem:old-row`: "a live maximum of lem:live for each `F°_i`" and direct reads.

* `old_good_live`: live maxima (`BelowHalf/LiveDefs.lean`) with right initial functions give an `Old.Good`.
* `old_good_picks`: the initial functions from a range selector for each input (`soloBase`), so nothing is built before a request.
* `old_good_exists`: **the hypothesis `Old.Good` of lem:old-row can be satisfied** for all ordered `F°`, `σ°`.  Here the selectors are only numbers that exist, not programs.
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Mat Rising Shape)
open RangeLIS.BelowHalf.Dual (Base Roots Is ReadsMat start liveGood)
open RangeLIS.Curve (full Entry Solver live live_solver soloBase soloGood Pick₂ Winners feas_full)
open RangeLIS.Curve.High (First exists_first)
open RangeLIS.Curve.Text (L unit_le lg_le_L)
open DynLIS.CubeOuter (Price lg)

/-- The old state from live maxima with the initial functions `B i`. -/
def oldLive (B : ℤ → Base) (F S : Entry) : Old Roots := ⟨fun i => live (B i) S, fun i => start (B i), F, S⟩

theorem Solver.Good.mono' {σ : Type} {O : Solver σ} {S : Shape} {M : Mat} {κ κ' : ℕ} {I : σ → (ℤ → ℤ) → Prop} (h : O.Good S M κ I) (l : κ ≤ κ') : O.Good S M κ' I where
  ask s w G a b j c := by obtain ⟨h1, h2, h3, h4⟩ := h.ask s w G a b j c; exact ⟨h1, h2, h3, h4.trans l⟩
  shift s w a up v v' := ⟨(h.shift s w a up v v').1, (h.shift s w a up v v').2.trans l⟩

theorem Old.Good.mono {τ : Type} {E : Old τ} {r0 r1 c0 c1 i0 i1 : ℤ} {F S : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {κ κ' : ℕ} (h : E.Good r0 r1 c0 c1 i0 i1 F S I κ) (l : κ ≤ κ') : E.Good r0 r1 c0 c1 i0 i1 F S I κ' where
  live i a b := Solver.Good.mono' (h.live i a b) l
  start i a b := ⟨(h.start i a b).1, (h.start i a b).2.trans l⟩
  F i s a b c d := ⟨(h.F i s a b c d).1, (h.F i s a b c d).2.trans l⟩
  S s z a b c d := ⟨(h.S s z a b c d).1, (h.S s z a b c d).2.trans l⟩

theorem readsMono {C : BelowHalf.Store.Cold} {κ κ' : ℕ} {lo hi : ℤ} {f : ℤ → ℤ} (h : C.Reads κ lo hi f) (l : κ ≤ κ') : C.Reads κ' lo hi f :=
  ⟨h.val, fun i a b => (h.cost i a b).trans l, fun x y a b c => (h.least_cost x y a b c).trans l⟩

theorem baseMono {B : Base} {κ κ' : ℕ} {S : Shape} {M : Mat} {b G g u : ℤ → ℤ} (h : B.Good κ S M b G g u) (l : κ ≤ κ') : B.Good κ' S M b G g u :=
  { h with
    adm := fun z a => ⟨(h.adm z a).1, (h.adm z a).2.trans l⟩
    coldB := readsMono h.coldB l
    coldG := readsMono h.coldG l
    coldU := readsMono h.coldU l
    coldZ := ⟨readsMono h.coldZ.1 l, h.coldZ.2⟩ }

theorem leastOfFirst {q q' : ℤ} {f : ℤ → ℤ} {x : ℤ} (h : First q q' f x) : IsLeast (Winners q q' f) x := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨h1, h2⟩, fun y hy => h3 y ⟨hy.1, hy.2⟩⟩

/-- **Live maxima are a right old state.** -/
theorem old_good_live {B : ℤ → Base} {F S : Entry} {F₀ S₀ : Mat} {G g u : ℤ → ℤ → ℤ} {r0 r1 c0 c1 i0 i1 : ℤ} {n κ : ℕ} (h1 : r1 - r0 ≤ n) (h2 : c1 - c0 ≤ n)
    (hB : ∀ i, i0 ≤ i → i ≤ i1 → (B i).Good κ (full r0 r1 c0 c1) S₀ (F₀ i) (G i) (g i) (u i)) (hF : F.Reads (full i0 i1 r0 r1) F₀ κ) (hS : S.Reads (full r0 r1 c0 c1) S₀ κ) :
    (oldLive B F S).Good r0 r1 c0 c1 i0 i1 F₀ S₀ (fun i R w => ∃ G', Is (B i) (full r0 r1 c0 c1) (F₀ i) (G i) (g i) (u i) R S₀ w G') (liveGood.1.unit n κ + κ) := by
  have dims : ∀ i, i0 ≤ i → i ≤ i1 → (B i).hi - (B i).lo ≤ n ∧ (B i).x1 - (B i).x0 ≤ n := fun i a b => by
    have s := (hB i a b).shape
    have e := (hB i a b).begins
    simp only [full, Base.shape, Shape.mk.injEq] at s
    simp only [full] at e
    omega
  refine ⟨fun i a b => ?_, fun i a b => ?_, fun i s a b c d => ?_, fun s z a b c d => ?_⟩
  · exact Solver.Good.mono' (live_solver liveGood.2 (hB i a b) (dims i a b).1 (dims i a b).2 hS) (Nat.le_add_right _ _)
  · obtain ⟨q1, q2⟩ := (liveGood.2 n κ (B i) _ _ _ _ _ _ (hB i a b) (dims i a b).1 (dims i a b).2).1
    exact ⟨⟨_, q1⟩, q2.trans ((DynLIS.CubeBlock.K3.unit_mono _ le_rfl (Nat.zero_le _)).trans (Nat.le_add_right _ _))⟩
  · obtain ⟨q1, q2⟩ := hF i s (feas_full.2 ⟨⟨a, b⟩, c, d⟩); exact ⟨q1, q2.trans (Nat.le_add_left _ _)⟩
  · obtain ⟨q1, q2⟩ := hS s z (feas_full.2 ⟨⟨a, b⟩, c, d⟩); exact ⟨q1, q2.trans (Nat.le_add_left _ _)⟩

/-- **The same from a range selector `C i` for each input**: the best row among `q … q'` at a column. -/
theorem old_good_picks (a : ℕ) : ∃ a', ∀ (n : ℕ) (r0 r1 c0 c1 i0 i1 : ℤ) (C : ℤ → Pick₂) (F S : Entry) (F₀ S₀ : Mat), r0 ≤ r1 → r1 - r0 ≤ n → c0 ≤ c1 → c1 - c0 ≤ n → Rising (full r0 r1 c0 c1) S₀ →
    F.Reads (full i0 i1 r0 r1) F₀ (L n ^ a) → S.Reads (full r0 r1 c0 c1) S₀ (L n ^ a) →
    (∀ i j q q', i0 ≤ i → i ≤ i1 → c0 ≤ j → j ≤ c1 → r0 ≤ q → q ≤ q' → q' ≤ r1 → IsLeast (Winners q q' fun p => F₀ i p + S₀ p j) (C i j q q').val.1 ∧ (C i j q q').cost ≤ L n ^ a) →
    ∃ I, (oldLive (fun i => soloBase (C i) (F i) S r0 r1 c0 c1) F S).Good r0 r1 c0 c1 i0 i1 F₀ S₀ I (L n ^ a') := by
  obtain ⟨P, hP⟩ := soloGood
  obtain ⟨β, hβ⟩ : ∃ β, β = P.c + P.e + a + 1 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = liveGood.1.c + liveGood.1.e + (β + a) + 1 := ⟨_, rfl⟩
  refine ⟨γ + β + a + 1, fun n r0 r1 c0 c1 i0 i1 C F S F₀ S₀ h1 h2 h3 h4 hS rF rS hC => ?_⟩
  have six := Curve.Text.six_le n
  have p : ∀ k, 1 ≤ L n ^ k := fun k => Nat.pow_pos (by omega)
  have u : P.unit n (L n ^ a) ≤ L n ^ β := hβ ▸ unit_le P (lg_le_L n) le_rfl
  have l1 : P.unit n (L n ^ a) ≤ L n ^ (β + a) := u.trans (Curve.Text.pow_mono n (by omega))
  have l2 : L n ^ a ≤ L n ^ (β + a) := Curve.Text.pow_mono n (by omega)
  choose! G g w hB using fun (i : ℤ) (h : i0 ≤ i ∧ i ≤ i1) => hP n (L n ^ a) r0 r1 c0 c1 (C i) (F i) S (F₀ i) S₀ h1 h2 h3 h4 hS
    (fun p a b => rF i p (feas_full.2 ⟨h, a, b⟩)) rS fun j q q' a b c d e => hC i j q q' h.1 h.2 a b c d e
  have key := old_good_live (κ := L n ^ (β + a)) (i0 := i0) (i1 := i1) (F := F) (S := S) h2 h4 (fun i a b => baseMono (hB i ⟨a, b⟩) l1)
    (fun z x f => ⟨(rF z x f).1, (rF z x f).2.trans l2⟩) (fun z x f => ⟨(rS z x f).1, (rS z x f).2.trans l2⟩)
  refine ⟨_, key.mono ?_⟩
  have k1 : liveGood.1.unit n (L n ^ (β + a)) ≤ L n ^ γ := hγ ▸ unit_le _ (lg_le_L n) le_rfl
  have k2 : L n ^ γ ≤ L n ^ (γ + β + a) := Curve.Text.pow_mono n (by omega)
  have k3 : L n ^ (β + a) ≤ L n ^ (γ + β + a) := Curve.Text.pow_mono n (by omega)
  have k4 : 6 * L n ^ (γ + β + a) ≤ L n ^ (γ + β + a + 1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ six
  omega

/-- **`Old.Good` can be satisfied**, for all ordered old profiles and scores. -/
theorem old_good_exists : ∃ a, ∀ (n : ℕ) (r0 r1 c0 c1 i0 i1 : ℤ) (F₀ S₀ : Mat), r0 ≤ r1 → r1 - r0 ≤ n → c0 ≤ c1 → c1 - c0 ≤ n → Rising (full r0 r1 c0 c1) S₀ →
    ∃ (E : Old Roots) (I : ℤ → Roots → (ℤ → ℤ) → Prop), E.Good r0 r1 c0 c1 i0 i1 F₀ S₀ I (L n ^ a) := by
  obtain ⟨a, h⟩ := old_good_picks 0
  refine ⟨a, fun n r0 r1 c0 c1 i0 i1 F₀ S₀ h1 h2 h3 h4 hS => ?_⟩
  have ex : ∀ i j q q' : ℤ, ∃ x, q ≤ q' → IsLeast (Winners q q' fun p => F₀ i p + S₀ p j) x := fun i j q q' => by
    by_cases c : q ≤ q'
    · obtain ⟨x, hx⟩ := exists_first c fun p => F₀ i p + S₀ p j
      exact ⟨x, fun _ => leastOfFirst hx⟩
    · exact ⟨0, fun d => absurd d c⟩
  choose x hx using ex
  obtain ⟨I, hI⟩ := h n r0 r1 c0 c1 i0 i1 (fun i j q q' => ⟨(x i j q q', 0), 0⟩) (fun i s => ⟨F₀ i s, 0⟩) (fun s z => ⟨S₀ s z, 0⟩) F₀ S₀ h1 h2 h3 h4 hS
    (fun _ _ _ => ⟨rfl, Nat.zero_le _⟩) (fun _ _ _ => ⟨rfl, Nat.zero_le _⟩) fun i j q q' _ _ _ _ _ hq _ => ⟨hx i j q q' hq, Nat.zero_le _⟩
  exact ⟨_, I, hI⟩

end RangeLIS.Short.OldRow
