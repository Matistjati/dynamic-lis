import RangeLIS.Curve.TKitServe

/-!
# T5 for a group of the induction: `kit_services`

**Paper:** `lem:dates`.

`Services.Good` for `kitServices`, at the present date `D`: the history is stopped at the reading `loc D` of the clock.
Used: the logs (`LogKit.Good`), and for every generation until `D` its terms (`AllTerms`): `HighTerm.stay` for the high cells, `FlatTerm.across` for the others.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)

theorem sure_congr {D D' : Mat} : ∀ {L : List Box} {V : List (Option ℤ)}, List.Forall₂ (Sure D) L V → (∀ b ∈ L, ∀ x j, b.Has x j → x ≤ j → D x j = D' x j) → List.Forall₂ (Sure D') L V
  | _, _, .nil, _ => .nil
  | _, _, .cons h H, e => .cons (fun c hc x j hx hj => (e _ List.mem_cons_self x j hx hj).symm.trans (h c hc x j hx hj)) (sure_congr H fun b hb => e b (List.mem_cons_of_mem _ hb))

/-- A box inside a term has its pairs in the term. -/
theorem within_has {b C : Box} (h : b.Within C) {x j : ℤ} (hx : b.Has x j) : C.Has x j := by
  unfold Box.Within at h; unfold Box.Has at hx ⊢; omega

variable {B : ℕ} {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {L : LogKit} {D now w : ℕ} {g : Gen} {C : Term} {P₁ : Price}

/-- What is known of the group at the present date `D`. -/
structure Scene (B : ℕ) (N : Num) (K : ℕ) (W : Truth) (I : Place) (M : Meaning) (Y : Depth) (L : LogKit) (T : TermKit) (D now w : ℕ) : Prop where
  truth : W.Ok B
  place : I.Ok W
  shows : Shows W I M.G now
  dates : I.D₀ ≤ D ∧ D ≤ now
  good : M.G.Good w
  log : L.Good K W I M D
  terms : ∀ s ≤ I.loc W D, ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, if T.high C then HighTerm N K W I M Y T D g C else FlatTerm K W I M T D g C

/-- The life of a generation that is in use at the reading `s`, in dates. -/
theorem Scene.life (h : Scene B N K W I M Y L T D now w) {s : ℕ} (hs : s ≤ I.loc W D) (hg : g ∈ M.G.V s) : (I.D₀ ≤ I.date W g.birth ∧ I.date W g.birth ≤ I.date W s) ∧ I.date W s ≤ I.until_ W M.G g D ∧ I.until_ W M.G g D ≤ D := by
  have hb := h.good.birth_le hg
  obtain ⟨a1, a2, a3⟩ := Place.date_spec (I := I) (W := W) h.dates.1 (hb.trans hs)
  obtain ⟨b1, b2, b3⟩ := Place.date_spec (I := I) (W := W) h.dates.1 hs
  refine ⟨⟨a1, Place.date_mono h.dates.1 hb hs⟩, ?_⟩
  unfold Place.until_
  split_ifs with c
  · exact ⟨b2, le_rfl⟩
  · obtain ⟨v, e, h1, h2⟩ := h.good.ends_exists hs hg c
    rw [h.good.last_ends e h2]
    exact ⟨Place.date_mono h.dates.1 h1.le h2, (Place.date_spec h.dates.1 h2).2.1⟩

/-- A completed life ends at its closing date. -/
theorem Scene.until_eq (h : Scene B N K W I M Y L T D now w) {v : ℕ} (he : M.G.Ends g v) (hv : v ≤ I.loc W D) : I.until_ W M.G g D = I.date W v := by
  unfold Place.until_
  rw [if_neg (h.good.ends_out he hv), h.good.last_ends he hv]

/-- The raw change between the dates of two readings is the one of the stopped history. -/
theorem Scene.change (h : Scene B N K W I M Y L T D now w) {s v : ℕ} (hs : s ≤ I.loc W D) (hv : v ≤ I.loc W D) {x j : ℤ} (hx : M.G.d ≤ x) (hxj : x ≤ j) (hj : j ≤ M.G.e) :
    I.score W (I.date W s) x j - I.score W (I.date W v) x j = (M.G.stop (I.loc W D)).T s x j - (M.G.stop (I.loc W D)).T v x j := by
  obtain ⟨a1, a2, a3⟩ := Place.date_spec (I := I) (W := W) h.dates.1 hs
  obtain ⟨b1, b2, b3⟩ := Place.date_spec (I := I) (W := W) h.dates.1 hv
  obtain ⟨e1, e2⟩ := h.shows.ends
  rw [stop_score hs, stop_score hv, h.shows.raw a1 (a2.trans h.dates.2) ⟨e1 ▸ hx, hxj, e2 ▸ hj⟩, h.shows.raw b1 (b2.trans h.dates.2) ⟨e1 ▸ hx, hxj, e2 ▸ hj⟩, a3, b3]

/-- The events on a term between the dates of two readings. -/
theorem Scene.count (h : Scene B N K W I M Y L T D now w) {r : ℕ} (hg : g ∈ M.G.V r) (hC : C ∈ g.terms) {s v : ℕ} (hsv : s ≤ v) (hv : v ≤ I.loc W D) :
    evs (I.seen W C.dom) (I.date W s) (I.date W v) = (M.G.stop (I.loc W D)).count C.dom s v := by
  obtain ⟨a1, a2, a3⟩ := Place.date_spec (I := I) (W := W) h.dates.1 (hsv.trans hv)
  obtain ⟨b1, b2, b3⟩ := Place.date_spec (I := I) (W := W) h.dates.1 hv
  obtain ⟨-, r1, r2⟩ := term_range h.good hg hC
  obtain ⟨e1, e2⟩ := h.shows.ends
  rw [stop_count _ hv, h.shows.count_evs ⟨e1 ▸ r1, e2 ▸ r2⟩ a1 (Place.date_mono h.dates.1 hsv hv) (b2.trans h.dates.2), a3, b3]

/-- `Tests` from a run between two dates; `extra`: the reads of the logs. -/
theorem tests_of {n κ φ p k extra : ℕ} {f f' : List Box → Steps (List (Option ℤ))} {R : Box} {D D' : Mat}
    (h : ∀ Bs : List Box, Bs.length ≤ n → Ordered Bs → (∀ b ∈ Bs, b.Proper ∧ b.Within R) → List.Forall₂ (Sure D) Bs (f Bs).val ∧ (f Bs).val.countP Option.isNone ≤ φ * k ∧ (f Bs).cost + extra ≤ κ * (Bs.length + 1 + p + k))
    (e : ∀ Bs, (f' Bs).val = (f Bs).val ∧ (f' Bs).cost ≤ (f Bs).cost + extra) (hD : ∀ x j, R.Has x j → x ≤ j → D x j = D' x j) : Tests n f' R D' κ φ p k := by
  intro Bs h1 h2 h3
  obtain ⟨a1, a2, a3⟩ := h Bs h1 h2 h3
  obtain ⟨e1, e2⟩ := e Bs
  rw [e1]
  exact ⟨sure_congr a1 fun b hb x j hx hj => hD x j (within_has (h3 b hb).2 hx) hj, a2, e2.trans a3⟩

/-- One reading of T5 covers one reading of the terms. -/
theorem sideK_ge (P₁ : Price) (a n K : ℕ) : 6 * K + 8 ≤ sideK P₁ a n K := by unfold sideK; omega

/-- **The services of T5 for a group of the induction.** -/
theorem kit_services (h₁ : AcrossGood P₁) (h : Scene B N K W I M Y L T D now w) {n : ℕ} (hn : W.n ≤ n) :
    (kitServices L T).Good (M.G.stop (I.loc W D)) n (sideK P₁ W.n n K) (sideF K) M.PC := by
  have k0 := sideK_ge P₁ W.n n K
  have k1 : K ≤ sideK P₁ W.n n K := by omega
  obtain ⟨Q, ⟨q1, q2, q3, q4⟩, l1, l2, l3, l4⟩ := h.log.log
  rw [q1] at l1; rw [q2] at l2; rw [q3] at l3; rw [q4] at l4
  have hG := h.good
  -- the date of a reading
  have dt : ∀ s ≤ I.loc W D, (L.date s).val = I.date W s ∧ (L.date s).cost ≤ K := h.log.date
  refine ⟨fun s => ⟨(l1 s).1, (l1 s).2.trans (Nat.mul_le_mul_right _ k1)⟩, fun s t g a b => ⟨(l2 s t g a b).1, (l2 s t g a b).2.1, (l2 s t g a b).2.2.trans k1⟩,
    fun s g y a => ⟨(l3 s g y a).1, (l3 s g y a).2.trans (Nat.mul_le_mul_right _ k1)⟩, fun g v a b b1 b2 => ⟨(l4 g v a b b1 b2).1, (l4 g v a b b1 b2).2.1, (l4 g v a b b1 b2).2.2.trans k1⟩, ?_, ?_⟩
  · -- backwards from the retirement
    intro g v s C he hb hs hC
    obtain ⟨v1, v2, v3, v4⟩ := stop_ends hG he
    have v2' := v2
    obtain ⟨r, rfl, r1, r2⟩ := v2'
    have hr : r ≤ I.loc W D := by omega
    have r1' : g ∈ (M.G.stop (I.loc W D)).V r := by show g ∈ M.G.V (min r _); rwa [min_eq_left hr]
    -- the closing date is found
    have st : (L.stop g L.now).val = some (r + 1) := by
      rw [h.log.now]
      obtain ⟨s1, s2, -⟩ := l2 r (I.loc W D) g hr r1'
      cases hv : (L.stop g (I.loc W D)).val with
      | none => exact absurd (s2 hv) (by show g ∉ M.G.V (min _ _); rwa [min_self])
      | some v' => rw [(h.good.stop (I.loc W D)).ends_unique (s1 v' hv).2 he]
    have sc : (L.stop g L.now).cost ≤ K := by rw [h.log.now]; exact (l2 r (I.loc W D) g hr r1').2.2
    obtain ⟨d1, d2⟩ := dt (r + 1) v1
    obtain ⟨d3, d4⟩ := dt s (hs.trans v1)
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := h.life hr r1
    have un := h.until_eq v2 v1
    have hbs : I.date W g.birth ≤ I.date W s := Place.date_mono h.dates.1 hb (hs.trans v1)
    have hsv : I.date W s ≤ I.date W (r + 1) := Place.date_mono h.dates.1 hs v1
    have sS : I.Serving W M.G g D (I.date W s) := ⟨hbs, un ▸ hsv⟩
    have sV : I.Serving W M.G g D (I.date W (r + 1)) := ⟨hbs.trans hsv, un ▸ le_rfl⟩
    obtain ⟨-, r3, r4⟩ := term_range hG r1 hC
    have hD : ∀ x j, C.dom.Has x j → x ≤ j → I.score W (I.date W s) x j - I.score W (I.date W (r + 1)) x j = (M.G.stop (I.loc W D)).T s x j - (M.G.stop (I.loc W D)).T (r + 1) x j := fun x j hx hj => by
      unfold Box.Has at hx
      exact h.change (hs.trans v1) v1 (by omega) hj (by omega)
    have ct := h.count r1 hC hs v1
    have tm := h.terms r hr g r1 C hC
    by_cases c : T.high C = true
    · rw [if_pos c] at tm
      have key := tm.side_tests h₁ h.truth h.place true (fun _ => v3) (hbs.trans (sS.2)) sS hn
      have ea : I.endAt W M.G g D true = I.date W (r + 1) := un
      rw [ea] at key
      dsimp only at key
      rw [min_eq_right hsv, max_eq_left hsv, ct] at key
      refine tests_of (f := T.sideT C true (I.date W (r + 1)) (I.date W s)) (extra := 5 * K + 6) (fun Bs b1 b2 b3 => ?_) (fun Bs => ?_) hD
      · obtain ⟨a1, a2, a3⟩ := key Bs b1 b2 b3
        exact ⟨a1, a2, by rw [← Nat.add_assoc]; exact a3⟩
      · simp only [kitServices, val_bind, cost_bind, st, Option.getD_some, d1, d3, c, ite_true]
        exact ⟨trivial, by omega⟩
    · rw [if_neg c] at tm
      have ac := (tm.across _ _ sS hsv sV).neg (D' := onF (fun x j => x ≤ j) fun x j => I.score W (I.date W s) x j - I.score W (I.date W (r + 1)) x j) fun x j => by unfold onF; split_ifs <;> ring
      have ce : ∑ u ∈ Finset.Ico (I.date W s) (I.date W (r + 1)), I.seen W C.dom u = (M.G.stop (I.loc W D)).count C.dom s (r + 1) := ct
      rw [ce] at ac
      have ts := flat_tests (n := n) (κ₂ := 2 * K + 2) ac (by omega) (by omega)
      refine tests_of (f := (T.across C (I.date W s) (I.date W (r + 1))).neg.test) (extra := 3 * K) (fun Bs b1 b2 b3 => ?_) (fun Bs => ?_) hD
      · obtain ⟨a1, a2, a3⟩ := ts Bs b1 b2 b3
        refine ⟨a1, a2.trans (Nat.mul_le_mul_right _ (by unfold sideF; omega)), ?_⟩
        have z1 : 1 ≤ Bs.length + 1 + M.PC C + (M.G.stop (I.loc W D)).count C.dom s (r + 1) := by omega
        calc _ ≤ (2 * K + 2) * (Bs.length + 1 + M.PC C + (M.G.stop (I.loc W D)).count C.dom s (r + 1)) + 3 * K * (Bs.length + 1 + M.PC C + (M.G.stop (I.loc W D)).count C.dom s (r + 1)) := Nat.add_le_add a3 (Nat.le_mul_of_pos_right _ z1)
          _ = (5 * K + 2) * (Bs.length + 1 + M.PC C + (M.G.stop (I.loc W D)).count C.dom s (r + 1)) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      · simp only [kitServices, val_bind, cost_bind, st, Option.getD_some, d1, d3, c, ite_false, Bool.false_eq_true]
        exact ⟨trivial, by omega⟩
  · -- forward from the birth
    intro g s C hg hC
    have hg' : g ∈ M.G.V (min s (I.loc W D)) := hg
    have hm : min s (I.loc W D) ≤ I.loc W D := min_le_right _ _
    set m := min s (I.loc W D) with hmd
    have bs := hG.birth_le hg'
    obtain ⟨d1, d2⟩ := dt g.birth (bs.trans hm)
    obtain ⟨d3, d4⟩ := dt m hm
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := h.life hm hg'
    have sS : I.Serving W M.G g D (I.date W m) := ⟨f2, f3⟩
    have sB : I.Serving W M.G g D (I.date W g.birth) := ⟨le_rfl, f2.trans f3⟩
    obtain ⟨-, r3, r4⟩ := term_range hG hg' hC
    have e1 : (M.G.stop (I.loc W D)).T s = (M.G.stop (I.loc W D)).T m := by rw [stop_score hm]; rfl
    have hD : ∀ x j, C.dom.Has x j → x ≤ j → I.score W (I.date W m) x j - I.score W (I.date W g.birth) x j = (M.G.stop (I.loc W D)).T s x j - (M.G.stop (I.loc W D)).T g.birth x j := fun x j hx hj => by
      unfold Box.Has at hx
      rw [e1]
      exact h.change hm (bs.trans hm) (by omega) hj (by omega)
    have ct := h.count hg' hC bs hm
    have cl : (M.G.stop (I.loc W D)).count C.dom g.birth m ≤ (M.G.stop (I.loc W D)).count C.dom g.birth s := History.count_mono _ _ le_rfl (min_le_left _ _)
    have tm := h.terms m hm g hg' C hC
    by_cases c : T.high C = true
    · rw [if_pos c] at tm
      have key := tm.side_tests h₁ h.truth h.place false (fun x => by cases x) (f2.trans f3) sS hn
      have ea : I.endAt W M.G g D false = I.date W g.birth := rfl
      rw [ea] at key
      dsimp only at key
      rw [min_eq_left f2, max_eq_right f2, ct] at key
      refine tests_of (f := T.sideT C false (I.date W g.birth) (I.date W m)) (extra := 5 * K + 6) (fun Bs b1 b2 b3 => ?_) (fun Bs => ?_) hD
      · obtain ⟨a1, a2, a3⟩ := key Bs b1 b2 b3
        exact ⟨a1, a2.trans (Nat.mul_le_mul_left _ cl), by rw [← Nat.add_assoc]; exact a3.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left cl _))⟩
      · simp only [kitServices, val_bind, cost_bind, h.log.now, ← hmd, d1, d3, c, ite_true]
        exact ⟨trivial, by omega⟩
    · rw [if_neg c] at tm
      have ac := tm.across _ _ sB f2 sS
      have ce : ∑ u ∈ Finset.Ico (I.date W g.birth) (I.date W m), I.seen W C.dom u = (M.G.stop (I.loc W D)).count C.dom g.birth m := ct
      dsimp only at ac
      rw [ce] at ac
      have ts := flat_tests (n := n) (κ₂ := 2 * K + 2) ac (by omega) (by omega)
      refine tests_of (f := (T.across C (I.date W g.birth) (I.date W m)).test) (extra := 3 * K) (fun Bs b1 b2 b3 => ?_) (fun Bs => ?_) hD
      · obtain ⟨a1, a2, a3⟩ := ts Bs b1 b2 b3
        refine ⟨a1, a2.trans (Nat.mul_le_mul (by unfold sideF; omega) cl), ?_⟩
        have z1 : 1 ≤ Bs.length + 1 + M.PC C + (M.G.stop (I.loc W D)).count C.dom g.birth m := by omega
        calc _ ≤ (2 * K + 2) * (Bs.length + 1 + M.PC C + (M.G.stop (I.loc W D)).count C.dom g.birth m) + 3 * K * (Bs.length + 1 + M.PC C + (M.G.stop (I.loc W D)).count C.dom g.birth m) := Nat.add_le_add a3 (Nat.le_mul_of_pos_right _ z1)
          _ = (5 * K + 2) * (Bs.length + 1 + M.PC C + (M.G.stop (I.loc W D)).count C.dom g.birth m) := by ring
          _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
      · simp only [kitServices, val_bind, cost_bind, h.log.now, ← hmd, d1, d3, c, ite_false, Bool.false_eq_true]
        exact ⟨trivial, by omega⟩

end RangeLIS.Curve.Ind
