import RangeLIS.Curve.USReady

/-!
# The induction over the commands

**Paper:** `lem:joint`, `lem:layer-solvers`.

`Stepped`: what `start_spec`, `move_spec`, `set_spec` give at every command (values only; the hypotheses are in USReady.lean and, for one call, in `QHCallAll.lean`).  From it and `Calls`:

* `searched_later`: a later date without a command;
* `searched_event`: a birth, a generation that sees the event, or nothing;
* `searched_first`, `searched_next`: the first real family, and the next one;
* `searched_open`: an opening leaves all searches as they are.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake deskAt meaning)
open DynLIS.CubeOuter (Price)

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} (Z : Spec A) (Z' : Spec A') (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (κ₀ K : ℕ) (P : Price) (k D : ℕ) (g : Gen)

/-- The tale of `g` in the composition. -/
noncomputable abbrev labN : Lab := labOf (Φ := compose (withNames T₀ B) B) (sense (withNames T₀ B) B) Z Z' W r B κ₀ K P k D g

/-- **The values of the three programs at every command** until the late state `(k, D)`. -/
structure Stepped : Prop where
  start : ∀ m d c, r.cs[m]? = some (d, c) → m + 1 ≤ k → d ≤ D → ∀ π, (r.starts (m + 1)).getLast? = some π → ∀ g ∈ (meaning W r).G.V (r.I.loc W d), r.I.date W g.birth = d →
    let n := (startT (deskAt W r m) B r.φ.real π g d).val; (labN Z Z' W r κ₀ K P k D g).StIs g r.φ.real (keyOf π d) (keyOf π d) n ∧ n.π = π
  move : ∀ m v e, r.cs[m]? = some (v + 1, .event e) → m + 1 ≤ k → v + 1 ≤ D → r.φ.real = true → r.starts m ≠ [] → Searched Z Z' W r κ₀ K P k D m v → ∀ g ∈ (meaning W r).G.V (r.I.loc W (v + 1)), g.dom.Sees e.c.2 → r.I.date W g.birth ≤ v →
    ∀ s, (r.play W.seed m).searches g.name = some s → let n := (moveT (deskAt W r m) g (v + 1) e s).val; (labN Z Z' W r κ₀ K P k D g).StIs g true (keyBorn r W g) (2 * (v + 1)) n ∧ n.π = s.π
  set : ∀ m d L, r.cs[m]? = some (d, .expose L) → m + 1 ≤ k → d ≤ D → r.starts m ≠ [] → Searched Z Z' W r κ₀ K P k D m d → ∀ g ∈ (meaning W r).G.V (r.I.loc W d),
    ∀ s, (r.play W.seed m).searches g.name = some s → let n := (setT (deskAt W r m) g d (Comp.cutting L g) s).val; (labN Z Z' W r κ₀ K P k D g).StIs g true (keyBorn r W g) (2 * d + 1) n ∧ n.π = d

variable {Z Z' W r κ₀ K P k D g} {m d s k₁ k₂ D₁ D₂ w : ℕ}

theorem upto_at {A₀ : Maker} {Z₀ : Spec A₀} {r : Script A₀} {S : ℕ} (hr : r.Right Z₀ W S κ₀) {c : Cmd A₀.Cap} (hm : r.cs[m]? = some (d, c)) : r.Upto (m + 1) d := by
  cases hc : c.change with
  | true => exact change_at hr hc hm
  | false =>
    cases c with
    | event e =>
      obtain ⟨v, rfl, h1, h2, -⟩ := event_file hr hm
      have := (List.getElem?_eq_some_iff.1 hm).1
      exact (event_at hr (k := r.cs.length) (D := r.now) ⟨⟨le_rfl, hr.span.1, le_rfl⟩, fun c hc => (hr.inside c (List.mem_of_mem_take hc)).2, fun c hc => by simp at hc⟩ this hm).1
    | expose _ => simp [Cmd.change] at hc
    | open_ _ _ => simp [Cmd.change] at hc

theorem keyAt_last {A₀ : Maker} {r : Script A₀} {π : ℕ} (h : (r.starts k).getLast? = some π) : keyAt r k D = keyOf π D := by
  unfold keyAt keyOf
  rw [h]
  by_cases c : D = π
  · rw [if_pos (by rw [c]), if_pos c]
  · rw [if_neg (fun e => c (Option.some.inj e).symm), if_neg c, Nat.add_zero]

theorem keyAt_half {A₀ : Maker} (r : Script A₀) (k D : ℕ) : keyAt r k D / 2 = D := by unfold keyAt; split_ifs <;> omega

theorem starts_event {A₀ : Maker} {r : Script A₀} {e : Ev} (hm : r.cs[m]? = some (d, .event e)) : r.starts (m + 1) = r.starts m := by
  unfold Script.starts
  rw [List.take_add_one, hm]
  simp [Cmd.change]

theorem starts_change {A₀ : Maker} {r : Script A₀} {c : Cmd A₀.Cap} (hc : c.change = true) (hm : r.cs[m]? = some (d, c)) : r.starts (m + 1) = r.starts m ++ [d] := by
  unfold Script.starts
  rw [List.take_add_one, hm]
  simp [hc]

/-- Born, and in use, at the date of the birth. -/
theorem born_in (h : (meaning W r).G.Good w) (hD : r.I.D₀ ≤ D₁) (hs : s ≤ r.I.loc W D₁) (hg : g ∈ (meaning W r).G.V s) : g ∈ (meaning W r).G.V (r.I.loc W (r.I.date W g.birth)) ∧ r.I.D₀ ≤ r.I.date W g.birth ∧ r.I.date W g.birth ≤ D₁ := by
  obtain ⟨⟨a1, a2⟩, a3, a4, -⟩ := life_ends (I := r.I) (W := W) h hD hs hg
  exact ⟨by rw [a2]; exact h.since hg le_rfl (h.birth_le hg), a1, a3.trans a4⟩

section
variable (hG : (meaning W r).G.Good w)
include hG

/-- A generation is born before its last date in use. -/
theorem born_use (hD : r.I.D₀ ≤ D₁) (hle : D₁ ≤ D) (hs : s ≤ r.I.loc W D₁) (hg : g ∈ (meaning W r).G.V s) : r.I.date W g.birth ≤ (labN Z Z' W r κ₀ K P k D g).L := by
  obtain ⟨b1, b2, b3⟩ := born_in hG hD hs hg
  exact le_useOf hG b2 (b3.trans hle) b1

/-- The first key is not after the present one. -/
theorem born_key {S : ℕ} {Z₀ : Spec (composeMake (withNames T₀ B) B N A A')} (hr : r.Right Z₀ W S κ₀) (h : r.Upto k₁ D₁) (hle : D₁ ≤ D) (hs : s ≤ r.I.loc W D₁) (hg : g ∈ (meaning W r).G.V s) (has : Has r W k₁ g) :
    keyBorn r W g ≤ min (keyAt r k₁ D₁) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1) := by
  obtain ⟨b1, b2, b3⟩ := born_in hG h.le.2.1 hs hg
  have b4 := born_use (Z := Z) (Z' := Z') (κ₀ := κ₀) (K := K) (P := P) (k := k) hG h.le.2.1 hle hs hg
  have q := keyAt_half r k₁ D₁
  have e : keyBorn r W g ≤ 2 * r.I.date W g.birth + 1 := by unfold keyBorn; split_ifs <;> omega
  refine le_min ?_ (e.trans (by omega))
  rcases b3.eq_or_lt with c | c
  · unfold keyBorn
    split_ifs with t
    · unfold Has at has
      rw [if_pos t.1] at has
      obtain ⟨π, hπ⟩ : ∃ π, (r.starts k₁).getLast? = some π := ⟨_, List.getLast?_eq_some_getLast has⟩
      obtain ⟨i, hi, c', e', -⟩ := mem_starts.1 (List.mem_of_getLast? hπ)
      have h1 := past_at h hi e'
      have h2 := (hr.inside _ (List.mem_of_getElem? e')).1
      rw [keyAt_last hπ]
      unfold keyOf
      simp only at h1 h2
      rw [if_pos (by omega)]; omega
    · omega
  · omega

/-- **Nothing happens for `g`** between two states. -/
theorem move_on {S : ℕ} {Z₀ : Spec (composeMake (withNames T₀ B) B N A A')} (hr : r.Right Z₀ W S κ₀) (ok : (labN Z Z' W r κ₀ K P k D g).Ok g P) (h : r.Upto k₁ D₁) (hle : D₁ ≤ D) (hs : s ≤ r.I.loc W D₁) (hg : g ∈ (meaning W r).G.V s) (has : Has r W k₁ g) {n : St}
    (is : (labN Z Z' W r κ₀ K P k D g).StIs g r.φ.real (keyBorn r W g) (min (keyAt r k₁ D₁) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1)) n) (hk : keyAt r k₁ D₁ ≤ keyAt r k₂ D₂)
    (no : r.φ.real = true → ∀ C ∈ g.terms, ∀ v, D₁ ≤ v → v < D₂ → v < (labN Z Z' W r κ₀ K P k D g).L → r.I.seen W C.dom v = 0)
    (hΦ : r.φ.real = true → ∀ C ∈ g.terms, ∀ κ, keyAt r k₁ D₁ < κ → κ ≤ keyAt r k₂ D₂ → κ ≤ 2 * (labN Z Z' W r κ₀ K P k D g).L + 1 → SameOn C.dom r.φ ((labN Z Z' W r κ₀ K P k D g).Φ C κ) ((labN Z Z' W r κ₀ K P k D g).Φ C (keyAt r k₁ D₁))) :
    (labN Z Z' W r κ₀ K P k D g).StIs g r.φ.real (keyBorn r W g) (min (keyAt r k₂ D₂) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1)) n := by
  have q := keyAt_half r k₁ D₁
  have q' := keyAt_half r k₂ D₂
  have b0 := born_key (Z := Z) (Z' := Z') (K := K) (P := P) (k := k) hG hr h hle hs hg has
  have bu : (labN Z Z' W r κ₀ K P k D g).u ≤ keyBorn r W g / 2 := by show r.I.date W g.birth ≤ _; unfold keyBorn; split_ifs <;> omega
  rcases le_or_gt (keyAt r k₁ D₁) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1) with c | c
  · rw [min_eq_left c] at is b0
    exact is.wait ok bu b0 (le_min hk c) (by omega) (fun hr' C hC v v1 v2 => no hr' C hC v (by omega) (by omega) (by omega)) fun hr' C hC κ κ1 κ2 => hΦ hr' C hC κ κ1 (κ2.trans (min_le_left _ _)) (κ2.trans (min_le_right _ _))
  · rw [min_eq_right c.le] at is
    rw [min_eq_right (c.le.trans hk)]; exact is

end

end RangeLIS.Curve.Quest
