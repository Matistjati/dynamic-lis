import RangeLIS.PaperText.FRouteMain

/-!
# Artificial inputs (a section of an earlier version of the text): Lemmas `lem:artificial`, `lem:drops`, `lem:input-change`

The slab is that of all slots, `(0,X]`, so `T(s,z) = tr P 0 X s z`.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P P' : Finset Pt} {X x₁ μ z₂ x z s : ℤ}

/-- "`q(s) = T(s,μ)` for `x₁ ≤ s ≤ μ`, `q(s) = 0` for `μ < s ≤ z₂`". -/
def qf (P : Finset Pt) (X μ s : ℤ) : ℤ := if s ≤ μ then (tr P 0 X s μ : ℤ) else 0

/-- Equation (artificial): `ω_x(s) = min(0, q(x) - q(s))`. -/
def art (q : ℤ → ℤ) (x s : ℤ) : ℤ := min 0 (q x - q s)

/-- "It does not increase with `s`". -/
theorem qf_anti {s s' : ℤ} (h : s ≤ s') : qf P X μ s' ≤ qf P X μ s := by
  unfold qf
  split_ifs
  · exact_mod_cast tr_mono_start h
  · omega
  · positivity
  · exact le_rfl

/-- "and in one step it falls by at most `1`". -/
theorem qf_step (s : ℤ) : qf P X μ (s - 1) ≤ qf P X μ s + 1 := by
  unfold qf
  split_ifs with h1 h2 h2
  · have := tr_unit_start (P := P) (a := 0) (b := X) (x := s - 1) (z := μ)
    rw [sub_add_cancel] at this; exact_mod_cast this
  · have : tr P 0 X (s - 1) μ = 0 := by
      have : s - 1 = μ := by omega
      rw [this]; exact tr_self
    rw [this]; simp
  · omega
  · omega

theorem art_of_ge {q : ℤ → ℤ} (h : q s ≤ q x) : art q x s = 0 := by unfold art; omega
theorem art_of_lt {q : ℤ → ℤ} (h : q x ≤ q s) : art q x s = q x - q s := by unfold art; omega

/-- **Lemma `lem:artificial`.**  "`max_{x₁ ≤ s ≤ z} (ω_x(s) + T(s,z)) = T(x,z)` for every `z ∈ [μ,z₂]`", for a start
`x ∈ [x₁,μ)`.  Difference: none. -/
theorem lem_artificial (hP : OneEach P) (hX : 0 ≤ X) (hx : x₁ ≤ x) (hxμ : x < μ) (hz : μ ≤ z) :
    out P 0 X x₁ (art (qf P X μ) x) z = ((tr P 0 X x z : ℤ) : WithBot ℤ) := by
  unfold out
  rw [maxW_eq_coe]
  refine ⟨⟨x, mem_Icc.2 ⟨hx, (hxμ.trans_le hz).le⟩, by rw [art_of_ge le_rfl]; simp⟩, fun s hs => ?_⟩
  rw [mem_Icc] at hs
  rcases lt_or_ge s x with h | h
  · rw [art_of_lt (qf_anti h.le)]
    have e1 : qf P X μ x = tr P 0 X x μ := by unfold qf; rw [ite_eq_left hxμ.le]
    have e2 : qf P X μ s = tr P 0 X s μ := by unfold qf; rw [ite_eq_left (h.trans hxμ).le]
    have := tr_cross (a := 0) (b := X) hP.slotInj hX h.le hxμ.le hz
    rw [e1, e2]; omega
  · rw [art_of_ge (qf_anti h)]
    have := tr_mono_start (P := P) (a := 0) (b := X) (z := z) h
    omega

/-- **Lemma `lem:drops`.**  "`ω_{x₁} = 0`.  For `x > x₁`: if `q(x) = q(x-1)`, then `ω_x = ω_{x-1}`.  If
`q(x) = q(x-1) - 1`, then `ω_x` is less by `1` than `ω_{x-1}` on `[x₁,x-1]` and equal to it elsewhere."
Difference: none (one of the two cases holds by `qf_step` and `qf_anti`). -/
theorem lem_drops : (∀ s, x₁ ≤ s → art (qf P X μ) x₁ s = 0) ∧ ∀ x, x₁ < x →
    (qf P X μ x = qf P X μ (x - 1) → art (qf P X μ) x = art (qf P X μ) (x - 1)) ∧
    (qf P X μ x = qf P X μ (x - 1) - 1 → ∀ s, x₁ ≤ s →
      art (qf P X μ) x s = bump (art (qf P X μ) (x - 1)) x₁ (x - 1) (-1) s) := by
  refine ⟨fun s hs => art_of_ge (qf_anti hs), fun x _ => ⟨fun h => ?_, fun h s hs => ?_⟩⟩
  · funext s; unfold art; rw [h]
  · unfold bump
    split_ifs with c
    · have := qf_anti (P := P) (X := X) (μ := μ) c.2
      rw [art_of_lt (by omega), art_of_lt this]; omega
    · have h1 : x ≤ s := by omega
      have := qf_anti (P := P) (X := X) (μ := μ) h1
      rw [art_of_ge this, art_of_ge (by omega)]

/-- One of the two cases of `lem_drops` holds. -/
theorem drop_or (x : ℤ) : qf P X μ x = qf P X μ (x - 1) ∨ qf P X μ x = qf P X μ (x - 1) - 1 := by
  have h1 := qf_step (P := P) (X := X) (μ := μ) x
  have h2 := qf_anti (P := P) (X := X) (μ := μ) (show x - 1 ≤ x by omega)
  omega

/-- Lemma `lem:input-change` for any `q` that does not increase, before and after the change. -/
theorem input_change {q q' : ℤ → ℤ} {u v τ : ℤ} (h1 : ∀ s s', x₁ ≤ s → s ≤ s' → s' ≤ z₂ → q s' ≤ q s)
    (h2 : ∀ s s', x₁ ≤ s → s ≤ s' → s' ≤ z₂ → q' s' ≤ q' s)
    (hq : ∀ s, x₁ ≤ s → s ≤ z₂ → q' s = bump q u v τ s) (huv : u ≤ v) (hx : x₁ ≤ x) (hx2 : x ≤ z₂) (hs : x₁ ≤ s)
    (hs2 : s ≤ z₂) : art q' x s =
      if x < u then art q x s
      else if x ≤ v then bump (art q x) x₁ (u - 1) τ s
      else bump (art q x) u v (-τ) s := by
  have ex := hq x hx hx2
  have es := hq s hs hs2
  unfold bump at *
  rcases le_or_gt x s with c | c
  · rw [art_of_ge (h2 x s hx c hs2), art_of_ge (h1 x s hx c hs2)]
    split_ifs <;> omega
  · rw [art_of_lt (h2 s x hs c.le hx2), art_of_lt (h1 s x hs c.le hx2), ex, es]
    split_ifs <;> omega

/-- **Lemma `lem:input-change`.**  "Let `q` change by `τ = ±1` on the interval `[u,v]`.  Then `ω_x` changes by `τ` on
`[x₁,u-1]` if `u ≤ x ≤ v`, by `-τ` on `[u,v]` if `x > v`, and not at all if `x < u`."  `P` and `P'` are the points
before and after.  Difference: none. -/
theorem lem_input_change {u v τ : ℤ} (huv : u ≤ v)
    (hq : ∀ s, x₁ ≤ s → s ≤ z₂ → qf P' X μ s = bump (qf P X μ) u v τ s)
    (hx : x₁ ≤ x) (hx2 : x ≤ z₂) (hs : x₁ ≤ s) (hs2 : s ≤ z₂) :
    art (qf P' X μ) x s =
      if x < u then art (qf P X μ) x s
      else if x ≤ v then bump (art (qf P X μ) x) x₁ (u - 1) τ s
      else bump (art (qf P X μ) x) u v (-τ) s :=
  input_change (fun _ _ _ h _ => qf_anti h) (fun _ _ _ h _ => qf_anti h) hq huv hx hx2 hs hs2

/-! ### The number of drops -/

theorem ch_app_le (e : Ev) (P : Finset Pt) (u v : Pt) : ch (e.app P) u v ≤ ch P u v + 1 := by
  unfold Ev.app
  split_ifs
  · have h1 := ch_le_erase (P := insert e.c P) e.c u v
    have h2 := ch_subset (show (insert e.c P).erase e.c ⊆ P from by
      rw [erase_insert_eq_erase]; exact erase_subset _ _) u v
    omega
  · exact (ch_erase_le _ _ _).trans (Nat.le_succ _)

theorem ch_run_le (u v : Pt) : ∀ (es : List Ev) (P : Finset Pt), ch (runEv P es) u v ≤ ch P u v + es.length
  | [], _ => le_rfl
  | e :: es, P => by
    have h1 := ch_run_le u v es (e.app P)
    have h2 := ch_app_le e P u v
    rw [show runEv P (e :: es) = runEv (e.app P) es from rfl, List.length_cons]; omega

/-- The drops up to `y` are at most `q(x₁) - q(y)`. -/
theorem drops_le (y : ℕ) : (((Ioc x₁ (x₁ + y)).filter fun x => qf P X μ x = qf P X μ (x - 1) - 1).card : ℤ) ≤
    qf P X μ x₁ - qf P X μ (x₁ + y) := by
  induction y with
  | zero => simp
  | succ y ih =>
    have e : Ioc x₁ (x₁ + (y + 1 : ℕ)) = insert (x₁ + y + 1) (Ioc x₁ (x₁ + y)) := by
      ext s; simp only [mem_Ioc, mem_insert, Nat.cast_add, Nat.cast_one]; omega
    rw [e, filter_insert]
    have e1 : x₁ + ((y + 1 : ℕ) : ℤ) = x₁ + y + 1 := by push_cast; ring
    have e2 : x₁ + (y : ℤ) + 1 - 1 = x₁ + y := by ring
    rw [e1, e2]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
      push_cast; omega
    · have := qf_anti (P := P) (X := X) (μ := μ) (show x₁ + (y : ℤ) ≤ x₁ + y + 1 by omega)
      omega

/-- "As `E ≤ H`, in an epoch `q(x₁) ≤ 256H + E ≤ 257H`, so there are never more than `257H` drops."  `P₀` are the points
at the start of the epoch, where `T(x₁,μ) < 256H`, and `es` the at most `E` events since then. -/
theorem drops_card {P₀ : Finset Pt} {es : List Ev} {H E : ℕ} (hE : es.length ≤ E) (hEH : E ≤ H)
    (hμ : x₁ ≤ μ) (hq : tr P₀ 0 X x₁ μ < 256 * H) :
    ((Ioo x₁ μ).filter fun x => qf (runEv P₀ es) X μ x = qf (runEv P₀ es) X μ (x - 1) - 1).card ≤ 257 * H := by
  have h1 := drops_le (P := runEv P₀ es) (X := X) (μ := μ) (x₁ := x₁) (μ - x₁).toNat
  rw [show x₁ + ((μ - x₁).toNat : ℤ) = μ by omega] at h1
  have h2 := card_le_card (filter_subset_filter (fun x => qf (runEv P₀ es) X μ x = qf (runEv P₀ es) X μ (x - 1) - 1)
    (Ioo_subset_Ioc_self (a := x₁) (b := μ)))
  have h3 := ch_run_le (0, x₁) (X, μ) es P₀
  have h4 : qf (runEv P₀ es) X μ x₁ = tr (runEv P₀ es) 0 X x₁ μ := by unfold qf; rw [ite_eq_left hμ]
  have h5 : 0 ≤ qf (runEv P₀ es) X μ μ := by unfold qf; rw [ite_eq_left le_rfl]; positivity
  unfold tr at h4 hq
  omega

/-! Example: `n = 4`, points `(1,3),(2,1),(3,4),(4,2)`, `μ = 3`, `x₁ = 0`: `q = 2,1,1,0` with the drops `1` and `3`. -/
example : (List.map (qf {((1 : ℤ), (3 : ℤ)), (2, 1), (3, 4), (4, 2)} 4 3) [0, 1, 2, 3]) = [2, 1, 1, 0] := by decide

end RangeLIS.PaperText.Below
