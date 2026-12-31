module

public import RangeLIS.CubeOuter.EventCost

/-!
# A point of the strip appears or disappears, `BlockEvent`

`eventGood`: for every kit of operations that satisfy the contracts of parts 3, 4 and 5, with the fuel `fuelOf`, the block operations
`eventOps` satisfy `BlockEvent` for the common invariant `blockInv`.

* `search_all`: bands, then the walk: a key that grew, or none did.
* `tips_spec`: what the walk needs of a probe. If the least winner is below the new value and no short window sees it and the column, then by
  `Covered` some pivot is on a best chain, so by `TipOk` the probe names one.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS CubeBlock CubeBlock.K3 RangeLIS RangeLIS.Steps

namespace O6

/-- The search. -/
theorem search_all (hS : SweepStmt) {E : Look} {S V : Finset ℤ} {D : ℤ → ℤ} {lo hi : Grid} {z : Point} {l r : ℤ} {f f' : ℤ → Found} {κ A B fuel : ℕ}
    (h : Sees E S V D lo hi z l r f f' κ A) {Ps : Finset Item} (ht : Tips E S D lo hi z l r f Ps A) (zS : z.2 ∈ S)
    (hB : ∀ x ∈ E.shorts, x.2.length ≤ B) (two : E.shorts.length ≤ 2) (hf : Ps.card + 3 ≤ fuel) :
    (searchS E fuel z.2).cost ≤ (2 * (B * (κ * (A + 2) + 2 * A + 3) + 2) + 1) + (fuel * (stepCost κ A 2 + 1) + 1) ∧
      match (searchS E fuel z.2).val with
      | none => ∀ j ∈ S, ¬ Up f f' j
      | some j => j ∈ S ∧ Up f f' j := by
  obtain ⟨c, s, n⟩ := bands_spec hS h hB
  have cc := Nat.mul_le_mul_right (B * (κ * (A + 2) + 2 * A + 3) + 2) two
  unfold searchS
  simp only [val_bind, cost_bind]
  cases e : (firstS (fun x : Win × List Band => firstS (bandS E) x.2) E.shorts).val with
  | some j => exact ⟨by simp only [cost_pure]; omega, s j e⟩
  | none =>
    have clear := n e
    have le := left_le (S := S) (D := D) (lo := lo) (l := l) (r := r) (f := f) (E := E) Ps z.2
    obtain ⟨cw, w⟩ := walk_spec (c := stepCost κ A 2) (fun q qS zq => by
      obtain ⟨a, b⟩ := step_spec hS h ht clear qS zq
      exact ⟨a.trans (by unfold stepCost; omega), b⟩) fuel z.2 zS le_rfl (by omega)
    refine ⟨by simp only; omega, ?_⟩
    simp only
    cases e' : (walkS (stepS E z.2) fuel z.2).val with
    | some j => rw [e'] at w; exact w
    | none =>
      rw [e'] at w
      intro j jS
      rcases lt_or_ge j z.2 with a | a
      · exact h.scene.before a
      · exact w j jS a

variable {β π τ : Type} {M R : ℕ} {K : Kit β π τ M R} {tbl : β → List (Room π τ) → Prop} {P₁ P₂ P₃ P₄ : Price} {T c n κ : ℕ} {l r : ℤ}
  {Y lo up : Grid} {long : π → Sit → Prop} {short : τ → Sit → Prop} {ω : Tape (Shared.Scale M) R} {V S : Finset ℤ} {D : ℤ → ℤ} {age B A : ℕ}
  {z : Point} {s₀ s₁ : β} {d : ℤ → Run ℤ} {find : Finder} {reps : List Report} {shorts : List (Win × List Band)}

theorem tips_spec (hp : Parts K tbl long short P₂ P₃ P₄ T n l r) (hs : blockInv tbl long short T c l r ω s₀ Y V D lo age) (g : Grew lo up z l r)
    (hr : Heard Y lo up z l r T c B ω reps) (hsh : ∀ ρ ∈ reps, ρ.win.k = 0 → (ρ.win, ρ.bands) ∈ shorts) (cov : Covered T M c lo Y l r ω)
    (hpr : ∀ j, Ends none V D lo l (r, j) (K.calm.probe s₀ d j).val.1 ∧
      TipOk T c l r ω Y D lo j (K.calm.probe s₀ d j).val.1.value (K.calm.probe s₀ d j).val.2)
    (hA : P₂.unit M 0 + 3 * lg M + R + P₃.unit n 0 + 3 ≤ A) :
    Tips (lookOf K find d s₀ s₁ reps shorts) S D lo up z l r (fun j => (K.calm.probe s₀ d j).val.1) (items Y l r T c ω) A := by
  obtain ⟨rs, ht, ⟨sY, _⟩, nd, ws, good⟩ := hs
  refine ⟨fun x hx => ?_, fun q _ zq lt no => ?_⟩
  · obtain ⟨_, q, _, m⟩ := mem_items.1 hx
    have := pts_strip m
    exact ⟨this.1.le, this.2.1⟩
  · obtain ⟨en, tip, none⟩ := hpr q
    cases e : (K.calm.probe s₀ d q).val.2 with
    | none =>
      exfalso
      obtain ⟨w, hw, cw, k | ⟨q', p, mp, a, b, eq⟩⟩ := cov (K.calm.probe s₀ d q).val.1.lo q en.1.1.2
      · obtain ⟨ρ, hρ, rfl⟩ := hr.all w hw ⟨fun a ha => (cw.1 a ha).trans_lt lt, fun b hb => zq.trans (cw.2 b hb)⟩
        exact no _ (hsh ρ hρ k) cw
      · exact none e _ en.1 w hw cw q' p mp a b eq
    | some u =>
      obtain ⟨uw, uc, ub, ⟨q', ps, uq, li, up'⟩, best, on⟩ := tip u e
      refine ⟨u, e, mem_items.2 ⟨uw, q', uq, (li.2.1 _).1 (List.mem_of_getElem? up')⟩, uc, ub, best, on, fun j pj cj => ?_, ?_⟩
      · obtain ⟨v, c'⟩ := half_spec hp.table hp.long hp.one hp.le hp.lr hp.width sY ht nd ws good uw uq li up' pj cj
        exact ⟨v, c'.trans hA⟩
      · obtain ⟨c', v⟩ := gain_spec g hr.told hr.all hr.few uw uq li up' zq uc
        exact ⟨c'.trans (by omega), v⟩

/-- The rest of the event, from the two blocks and the reports. -/
theorem rest_spec (hS : SweepStmt) (hK : KeyStmt) (hF : FloorStmt) (hHit : HitStmt) (hp : Parts K tbl long short P₂ P₃ P₄ T n l r)
    (hfuel : K.fuel = fuelOf T M R c) (i₀ : blockInv tbl long short T c l r ω s₀ Y V D lo age) (g : Grew lo up z l r)
    (rows : HasRows V up l r) (prof : IsProfile D) (hr : Heard Y lo up z l r T c B ω reps) (cov : Covered T M c lo Y l r ω)
    (h₀ : ∀ j, Ends none V D lo l (r, j) (K.calm.probe s₀ d j).val.1 ∧
      TipOk T c l r ω Y D lo j (K.calm.probe s₀ d j).val.1.value (K.calm.probe s₀ d j).val.2 ∧ (K.calm.probe s₀ d j).cost ≤ A)
    (h₁ : ∀ j, Ends none V D up l (r, j) (K.calm.probe s₁ d j).val.1 ∧ (K.calm.probe s₁ d j).cost ≤ A)
    (hA : P₂.unit M 0 + 3 * lg M + R + P₃.unit n 0 + 3 ≤ A) (hf : Finds S find κ) (kl : Keys S D D lo lo l r) (kh : Keys S D D up up l r) :
    let E := lookOf K find d s₀ s₁ reps ((reps.filter fun ρ => decide (ρ.win.k = 0)).map fun ρ => (ρ.win, ρ.bands))
    let o := searchS E K.fuel z.2
    let I := finishS E o.val
    o.cost + I.cost ≤ ((2 * (B * (κ * (A + 2) + 2 * A + 3) + 2) + 1) + (fuelOf T M R c * (stepCost κ A 2 + 1) + 1)) + (2 * (κ * (2 * A + 3)) + 1) ∧
      ∀ g g' : ℤ → ℤ, (∀ j, IsBest none D lo l (r, j) (g j) ∧ IsBest none D up l (r, j) (g' j)) → Raised g g' I.val := by
  intro E o I
  have i₀' := i₀
  obtain ⟨rs, ht, ⟨sY, _, _, _, rY⟩, nd, ws, good⟩ := i₀'
  have mem : ∀ x ∈ E.shorts, ∃ ρ ∈ reps, ρ.win.k = 0 ∧ x = (ρ.win, ρ.bands) := by
    intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, b⟩ := List.mem_filter.1 hρ
    exact ⟨ρ, a, of_decide_eq_true b, rfl⟩
  have sees : Sees E S V D lo up z l r (fun j => (K.calm.probe s₀ d j).val.1) (fun j => (K.calm.probe s₁ d j).val.1) κ A := by
    refine ⟨⟨prof, g, rows, fun j => (h₀ j).1, fun j => (h₁ j).1⟩, hf, fun j => ⟨rfl, (h₀ j).2.2⟩, fun j => ⟨rfl, (h₁ j).2⟩, fun x hx => ?_⟩
    obtain ⟨ρ, a, k, rfl⟩ := mem x hx
    exact ⟨end_row sY hp.one hp.piv rY (hr.win ρ a).1, ((hr.told ρ a).1 k).1⟩
  have tips : Tips E S D lo up z l r (fun j => (K.calm.probe s₀ d j).val.1) (items Y l r T c ω) A :=
    tips_spec hp i₀ g hr (fun ρ a k => List.mem_map.2 ⟨ρ, List.mem_filter.2 ⟨a, decide_eq_true k⟩, rfl⟩) cov (fun j => ⟨(h₀ j).1, (h₀ j).2.1⟩) hA
  have two : E.shorts.length ≤ 2 := by
    have e : E.shorts.map Prod.fst = (reps.filter fun ρ => decide (ρ.win.k = 0)).map Report.win := by
      change List.map _ (List.map _ _) = _
      rw [List.map_map]; rfl
    rw [← List.length_map (f := Prod.fst)]
    refine shorts_card (M := M) (l := l) (r := r) (y := z.2) sY hp.one hHit (e ▸ hr.nodup.sublist (List.filter_sublist.map _)) fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    obtain ⟨ρ, a, k, rfl⟩ := mem x hx
    exact ⟨(hr.win ρ a).1, k, (hr.win ρ a).2⟩
  have card := items_card (c := c) (ω := ω) sY hp.one hp.lr hp.width hp.load hp.piv
  obtain ⟨c₁, v⟩ := search_all hS sees tips (kh.1 z g.mem g.left g.right) (B := B) (fun x hx => by
    obtain ⟨ρ, a, k, rfl⟩ := mem x hx
    exact ((hr.told ρ a).1 k).2) two (fuel := K.fuel) (by rw [hfuel]; unfold fuelOf; omega)
  obtain ⟨c₂, v₂⟩ := finish_spec hK hF sees kl kh (o := o.val) v
  rw [hfuel] at c₁
  exact ⟨add_le_add (by rw [← hfuel] at c₁ ⊢; exact c₁) c₂, v₂⟩

end O6

open O6

/-- The price depends on the prices of the other parts only. -/
def eventGood (hS : SweepStmt) (hK : KeyStmt) (hF : FloorStmt) (hHit : HitStmt) (hLoad : LoadStmt) (hPiv : PivotStmt) (P₁ P₂ P₃ P₄ : Price) :
    {P : Price // ∀ {β π τ : Type} {M R : ℕ} (K : Kit β π τ M R) (tbl : β → List (Room π τ) → Prop) (long : π → Sit → Prop)
      (short : τ → Sit → Prop) (T c n : ℕ) (l r : ℤ), K.fuel = fuelOf T M R c → BlockCalm K.calm (blockInv tbl long short T c l r) P₁ T c n l r →
      TableGood K.table tbl P₂ T M l r → LongGood K.long K.half long P₃ T n l r → ShortPartGood K.short short P₄ T n l r →
      BlockEvent (eventOps K) (blockInv tbl long short T c l r) P T c n l r} := by
  obtain ⟨P, Q, hQ, hP⟩ := total_le P₁ P₂ P₃ P₄
  refine ⟨P, ?_⟩
  intro β π τ M R K tbl long short T c n l r hfuel calm hB hL hSh hT hM Mn lr hw
  intro ω κ s Y V D X age inv X' lo up z add S find d st fz hd hk hf ha cov cov'
  have hp : Parts K tbl long short P₂ P₃ P₄ T n l r := ⟨hT, hM, lr, hw, hB, hL, hSh, hLoad, hPiv⟩
  obtain ⟨i₀, i₁, hr, cb⟩ := both_spec hp inv hd fz ha st
  have base := inv.choose_spec.2.1
  have rows := (rows_step st base.2.2.2.1).2.2
  have g := st.1
  have probe := fun s X i (cv : Covered T M c X Y l r ω) j => ((calm hT hM Mn lr hw ω κ).2 s Y (insert z.2 V) D X (age + 2) i).2.1 d j hd cv
  -- a probe costs at most `A`
  have q0 := hQ n κ
  have q1 := hQ n 0
  have r1 : Q.unit n κ ≤ Q.unit n κ * (R + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have a₁ : P₁.unit n κ * (R + 1) ≤ probeCost Q n κ R := by
    have : P₁.unit n κ * (R + 1) ≤ Q.unit n κ * (R + 1) := Nat.mul_le_mul_right _ (by omega)
    unfold probeCost; omega
  have a₂ : P₂.unit M 0 + 3 * lg M + R + P₃.unit n 0 + 3 ≤ probeCost Q n κ R := by
    have := unit_mono_left P₂ 0 Mn
    have := lg_mono Mn
    have := unit_zero_le Q n κ
    have : R + 1 ≤ Q.unit n κ * (R + 1) := Nat.le_mul_of_pos_left _ (by omega)
    unfold probeCost; omega
  set b := bothS K s d z add with hb
  -- which of the two blocks has the point
  have two : blockInv tbl long short T c l r ω (if add then b.val.1 else b.val.2.1) Y (insert z.2 V) D lo (age + 2) ∧
      blockInv tbl long short T c l r ω (if add then b.val.2.1 else b.val.1) Y (insert z.2 V) D up (age + 2) ∧ Covered T M c lo Y l r ω ∧
      Covered T M c up Y l r ω ∧ HasRows S lo l r ∧ HasRows S up l r := by
    obtain ⟨_, e, e'⟩ := st
    cases add
    · obtain rfl : lo = X' := e
      obtain rfl : up = X := e'
      exact ⟨i₁, i₀, cov', cov, hk.2.1, hk.1⟩
    · obtain rfl : lo = X := e
      obtain rfl : up = X' := e'
      exact ⟨i₀, i₁, cov, cov', hk.1, hk.2.1⟩
  obtain ⟨j₀, j₁, c₀, c₁, k₀, k₁⟩ := two
  have rest := rest_spec (A := probeCost Q n κ R) (κ := κ) (d := d) (s₁ := if add then b.val.2.1 else b.val.1) hS hK hF hHit hp hfuel j₀ g
    rows base.2.2.1 hr c₀
    (fun j => let ⟨x, y, w⟩ := probe _ _ j₀ c₀ j; ⟨x, y, w.trans a₁⟩) (fun j => let ⟨x, _, w⟩ := probe _ _ j₁ c₁ j; ⟨x, w.trans a₁⟩) a₂ hf
    ⟨k₀, k₀, hk.2.2⟩ ⟨k₁, k₁, hk.2.2⟩
  obtain ⟨cr, vr⟩ := rest
  refine ⟨⟨insert z.2 V, Finset.subset_insert _ _, i₁⟩, ?_, vr⟩
  refine le_trans ?_ (hP M R T c n κ hT Mn)
  have few : ∀ p : Report → Bool, (b.val.2.2.filter p).length ≤ 3 * lg M := fun p => (List.length_filter_le _ _).trans hr.few
  have few' := few fun ρ => decide (ρ.win.k = 0)
  have few'' := hr.few
  change (eventS K s find d z add).cost ≤ _
  unfold eventS total
  simp only [cost_bind, val_filterL, cost_filterL, val_mapL, cost_mapL, cost_pure]
  rw [← hb]
  omega

end DynLIS.CubeOuter
