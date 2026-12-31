import RangeLIS.PaperText.DExist
import RangeLIS.PaperText.DStripCount
import RangeLIS.CubeBlock.BlockAssembly

/-!
# The time part of `lem:strip`: the library's program `stripOps` computes the objects of the text

`stripGood` (`CubeBlock/StripMain.lean`) counts the steps of the program.  Here we show that what it returns is the matrix
`K` of the text and the list of all changed values `π(ξ)`.
-/

namespace RangeLIS.PaperText

open Legs DynLIS DynLIS.CubeOuter DynLIS.CubeBlock

namespace Legs

variable {M Y : ℕ} {Γ Γ' : Staircase M Y} {A : Finset Pair} {c : Pair}

theorem inGrid (h : PointSet M Y A) : InGrid (M : ℤ) Y (gridOf A) :=
  ⟨gridOf_sorted h.injPos, List.Nodup.map_on
    (fun x hx y hy e => h.injKey x (mem_gridOf.mp hx) y (mem_gridOf.mp hy) e) (gridOf_nodup A), fun z hz => by
      have a := h.pos z (mem_gridOf.mp hz); have b := h.key z (mem_gridOf.mp hz)
      exact ⟨a.1, a.2, b.1, b.2⟩⟩

theorem cut_under (hle : StLe Γ Γ') : DynLIS.CubeBlock.Under (M : ℤ) Y (cutOf Γ) (cutOf Γ') := fun s hs => by
  obtain ⟨h1, h2⟩ := hs
  exact (hle (s + M).toNat (by omega)).1

/-- "past" is the library's `Past`. -/
theorem past_iff (h : IsVertex M Y c) : Past (cutOf Γ) c ↔ ¬ Under Γ c := by
  have d := dg_eq h
  have hs := dg_le h
  unfold Past
  rw [d, cutOf_at]
  constructor
  · intro h1 h2
    have := ((under_iff_diag hs d).mp h2).1; omega
  · intro h1; exact (slt_of_past hs d h1).1

theorem between_all (hA : IsStrip Γ Γ' A) : between (cutOf Γ) (cutOf Γ') (gridOf A) = gridOf A := by
  unfold between
  rw [List.filter_eq_self]
  intro x hx
  have hxA := mem_gridOf.mp hx
  have hv := hA.pts.isVertex hxA
  simp only [decide_eq_true_eq]
  rw [past_iff hv, past_iff hv, not_not]
  exact ⟨hA.past x hxA, hA.under x hxA⟩

theorem KM_eq_mat (hA : IsStrip Γ Γ' A) {s t : ℕ} (hs : s ≤ M + Y) (ht : t ≤ M + Y) :
    mat (cutOf Γ) (cutOf Γ') (gridOf A) ((s : ℤ) - M) ((t : ℤ) - M) = KM A Γ Γ' s t := by
  unfold KM mat
  rw [between_all hA, vertex_cutOf hs, vertex_cutOf ht, ch_eq_ext hA.pts.injPos]

theorem gridOf_erase (h : InjPos A) (c : Pair) : (gridOf A).erase c = gridOf (A.erase c) := by
  have h1 : ((gridOf A).erase c).Nodup := (gridOf_nodup A).erase c
  have h2 : ((gridOf A).erase c).Perm (gridOf (A.erase c)) := by
    rw [List.perm_ext_iff_of_nodup h1 (gridOf_nodup _)]
    intro a
    rw [(gridOf_nodup A).mem_erase_iff, mem_gridOf, mem_gridOf, Finset.mem_erase]
  exact h2.eq_of_pairwise (fun a b _ _ (h3 : a.1 < b.1) (h4 : b.1 < a.1) => absurd h3 (by omega))
    ((gridOf_sorted h).sublist List.erase_sublist) (gridOf_sorted (h.mono (Finset.erase_subset _ _)))

theorem flip_insert (hc : c ∉ A) (h : InjPos (insert c A)) : Flip (gridOf A) (gridOf (insert c A)) c :=
  Or.inl ⟨fun h' => hc (mem_gridOf.mp h'), mem_gridOf.mpr (Finset.mem_insert_self _ _), by
    rw [gridOf_erase h, Finset.erase_insert hc]⟩

theorem flip_erase (hc : c ∉ A) (h : InjPos (insert c A)) : Flip (gridOf (insert c A)) (gridOf A) c :=
  Or.inr ⟨mem_gridOf.mpr (Finset.mem_insert_self _ _), by rw [gridOf_erase h, Finset.erase_insert hc]⟩

/-- The library's `lis` of the keys is the length. -/
theorem lis_le (h : PointSet M Y A) : lis ((gridOf A).map Prod.snd) ≤ len A := by
  have h1 := K6.score_all (inGrid h)
  have h2 : ch A (0, 0) ((M : ℤ), (Y : ℤ)) = WaveLIS.score (gridOf A) (0, 0) ((M : ℤ), (Y : ℤ)) := by
    rw [ch_eq_ext h.injPos]
    exact ite_eq_left ⟨by simp only; omega, by simp only; omega⟩
  have h3 := ch_le_len (P := A) (u := (0, 0)) (v := ((M : ℤ), (Y : ℤ)))
  rw [h2, h1] at h3
  exact_mod_cast h3

/-- The cells of the library's matrix are the pairs `(ξ,π(ξ))`. -/
theorem cell_iff (hA : IsStrip Γ Γ' A) {π : ℕ → ℕ} (h : IsKernel A Γ Γ' π) {ξ η : ℕ} (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y)
    (h3 : 1 ≤ η) (h4 : η ≤ M + Y) :
    raw (mat (cutOf Γ) (cutOf Γ') (gridOf A)) ((ξ : ℤ) - 1 - M) ((η : ℤ) - 1 - M) = 1 ↔ π ξ = η := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' h3
  have a := h.step (ξ := x + 1) (t := y + 1) h1 h2 h4
  have b := h.step (ξ := x + 1) (t := y) h1 h2 (by omega)
  rw [Nat.add_sub_cancel] at a b
  unfold raw
  rw [show ((x + 1 : ℕ) : ℤ) - 1 - M + 1 = ((x + 1 : ℕ) : ℤ) - M by ring,
    show ((y + 1 : ℕ) : ℤ) - 1 - M + 1 = ((y + 1 : ℕ) : ℤ) - M by ring,
    show ((x + 1 : ℕ) : ℤ) - 1 - M = (x : ℤ) - M by push_cast; ring,
    show ((y + 1 : ℕ) : ℤ) - 1 - M = (y : ℤ) - M by push_cast; ring,
    KM_eq_mat hA h2 h4, KM_eq_mat hA (by omega) (by omega), KM_eq_mat hA (by omega) h4, KM_eq_mat hA h2 (by omega)]
  split_ifs at a b <;> omega

/-- `c` appears or disappears: the two states are `A` and `insert c A`, in one of the two orders. -/
def Event (A : Finset Pair) (c : Pair) (B B' : Finset Pair) : Prop :=
  c ∉ A ∧ ((B = A ∧ B' = insert c A) ∨ (B = insert c A ∧ B' = A))

/-- A list without repetitions whose elements come from the steps in `R` is at most as long as `R`. -/
theorem length_le_steps {α : Type} {l : List α} (hl : l.Nodup) (R : Finset ℕ) (f : ℕ → α)
    (h : ∀ x ∈ l, ∃ ξ ∈ R, f ξ = x) : l.length ≤ R.card := by
  classical
  rw [← List.toFinset_card_of_nodup hl]
  refine le_trans (Finset.card_le_card (t := R.image f) fun x hx => ?_) Finset.card_image_le
  exact Finset.mem_image.mpr (h x (List.mem_toFinset.mp hx))

/-- The list of the changed values has at most `2Λ+2` elements, and so has the list of the new values at the box of `c`. -/
theorem moves_length {R R' : Finset Pair} (hle : StLe Γ Γ') (hA : IsStrip Γ Γ' (insert c A))
    {Λ : ℕ} (hΛ : len (insert c A) ≤ Λ) (hR : Event A c R R') {mv : List (ℤ × ℤ × ℤ)} {box : Cells}
    (h : IsMoves M Y (cutOf Γ) (cutOf Γ') (gridOf R) (gridOf R') mv)
    (h' : IsBox M Y (cutOf Γ) (cutOf Γ') (gridOf R') c box) :
    mv.length ≤ 2 * Λ + 2 ∧ box.length ≤ 2 * Λ + 2 := by
  classical
  have hA' : IsStrip Γ Γ' A := ⟨hA.pts.mono (Finset.subset_insert _ _),
    fun x hx => hA.past x (Finset.mem_insert_of_mem hx), fun x hx => hA.under x (Finset.mem_insert_of_mem hx)⟩
  have hs : IsStrip Γ Γ' R ∧ IsStrip Γ Γ' R' := by
    rcases hR.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hA', hA⟩
    · exact ⟨hA, hA'⟩
  obtain ⟨πu, hu⟩ := exists_kernel hle hA
  obtain ⟨πd, hd⟩ := exists_kernel hle hA'
  obtain ⟨π, π', hπ, hπ', hne⟩ : ∃ π π', IsKernel R Γ Γ' π ∧ IsKernel R' Γ Γ' π' ∧
      ∀ ξ, π ξ ≠ π' ξ → πu ξ ≠ πd ξ := by
    rcases hR.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨πd, πu, hd, hu, fun _ h => h.symm⟩
    · exact ⟨πu, πd, hu, hd, fun _ h => h⟩
  have hcc : c ∈ insert c A := Finset.mem_insert_self _ _
  constructor
  · refine (length_le_steps h.1 ((Finset.Icc 1 (M + Y)).filter fun ξ => πu ξ ≠ πd ξ)
      (fun ξ => ((ξ : ℤ) - 1 - M, (π ξ : ℤ) - 1 - M, (π' ξ : ℤ) - 1 - M)) ?_).trans (lem_strip_count hle hA Λ hΛ πu πd hu hd)
    rintro ⟨e, d, d'⟩ hx
    obtain ⟨⟨e1, e2⟩, ⟨d1, d2⟩, ⟨d3, d4⟩, hdd, h3, h4⟩ := (h.2 e d d').mp hx
    obtain ⟨ξ, rfl⟩ : ∃ ξ : ℕ, e = (ξ : ℤ) - 1 - M := ⟨(e + 1 + M).toNat, by omega⟩
    obtain ⟨η, rfl⟩ : ∃ η : ℕ, d = (η : ℤ) - 1 - M := ⟨(d + 1 + M).toNat, by omega⟩
    obtain ⟨η', rfl⟩ : ∃ η : ℕ, d' = (η : ℤ) - 1 - M := ⟨(d' + 1 + M).toNat, by omega⟩
    have x1 := (cell_iff hs.1 hπ (by omega) (by omega) (by omega) (by omega)).mp h3
    have x2 := (cell_iff hs.2 hπ' (by omega) (by omega) (by omega) (by omega)).mp h4
    refine ⟨ξ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hne ξ (by omega)⟩, ?_⟩
    rw [x1, x2]
  · obtain ⟨s₀, s₁, w1, w2, hs01, hrow⟩ := rows_box Γ (hA.pts.pos c hcc) (hA.pts.key c hcc) (hA.past c hcc)
    obtain ⟨t₀, t₁, w3, w4, ht01, hcol⟩ := cols_box Γ' (hA.pts.pos c hcc) (hA.pts.key c hcc) (hA.under c hcc)
    have hs1 := w2.2.1; have ht1 := w4.2.1
    have hlen : len R' ≤ Λ := by
      rcases hR.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hΛ
      · exact (len_mono (Finset.subset_insert _ _)).trans hΛ
    refine (length_le_steps h'.1 ((Finset.Icc s₀ (s₁ + 1)).filter fun ξ => t₀ ≤ π' ξ ∧ π' ξ ≤ t₁ + 1)
      (fun ξ => ((ξ : ℤ) - 1 - M, (π' ξ : ℤ) - 1 - M)) ?_).trans
      (strip_box_count hle (hA.pts.pos c hcc) (hA.pts.key c hcc) hrow hcol ⟨hs01, by omega⟩ ⟨ht01, by omega⟩ hπ' hlen)
    rintro ⟨e, d⟩ hx
    obtain ⟨⟨e1, e2⟩, ⟨d1, d2⟩, h5, h6, h3⟩ := (h'.2 e d).mp hx
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ, e = (ξ : ℤ) - M := ⟨(e + M).toNat, by omega⟩
    obtain ⟨η, hη⟩ : ∃ η : ℕ, d = (η : ℤ) - M := ⟨(d + M).toNat, by omega⟩
    have hξ' : e = ((ξ + 1 : ℕ) : ℤ) - 1 - M := by push_cast; omega
    have hη' : d = ((η + 1 : ℕ) : ℤ) - 1 - M := by push_cast; omega
    have a1 : s₀ ≤ ξ + 1 ∧ ξ + 1 ≤ s₁ + 1 := by
      unfold RowAt at h5
      rw [hξ, show (ξ : ℤ) - M + 1 = ((ξ + 1 : ℕ) : ℤ) - M by push_cast; ring, vertex_cutOf (by omega),
        vertex_cutOf (by omega)] at h5
      rcases h5 with h5 | h5
      · have := (hrow ξ (by omega)).mp h5; omega
      · have := (hrow (ξ + 1) (by omega)).mp h5; omega
    have a2 : t₀ ≤ η + 1 ∧ η + 1 ≤ t₁ + 1 := by
      unfold ColAt at h6
      rw [hη, show (η : ℤ) - M + 1 = ((η + 1 : ℕ) : ℤ) - M by push_cast; ring, vertex_cutOf (by omega),
        vertex_cutOf (by omega)] at h6
      rcases h6 with h6 | h6
      · have := (hcol η (by omega)).mp h6; omega
      · have := (hcol (η + 1) (by omega)).mp h6; omega
    rw [hξ', hη'] at h3
    have x := (cell_iff hs.2 hπ' (by omega) (by omega) (by omega) (by omega)).mp h3
    refine ⟨ξ + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr a1, by omega, by omega⟩, ?_⟩
    rw [x, hξ', hη']

end Legs

/-- **lem:strip**, the times, for the library's program.  There are constants `c₀, e₀` with the following property.
`p` and `q` read the staircases `Γ ≤ Γ'` in at most `κ` steps (for staircases stored by their turns `κ = Õ(1)`), and
`Õ = c₀·(lg(M+Y))^e₀·(κ+1)`.  "The description of `K` can be built in `Õ(m+m'+1)` time", and "`K(s,t)` is read in `Õ(1)`
time, in the state before an event and in the state after it": states are values, and `Stands σ A` says that `σ` is a
state for the set `A`.  "If a point appears or disappears …, the changed values can be found in `Õ(Λ+1)` time": the program
returns the list of all `(ξ, π(ξ), π'(ξ))`, at most `2Λ+2`, with `π(ξ) ≠ π'(ξ)`, numbered from the middle: `ξ` is `ξ-1-M`.
The program is `stripOps`, with `Build` and `Update` as in the appendix (`MAP_N.md`, section 2); the product of two permutations
is computed by our own program, as the appendix says (`product_run`). `m'` does not occur, since the program gets readers of the
staircases; sorting the turns is in `Layer.buildT_ok`.  The points are given as a list, sorted by position (`gridOf`); sorting them is not
counted. -/
theorem lem_strip_steps : ∃ c₀ e₀ : ℕ, ∀ (κ M Y : ℕ) (Γ Γ' : Staircase M Y) (p q : ℤ → Run ℤ), StLe Γ Γ' →
    Reads (cutOf Γ) p κ → Reads (cutOf Γ') q κ → ∃ Stands : K6.Strip _ → Finset Pair → Prop,
      (∀ A, IsStrip Γ Γ' A → let out := (stripOps domOps).build (M + Y) M Y p q (gridOf A)
        Stands out.val.1 A ∧ out.cost ≤ c₀ * lg (M + Y) ^ e₀ * (κ + 1) * (A.card + 1)) ∧
      ∀ σ B, Stands σ B →
        (∀ s ≤ M + Y, ∀ t ≤ M + Y, ((stripOps domOps).read σ ((s : ℤ) - M) ((t : ℤ) - M)).val = KM B Γ Γ' s t ∧
          ((stripOps domOps).read σ ((s : ℤ) - M) ((t : ℤ) - M)).cost ≤ c₀ * lg (M + Y) ^ e₀ * (κ + 1)) ∧
        ∀ A c B', Event A c B B' → IsStrip Γ Γ' (insert c A) → let out := (stripOps domOps).toggle σ c
          Stands out.val.1 B' ∧ out.cost ≤ c₀ * lg (M + Y) ^ e₀ * (κ + 1) * (len B + 2) ∧
          out.val.2.1.length ≤ 2 * len (insert c A) + 2 ∧
          ∀ π π', IsKernel B Γ Γ' π → IsKernel B' Γ Γ' π' → out.val.2.1.Nodup ∧
            ∀ ξ η η' : ℕ, 1 ≤ ξ → ξ ≤ M + Y → 1 ≤ η → η ≤ M + Y → 1 ≤ η' → η' ≤ M + Y →
              (((ξ : ℤ) - 1 - M, (η : ℤ) - 1 - M, (η' : ℤ) - 1 - M) ∈ out.val.2.1 ↔ π ξ = η ∧ π' ξ = η' ∧ η ≠ η') := by
  obtain ⟨PD, hD⟩ := domGood
  obtain ⟨⟨c₀, e₀⟩, h⟩ := stripGood hD (toggleStmt unitStmt)
  refine ⟨c₀, e₀, fun κ M Y Γ Γ' p q hle hp hq => ?_⟩
  obtain ⟨h1, h2⟩ := h (M + Y) κ M Y (cutOf Γ) (cutOf Γ') (by omega) (by omega) (by push_cast; rfl) isCut isCut (cut_under hle)
  refine ⟨fun σ A => IsStrip Γ Γ' A ∧ stripInv domInv (M + Y) κ M Y (cutOf Γ) (cutOf Γ') σ (gridOf A), fun A hA => ?_, ?_⟩
  · obtain ⟨a, _, b⟩ := h1 p q (gridOf A) hp hq (inGrid hA.pts) (between_all hA)
    rw [length_gridOf] at b
    exact ⟨⟨hA, a⟩, b⟩
  · rintro σ B ⟨hB, hσ⟩
    obtain ⟨rd, tg⟩ := h2 σ (gridOf B) hσ
    refine ⟨fun s hs t ht => ?_, ?_⟩
    · obtain ⟨a, b⟩ := rd ((s : ℤ) - M) ((t : ℤ) - M) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      exact ⟨a.trans (KM_eq_mat hB hs ht), b⟩
    · intro A c B' hev hI
      obtain ⟨hc, hev⟩ := hev
      have hAs : IsStrip Γ Γ' A := ⟨hI.pts.mono (Finset.subset_insert _ _), fun x hx => hI.past x (Finset.mem_insert_of_mem hx),
        fun x hx => hI.under x (Finset.mem_insert_of_mem hx)⟩
      have hv := hI.pts.isVertex (Finset.mem_insert_self c A)
      have hB' : IsStrip Γ Γ' B' := by rcases hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have hfl : Flip (gridOf B) (gridOf B') c := by
        rcases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact flip_insert hc hI.pts.injPos
        · exact flip_erase hc hI.pts.injPos
      have hbig : InGrid (M : ℤ) Y (if c ∈ gridOf B then gridOf B else gridOf B') := by
        split_ifs
        · exact inGrid hB.pts
        · exact inGrid hB'.pts
      obtain ⟨a, mv, bx, cost⟩ := tg (gridOf B') c hfl hbig ((past_iff hv).mpr (hI.past c (Finset.mem_insert_self _ _)))
        (fun h' => (past_iff hv).mp h' (hI.under c (Finset.mem_insert_self _ _)))
      refine ⟨⟨hB', a⟩, cost.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (lis_le hB.pts) 2)),
        (moves_length hle hI le_rfl ⟨hc, hev⟩ mv bx).1, fun π π' hπ hπ' => ⟨mv.1, ?_⟩⟩
      intro ξ η η' x1 x2 y1 y2 z1 z2
      rw [mv.2, cell_iff hB hπ x1 x2 y1 y2, cell_iff hB' hπ' x1 x2 z1 z2]
      constructor
      · rintro ⟨_, _, _, h5, h6, h7⟩; exact ⟨h6, h7, fun e => h5 (by rw [e])⟩
      · rintro ⟨h6, h7, h5⟩
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, h6, h7⟩

end RangeLIS.PaperText
