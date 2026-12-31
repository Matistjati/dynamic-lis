import RangeLIS.PaperText.EEnds

/-!
# `E*.lean`, part 5b: ends with "all the properties in `lem:ends`", and the restriction of a patch (a section of an earlier version of the text, the paragraph behind `lem:ends`)

"If we restrict `A` to an interval of rows and to the columns `[k₀,k₁]`, then `eq:mask` still holds. As ends of the rows we then use `min(max(c₀,k₀),k₁+1)` and `max(min(c₁,k₁),k₀-1)`, and for the
columns likewise. In an empty row they may differ from `eq:ends` for the restricted patch, but they have all the properties in `lem:ends`, and we use nothing else."

So `lem:change`, `lem:meeting`, `lem:live` and `lem:eight` are stated for **all** functions with these properties (`ColEnds`, `RowEnds`). The numbers of `eq:ends` are such functions (`colEnds_exact`,
`rowEnds_exact`), and so are the clipped ones (`ColEnds.clip`, `RowEnds.clip`), again and again.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- **`lo`, `hi` have all the properties in `lem:ends`** for the set `A` on the lines `z` with `D z`: `{s : (s,z) ∈ A} = [lo z, hi z]`, "this is empty if and only if `hi z = lo z - 1`", and "both do not
increase with `z`". Nothing is said about lines outside of `D`. -/
structure IsEnds (A : ℤ → ℤ → Prop) (D : ℤ → Prop) (lo hi : ℤ → ℤ) : Prop where
  mem : ∀ z, D z → ∀ s, A s z ↔ lo z ≤ s ∧ s ≤ hi z
  empty : ∀ z, D z → ((∀ s, ¬ A s z) ↔ hi z = lo z - 1)
  anti : ∀ z z', D z → D z' → z ≤ z' → lo z' ≤ lo z ∧ hi z' ≤ hi z

/-- `r₀(z)`, `r₁(z)`: ends of the columns of a patch -/
abbrev ColEnds (F : Frame) (up dn : ℤ → ℤ → ℤ) (ρ₀ ρ₁ : ℤ → ℤ) : Prop := IsEnds (F.patch up dn) F.Col ρ₀ ρ₁

/-- `c₀(s)`, `c₁(s)`: ends of the rows of a patch -/
abbrev RowEnds (F : Frame) (up dn : ℤ → ℤ → ℤ) (κ₀ κ₁ : ℤ → ℤ) : Prop := IsEnds (swap (F.patch up dn)) F.Row κ₀ κ₁

variable {A : ℤ → ℤ → Prop} {D : ℤ → Prop} {lo hi : ℤ → ℤ} {F : Frame} {up dn : ℤ → ℤ → ℤ} {ρ₀ ρ₁ κ₀ κ₁ : ℤ → ℤ} {x₀ x₁ k₀ k₁ s z : ℤ}

theorem IsEnds.pred (h : IsEnds A D lo hi) (hz : D z) : lo z - 1 ≤ hi z := by
  by_contra c
  have := (h.empty z hz).1 fun s hs => by have := (h.mem z hz s).1 hs; omega
  omega

theorem RowEnds.iff (h : RowEnds F up dn κ₀ κ₁) (hs : F.Row s) (z : ℤ) : F.patch up dn s z ↔ κ₀ s ≤ z ∧ z ≤ κ₁ s := h.mem s hs z

/-! ### The numbers of `eq:ends` -/

theorem patch_box (F : Frame) (up dn : ℤ → ℤ → ℤ) : InBox (F.patch up dn) F.r₀ F.r₁ F.c₀ F.c₁ := fun _ _ h => ⟨h.1.1, h.1.2.1⟩

theorem isEnds_exact {R₀ R₁ C₀ C₁ : ℤ} (hA : InBox A R₀ R₁ C₀ C₁) (hm : Frame.Mask A) (D : ℤ → Prop) : IsEnds A D (endLo A R₁) (endHi A R₁) :=
  ⟨fun z _ s => slice hA hm s z, fun z _ => slice_empty hA hm z, fun _ _ _ _ l => ⟨endLo_anti hA l, endHi_anti hA l⟩⟩

theorem colEnds_exact (hp : F.ByPatch up dn) : ColEnds F up dn (endLo (F.patch up dn) F.r₁) (endHi (F.patch up dn) F.r₁) := isEnds_exact (patch_box F up dn) hp.mask _

theorem rowEnds_exact (hp : F.ByPatch up dn) : RowEnds F up dn (endLo (swap (F.patch up dn)) F.c₁) (endHi (swap (F.patch up dn)) F.c₁) :=
  isEnds_exact (patch_box F up dn).swap (mask_swap hp.mask) _

/-! ### The restriction -/

/-- the rows `[x₀,x₁]` and the columns `[k₀,k₁]` of a frame -/
def sub (F : Frame) (x₀ x₁ k₀ k₁ : ℤ) : Frame := ⟨x₀, x₁, k₀, k₁, F.a⟩

/-- they are rows and columns of `F` -/
structure Inside (F : Frame) (x₀ x₁ k₀ k₁ : ℤ) : Prop where
  rows : F.r₀ ≤ x₀ ∧ x₁ ≤ F.r₁
  cols : F.c₀ ≤ k₀ ∧ k₁ ≤ F.c₁

theorem Inside.row (h : Inside F x₀ x₁ k₀ k₁) (hs : (sub F x₀ x₁ k₀ k₁).Row s) : F.Row s := ⟨h.rows.1.trans hs.1, hs.2.trans h.rows.2⟩
theorem Inside.col (h : Inside F x₀ x₁ k₀ k₁) (hz : (sub F x₀ x₁ k₀ k₁).Col z) : F.Col z := ⟨h.cols.1.trans hz.1, hz.2.trans h.cols.2⟩

theorem Inside.feas (h : Inside F x₀ x₁ k₀ k₁) : (sub F x₀ x₁ k₀ k₁).Feas s z ↔ F.Feas s z ∧ (sub F x₀ x₁ k₀ k₁).Row s ∧ (sub F x₀ x₁ k₀ k₁).Col z :=
  ⟨fun q => ⟨⟨h.row q.1, h.col q.2.1, q.2.2⟩, q.1, q.2.1⟩, fun q => ⟨q.2.1, q.2.2, q.1.2.2⟩⟩

theorem Inside.patch (h : Inside F x₀ x₁ k₀ k₁) :
    (sub F x₀ x₁ k₀ k₁).patch up dn s z ↔ F.patch up dn s z ∧ (sub F x₀ x₁ k₀ k₁).Row s ∧ (sub F x₀ x₁ k₀ k₁).Col z :=
  ⟨fun q => ⟨⟨(h.feas.1 q.1).1, q.2⟩, q.1.1, q.1.2.1⟩, fun q => ⟨h.feas.2 ⟨q.1.1, q.2⟩, q.1.2⟩⟩

theorem Frame.Mono.sub (hF : F.Mono) (h : Inside F x₀ x₁ k₀ k₁) : (sub F x₀ x₁ k₀ k₁).Mono := fun s s' a b l => hF s s' (h.row a) (h.row b) l

theorem Frame.Crossing.sub {σ : ℤ → ℤ → ℤ} (hσ : F.Crossing σ) (h : Inside F x₀ x₁ k₀ k₁) : (sub F x₀ x₁ k₀ k₁).Crossing σ := fun i i' j j' a b c d => by
  obtain ⟨e1, e2, e3⟩ := hσ i i' j j' a b (h.feas.1 c).1 (h.feas.1 d).1
  exact ⟨h.feas.2 ⟨e1, c.1, d.2.1⟩, h.feas.2 ⟨e2, d.1, c.2.1⟩, e3⟩

/-- **"If we restrict `A` to an interval of rows and to the columns `[k₀,k₁]`, then `eq:mask` still holds"**: the scores of the smaller frame change by a patch, too. Difference: none. -/
theorem Frame.ByPatch.sub (hp : F.ByPatch up dn) (h : Inside F x₀ x₁ k₀ k₁) : (sub F x₀ x₁ k₀ k₁).ByPatch up dn := by
  refine ⟨fun s z q => hp.diff s z (h.feas.1 q).1, hp.crossUp.sub h, hp.crossDn.sub h, fun s z s' z' p p' a b x y a1 a2 b1 b2 => ?_⟩
  obtain ⟨p, r, c⟩ := h.patch.1 p
  obtain ⟨p', r', c'⟩ := h.patch.1 p'
  exact h.patch.2 ⟨hp.mask s z s' z' p p' a b x y a1 a2 b1 b2, ⟨r.1.trans a1, a2.trans r'.2⟩, c.1.trans b1, b2.trans c'.2⟩

/-- the clipped ends for any set `A'` that is `A` cut to `[k₀,k₁]` on the lines `D'` -/
theorem IsEnds.clip (h : IsEnds A D lo hi) {A' : ℤ → ℤ → Prop} {D' : ℤ → Prop} (hD : ∀ z, D' z → D z) (hA : ∀ z, D' z → ∀ s, A' s z ↔ A s z ∧ k₀ ≤ s ∧ s ≤ k₁) (hk : k₀ ≤ k₁ + 1) :
    IsEnds A' D' (fun z => min (max (lo z) k₀) (k₁ + 1)) (fun z => max (min (hi z) k₁) (k₀ - 1)) := by
  have m : ∀ z, D' z → ∀ s, A' s z ↔ (lo z ≤ s ∧ s ≤ hi z) ∧ k₀ ≤ s ∧ s ≤ k₁ := fun z hz s => (hA z hz s).trans (and_congr_left fun _ => h.mem z (hD z hz) s)
  refine ⟨fun z hz s => (m z hz s).trans ((clip_ends hk (h.pred (hD z hz))).1 s).symm, fun z hz => ?_, fun z z' hz hz' l => ?_⟩
  · exact (forall_congr' fun s => not_congr (m z hz s)).trans (clip_ends hk (h.pred (hD z hz))).2.1
  · obtain ⟨a, b⟩ := h.anti z z' (hD z hz) (hD z' hz') l
    exact clip_anti a b

/-- **"As ends of the rows we then use `min(max(c₀,k₀),k₁+1)` and `max(min(c₁,k₁),k₀-1)` … they have all the properties in `lem:ends`"**: from any ends of the rows of the patch, on the smaller frame.
Difference: none. (`k₁ = k₀ - 1`, no column, is allowed.) -/
theorem RowEnds.clip (he : RowEnds F up dn κ₀ κ₁) (h : Inside F x₀ x₁ k₀ k₁) (hk : k₀ ≤ k₁ + 1) :
    RowEnds (sub F x₀ x₁ k₀ k₁) up dn (fun s => min (max (κ₀ s) k₀) (k₁ + 1)) (fun s => max (min (κ₁ s) k₁) (k₀ - 1)) :=
  IsEnds.clip he (fun _ => h.row) (fun _ hs _ => h.patch.trans (and_congr_right fun _ => ⟨fun q => q.2, fun q => ⟨hs, q⟩⟩)) hk

/-- **"and for the columns likewise"** -/
theorem ColEnds.clip (he : ColEnds F up dn ρ₀ ρ₁) (h : Inside F x₀ x₁ k₀ k₁) (hx : x₀ ≤ x₁ + 1) :
    ColEnds (sub F x₀ x₁ k₀ k₁) up dn (fun z => min (max (ρ₀ z) x₀) (x₁ + 1)) (fun z => max (min (ρ₁ z) x₁) (x₀ - 1)) :=
  IsEnds.clip he (fun _ => h.col) (fun _ hz _ => h.patch.trans (and_congr_right fun _ => ⟨fun q => q.1, fun q => ⟨q, hz⟩⟩)) hx

/-- **"In an empty row they may differ from `eq:ends` for the restricted patch"**: the patch `{(0,0)}` in the rows `0, 1` and the columns `0 … 3`, restricted to the columns `2, 3`. The clipped `c₀(0)` is
`2`, `eq:ends` gives `4`. -/
theorem clip_differs : let A : ℤ → ℤ → Prop := fun s z => s = 0 ∧ z = 0
    let A' : ℤ → ℤ → Prop := fun s z => A s z ∧ 2 ≤ z ∧ z ≤ 3
    min (max (endLo (swap A) 3 0) 2) (3 + 1) = 2 ∧ endLo (swap A') 3 0 = 4 := by
  intro A A'
  have e1 : endLo (swap A) 3 0 = 0 := by
    have h := endLo_least (A := swap A) (R₀ := 0) (R₁ := 3) (C₀ := 0) (C₁ := 1) (by rintro s z ⟨rfl, rfl⟩; omega) 0
    refine h.unique ⟨Or.inl ⟨0, ⟨rfl, rfl⟩, le_rfl⟩, ?_⟩
    rintro x (⟨z, ⟨rfl, rfl⟩, _⟩ | rfl) <;> omega
  have e2 : endLo (swap A') 3 0 = 4 := by
    have h := endLo_least (A := swap A') (R₀ := 0) (R₁ := 3) (C₀ := 0) (C₁ := 1) (by rintro s z ⟨⟨rfl, rfl⟩, q, _⟩; omega) 0
    refine h.unique ⟨Or.inr rfl, ?_⟩
    rintro x (⟨z, ⟨⟨h1, h2⟩, q, _⟩, _⟩ | rfl) <;> omega
  exact ⟨by rw [e1]; decide, e2⟩

end E
end RangeLIS.PaperText
