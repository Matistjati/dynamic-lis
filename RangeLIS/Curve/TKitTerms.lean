import RangeLIS.Curve.TKitGood
import RangeLIS.Curve.QRawDefs

/-!
# S2 for a group of the induction: what the raw test asks of one touched term, `serve_ok`

**Paper:** `thm:two-dates`.

`serveT T s t C`: for an ordinary term, or the low crossing, its screen between the two dates (O4); for a high cell its layers with the screens of both legs (T2), and the runs of the raw change on its four lines (`edgesT`).
A layer has the name `T.tag C γ`; `layOf`: its meaning, with all pivots of the layer, eligible or not (`Standing.offer`: the others give less).
`serve_ok`: `TermOk` for every term of a generation that lives through the two dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

/-- The layers of the high cell `C`, numbered from `γ`, with the screens of the legs between the dates `s` and `t`. -/
def layersT (tag : ℕ → ℕ) (s t : ℕ) : ℕ → List StandLayer → Steps (List (LegS ℕ))
  | _, [] => do tick; return []
  | γ, l :: E => do
    tick
    let R ← layersT tag s t (γ + 1) E
    return ⟨tag γ, l.p₀, l.p₁, legScreen l l.A s t, legScreen l l.C s t⟩ :: R

/-- **The services of one touched term** between the dates `s ≤ t`. -/
def serveT (T : TermKit) (s t : ℕ) (C : Term) : Steps (TermS ℕ) := do
  tick
  if T.high C then
    let R ← layersT (T.tag C) s t 0 (T.stand C)
    return .high ⟨C.dom, R, edgesT C.dom (T.stand C) s t⟩
  else return .usual ⟨C.dom, T.across C s t⟩

/-- One layer at the two dates, with all its pivots. -/
def layOf (Y : Depth) (C : Term) (l : StandLayer) (s t : ℕ) : Layer where
  FA x p := (C.dom.r₁ ≤ x ∧ x ≤ C.dom.r₂) ∧ l.p₀ ≤ p ∧ p ≤ l.p₁
  FC p j := (l.p₀ ≤ p ∧ p ≤ l.p₁) ∧ C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂
  A d := Y.A C l (if d then t else s)
  C d := Y.C C l (if d then t else s)

theorem layersT_spec (tag : ℕ → ℕ) (s t : ℕ) : ∀ (E : List StandLayer) (γ : ℕ),
    (layersT tag s t γ E).cost = E.length + 1 ∧ (layersT tag s t γ E).val.length = E.length ∧
      ∀ i (h : i < E.length), (layersT tag s t γ E).val[i]? = some ⟨tag (γ + i), E[i].p₀, E[i].p₁, legScreen E[i] E[i].A s t, legScreen E[i] E[i].C s t⟩
  | [], γ => ⟨rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | l :: E, γ => by
    obtain ⟨a1, a2, a3⟩ := layersT_spec tag s t E (γ + 1)
    refine ⟨?_, ?_, fun i h => ?_⟩
    · simp only [layersT, cost_bind, cost_tick, cost_pure, a1, List.length_cons]; omega
    · simp only [layersT, val_bind, val_pure, List.length_cons, a2]
    · cases i with
      | zero => simp [layersT]
      | succ i =>
        simp only [layersT, val_bind, val_pure, List.getElem?_cons_succ, List.getElem_cons_succ]
        rw [a3 i (by simpa using h)]
        rw [show γ + 1 + i = γ + (i + 1) by ring]

variable {B : ℕ} {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {L : LogKit} {D now w : ℕ} {g : Gen} {C : Term} {P₁ P₂ : Price}

/-- One reading of the raw test for the terms. -/
def serveK (P₁ P₂ : Price) (nW K : ℕ) : ℕ := P₁.unit nW K + K + 6 + P₂.unit nW K * (K + 1) * (K + 3) * (K + 1) ^ 2

/-- A generation in use at the readings of two dates serves at both. -/
theorem Scene.serving (h : Scene B N K W I M Y L T D now w) {t : ℕ} (h1 : I.D₀ ≤ t) (h2 : t ≤ D) (hg : g ∈ M.G.V (I.loc W t)) : I.Serving W M.G g D t := by
  have hl : I.loc W t ≤ I.loc W D := Place.loc_mono h1 h2
  refine ⟨Place.date_le h1 (h.good.birth_le hg), ?_⟩
  unfold Place.until_
  split_ifs with c
  · exact h2
  · obtain ⟨v, e, v1, v2⟩ := h.good.ends_exists hl hg c
    rw [h.good.last_ends e v2]
    obtain ⟨a1, a2, a3⟩ := Place.date_spec (I := I) (W := W) h.dates.1 v2
    by_contra k
    have := Place.loc_mono (W := W) (I := I) a1 (not_le.1 k).le
    omega

/-- The events on a term between two dates. -/
theorem Scene.count' (h : Scene B N K W I M Y L T D now w) {r : ℕ} (hg : g ∈ M.G.V r) (hC : C ∈ g.terms) {s t : ℕ} (h1 : I.D₀ ≤ s) (h2 : s ≤ t) (h3 : t ≤ D) :
    evs (I.seen W C.dom) s t = (M.G.stop (I.loc W D)).count C.dom (I.loc W s) (I.loc W t) := by
  obtain ⟨-, r1, r2⟩ := term_range h.good hg hC
  obtain ⟨e1, e2⟩ := h.shows.ends
  rw [stop_count _ (Place.loc_mono (h1.trans h2) h3), h.shows.count_evs ⟨e1 ▸ r1, e2 ▸ r2⟩ h1 h2 (h3.trans h.dates.2)]

/-- The pairs of a term are feasible for the group. -/
theorem Scene.inside (h : Scene B N K W I M Y L T D now w) {r : ℕ} (hg : g ∈ M.G.V r) (hC : C ∈ g.terms) (s t : ℕ) {x j : ℤ} (hx : C.dom.Has x j) : (I.raw W s t).F x j ↔ x ≤ j := by
  obtain ⟨-, r1, r2⟩ := term_range h.good hg hC
  obtain ⟨e1, e2⟩ := h.shows.ends
  unfold Box.Has at hx
  show I.d ≤ x ∧ x ≤ j ∧ j ≤ I.e ↔ x ≤ j
  constructor
  · exact fun a => a.2.1
  · exact fun a => ⟨by omega, a, by omega⟩

section high
variable (h₁ : AcrossGood P₁) (h₂ : EdgesGood P₂) (h : Scene B N K W I M Y L T D now w) {s t : ℕ} (h1 : I.D₀ ≤ s) (h2 : s ≤ t) (h3 : t ≤ D) (hs : g ∈ M.G.V (I.loc W s)) (ht : g ∈ M.G.V (I.loc W t)) (hC : C ∈ g.terms)
include h h1 h2 h3 hs ht hC

/-- The cell of S4. -/
theorem Scene.cell (tm : HighTerm N K W I M Y T D g C) {lay : ℕ → Layer} (hlay : ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → lay (T.tag C γ) = layOf Y C l s t) (e : Bool → Bool → Steps (List Piece)) :
    ((⟨C.dom, (layersT (T.tag C) s t 0 (T.stand C)).val, e⟩ : HighS ℕ).cell lay).Good (I.raw W s t) := by
  obtain ⟨H, st⟩ := tm.stand
  have sS := h.serving h1 (h2.trans h3) hs
  have sT := h.serving (h1.trans h2) h3 ht
  obtain ⟨-, len, get⟩ := layersT_spec (T.tag C) s t (T.stand C) 0
  set R := (layersT (T.tag C) s t 0 (T.stand C)).val
  -- every layer has a meaning
  have is : ∀ γ : Fin R.length, ∃ hγ : γ.1 < (T.stand C).length, lay (R.get γ).name = layOf Y C (T.stand C)[γ.1] s t := fun γ => by
    have hγ : γ.1 < (T.stand C).length := len ▸ γ.2
    refine ⟨hγ, ?_⟩
    have g1 := get γ.1 hγ
    rw [List.getElem?_eq_getElem γ.2, Option.some.injEq] at g1
    rw [List.get_eq_getElem, g1]
    show lay (T.tag C (0 + γ.1)) = _
    rw [Nat.zero_add]
    exact hlay _ _ (List.getElem?_eq_getElem hγ)
  have dd : ∀ d : Bool, I.Serving W M.G g D (if d then t else s) := fun d => by cases d; exacts [sS, sT]
  have rA : ∀ l ∈ T.stand C, (layOf Y C l s t).first.Good := fun l hl => by
    refine ⟨fun a b c d _ _ f1 f2 x j q1 q2 q3 q4 => ⟨⟨f1.1.1.trans q1, q2.trans f2.1.2⟩, f2.2.1.trans q3, q4.trans f1.2.2⟩, fun d a b c c' q1 q2 f1 f2 => ?_, max (max |C.dom.r₁| |C.dom.r₂|) (max |l.p₀| |l.p₁|), fun x p f => ?_⟩
    · exact rising_full.1 (st.legs_rise hl (dd d)).1 a b c c' f1.1.1 q1 f2.1.2 f2.2.1 q2 f1.2.2
    · have f' : (C.dom.r₁ ≤ x ∧ x ≤ C.dom.r₂) ∧ l.p₀ ≤ p ∧ p ≤ l.p₁ := f
      exact ⟨(abs_le_max_abs_abs f'.1.1 f'.1.2).trans (le_max_left _ _), (abs_le_max_abs_abs f'.2.1 f'.2.2).trans (le_max_right _ _)⟩
  have rC : ∀ l ∈ T.stand C, (layOf Y C l s t).last.Good := fun l hl => by
    refine ⟨fun a b c d _ _ f1 f2 x j q1 q2 q3 q4 => ⟨⟨f1.1.1.trans q1, q2.trans f2.1.2⟩, f2.2.1.trans q3, q4.trans f1.2.2⟩, fun d a b c c' q1 q2 f1 f2 => ?_, max (max |l.p₀| |l.p₁|) (max |C.dom.c₁| |C.dom.c₂|), fun p j f => ?_⟩
    · exact rising_full.1 (st.legs_rise hl (dd d)).2 a b c c' f1.1.1 q1 f2.1.2 f2.2.1 q2 f1.2.2
    · have f' : (l.p₀ ≤ p ∧ p ≤ l.p₁) ∧ C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂ := f
      exact ⟨(abs_le_max_abs_abs f'.1.1 f'.1.2).trans (le_max_left _ _), (abs_le_max_abs_abs f'.2.1 f'.2.2).trans (le_max_right _ _)⟩
  constructor
  · intro x j hx
    refine (h.inside hs hC s t hx).2 ?_
    have hx' : (C.dom.r₁ ≤ x ∧ x ≤ C.dom.r₂) ∧ C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂ := hx
    have := tm.apart; omega
  · show 0 < R.length; rw [len]; exact st.some.1
  · intro γ; obtain ⟨hγ, e⟩ := is γ
    show (lay (R.get γ).name).first.Good
    rw [e]; exact rA _ (List.getElem_mem hγ)
  · intro γ; obtain ⟨hγ, e⟩ := is γ
    show (lay (R.get γ).name).last.Good
    rw [e]; exact rC _ (List.getElem_mem hγ)
  · intro γ d x p j hx
    obtain ⟨hγ, e⟩ := is γ
    show (lay (R.get γ).name).FA x p → (lay (R.get γ).name).FC p j → (lay (R.get γ).name).A d x p + (lay (R.get γ).name).C d p j ≤ _
    rw [e]
    exact fun f1 _ => (st.offer _ (List.getElem_mem hγ) _ x j p (dd d).1 (dd d).2 hx f1.2.1 f1.2.2).1
  · intro d x j hx
    have key := st.few (dd d).1 (dd d).2 hx (Q := fun l => ∃ p, (layOf Y C l s t).Hits (I.raw W s t) d x j p) fun l hl hc => by
      obtain ⟨p, q1, q2, q3⟩ := hc
      have hx' : (C.dom.r₁ ≤ x ∧ x ≤ C.dom.r₂) ∧ C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂ := hx
      exact ⟨p, ⟨⟨hx'.1, q1⟩, q1, hx'.2⟩, q3⟩
    show 100 * Nat.card {γ : Fin R.length // ¬ ∃ p, (lay (R.get γ).name).Hits (I.raw W s t) d x j p} ≤ R.length
    refine le_trans (Nat.mul_le_mul_left _ ?_) (key.trans len.ge)
    exact Nat.card_le_card_of_injective (fun γ => ⟨⟨γ.1.1, (is γ.1).1⟩, fun c => γ.2 (by rw [(is γ.1).2]; exact c)⟩) fun γ γ' e => Subtype.ext (Fin.ext (congrArg (fun q => q.1.1) e))

end high
end RangeLIS.Curve.Ind
