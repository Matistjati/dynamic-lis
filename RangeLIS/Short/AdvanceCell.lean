import RangeLIS.Short.ShortSizeKitCell

/-!
# Short proof: one live maximum for all names, and its renewal

**Paper:** the desk (D2), `lem:renew`, *Live maxima* in the proof of `lem:advance`.

| text | here |
|---|---|
| "for each name `i` a live maximum"; "A live maximum that has never been changed is not stored; it is started when it is used." | a **cell** `Cel`: `base i` has the initial functions of the name `i`; `got` has the versions of the names that have changed; `cur i` finds the present version |
| "let the weights of name `i` be normalised: we subtract the value of the profile at the first site of the term" | the cell keeps the normalised weights; `Cel.old` adds the value again (`Solver.lift`) |
| lem:renew: "one gets the live maximum for `ω'` and `σ'` and the runs of `g' - g`" | `Cel.renewT`, `renew_spec`; the price `ρ` of the screen may be any number and is added to the time |
| "`Lemma renew` reads only the new scores and old stores. So no chain of older states arises." | the bases stay as they are; no program for scores is stored in a cell after its birth |
-/

/-!
**The clock `a`** (`ShortSizeKitCell.lean`): in `Cel.At` it bounds the weights, scores and first functions of one name, in `Cel.Fits` all stored numbers (`≤ 100 a² + a`).  A renewal moves it by `k + |ws| + 1`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf (Dual.Base Dual.Roots Dual.Is Dual.ReadsMat Dual.start Dual.liveGood)
open RangeLIS.BelowHalf.Meet (Mat Rising Top Wins Sits Shape)
open RangeLIS.BelowHalf.Store (Vec vecGood)
open OldRow (Old)
open DynLIS.CubeOuter (Price lg)

/-- One live maximum for the names `i₀, i₀ + 1, …`; their numbers have `d` binary digits. -/
structure Cel where
  i₀ : ℤ
  d : ℕ
  base : ℤ → Dual.Base
  got : Dic Dual.Roots

theorem Dic.getT_cost_eq {β : Type} : ∀ (d k : ℕ) (t : Dic β), (Dic.getT d k t).cost = d + 1
  | 0, k, t => by cases t <;> simp [Dic.getT]
  | d + 1, k, t => by
    have a := Dic.getT_cost_eq d (k / 2) t.left
    have b := Dic.getT_cost_eq d (k / 2) t.right
    unfold Dic.getT; split_ifs <;> simp only [cost_bind, cost_tick] <;> omega

namespace Cel

/-- The present version of the name `i`. -/
def cur (K : Cel) (i : ℤ) : Steps Dual.Roots := do
  let o ← K.got.getT K.d (i - K.i₀).toNat
  match o with
  | some R => return R
  | none => Dual.start (K.base i)

/-- **The renewal of one name**: `m` reads the old scores, `Q` is the screen of their change, `ws` are the changes of the weights by one. -/
def renewT (K : Cel) (i : ℤ) (m : Entry) (Q : Screen) (ws : List (Bool × ℤ × ℤ)) : Steps (Cel × List Piece) := do
  let R ← K.cur i
  let r ← swapT (K.base i) m Q R ws
  let g ← K.got.putT r.1 K.d (i - K.i₀).toNat
  return ({ K with got := g }, r.2)

/-- What a calculation asks: `S` reads the present scores, `F` the profiles, `X₀` is the first site.  The version of a name goes together with the constant that is missing in its weights. -/
def old (K : Cel) (X₀ : ℤ) (F S : Entry) (G : Entry) : Old (Dual.Roots × ℤ) where
  live i := (live (K.base i) S).lift
  start i := do
    let R ← K.cur i
    let c ← F i X₀
    return (R, c)
  F := G
  S := S

/-- **The version of the name `i` is right** for the weights `w` and the scores `S`, and its numbers are small. -/
def At (K : Cel) (κ a : ℕ) (r0 r1 c0 c1 i : ℤ) (w : ℤ → ℤ) (S : Mat) : Prop :=
  ((K.base i).lo = r0 ∧ (K.base i).hi = r1 ∧ (K.base i).x0 = c0 ∧ (K.base i).x1 = c1) ∧ ∃ M₀ b₀ G₀ g₀ u₀, (K.base i).Good κ (full r0 r1 c0 c1) M₀ b₀ G₀ g₀ u₀ ∧
    (∃ G, Dual.Is (K.base i) (full r0 r1 c0 c1) b₀ G₀ g₀ u₀ (K.cur i).val S w G) ∧ (K.cur i).cost ≤ κ ∧ CelSm (K.base i) a r0 r1 c0 c1 w S

/-- The sizes: `n` bounds both axes, and the dictionary has a place for each name `… i₁`. -/
structure Fits (K : Cel) (n κ a : ℕ) (r0 r1 c0 c1 i₁ : ℤ) : Prop where
  rows : r0 ≤ r1 ∧ r1 - r0 ≤ n
  cols : c0 ≤ c1 ∧ c1 - c0 ≤ n
  names : i₁ - K.i₀ < 2 ^ K.d
  deep : K.d + 1 ≤ κ
  small : K.got.All (Sm a)

theorem Fits.later {K : Cel} {n κ a a' : ℕ} {r0 r1 c0 c1 i₁ : ℤ} (h : K.Fits n κ a r0 r1 c0 c1 i₁) (l : a ≤ a') : K.Fits n κ a' r0 r1 c0 c1 i₁ :=
  { h with small := h.small.imp fun _ q => q.mono l }

/-- The version that is used is small, stored or not. -/
theorem cur_sm {K : Cel} {a : ℕ} (h : K.got.All (Sm a)) (i : ℤ) : SmF a (K.cur i).val := by
  have g := Dic.All.get K.d (i - K.i₀).toNat K.got h
  simp only [cur, val_bind]
  cases e : (K.got.getT K.d (i - K.i₀).toNat).val with
  | none => exact start_sm a _
  | some R => exact (g R e).1

end Cel

/-! ### Equal weights and scores -/

section
variable {B : Dual.Base} {r0 r1 c0 c1 : ℤ} {b₀ G₀ g₀ u₀ b b' G : ℤ → ℤ} {M M' : Mat} {R : Dual.Roots}

theorem is_congr (hB : B.lo = r0 ∧ B.hi = r1) (h : Dual.Is B (full r0 r1 c0 c1) b₀ G₀ g₀ u₀ R M b G) (eb : ∀ p, r0 ≤ p → p ≤ r1 → b' p = b p)
    (eM : ∀ p z, (full r0 r1 c0 c1).Feas p z → M' p z = M p z) : Dual.Is B (full r0 r1 c0 c1) b₀ G₀ g₀ u₀ R M' b' G := by
  have row : ∀ {p z}, (full r0 r1 c0 c1).Feas p z → r0 ≤ p ∧ p ≤ r1 := fun k => (feas_full.1 k).1
  have sits : ∀ z x, Sits (full r0 r1 c0 c1) M' G z x ↔ Sits (full r0 r1 c0 c1) M G z x := fun z x => by
    constructor
    · rintro ⟨f, a⟩; exact ⟨f, fun y k => by have := a y k; rwa [eM z x f, eM z y k] at this⟩
    · rintro ⟨f, a⟩; exact ⟨f, fun y k => by have := a y k; rwa [eM z x f, eM z y k]⟩
  obtain ⟨u, u1, u2, u3⟩ := h.rootU
  obtain ⟨g, g1, g2⟩ := h.rootZ
  refine ⟨rising_full.2 fun u v b c h1 h2 h3 h4 h5 h6 => by
    rw [eM u b (feas_full.2 (by omega)), eM u c (feas_full.2 (by omega)), eM v b (feas_full.2 (by omega)), eM v c (feas_full.2 (by omega))]
    exact rising_full.1 h.rising u v b c h1 h2 h3 h4 h5 h6, ⟨fun z x f => ?_, fun x hx => ?_⟩, h.rootB.congr fun p a c => (eb p (by omega) (by omega)).symm, h.rootG,
    ⟨u, u1, fun z hz => (sits z _).2 (u2 z hz), u3⟩, g, g1, fun z x s => ?_⟩
  · rw [eb z (row f).1 (row f).2, eM z x f]; exact h.top.le z x f
  · obtain ⟨z, f, e⟩ := h.top.hit x hx
    exact ⟨z, f, by rw [eb z (row f).1 (row f).2, eM z x f]; exact e⟩
  · have s' := (sits z x).1 s
    rw [eb z (row s'.1).1 (row s'.1).2, eM z x s'.1]; exact g2 z x s'

end

namespace Cel
variable {K : Cel} {n κ a : ℕ} {r0 r1 c0 c1 i i₁ : ℤ} {w w' : ℤ → ℤ} {S S' : Mat}

theorem At.congr (h : K.At κ a r0 r1 c0 c1 i w S) (ew : ∀ p, r0 ≤ p → p ≤ r1 → w' p = w p) (eS : ∀ p z, (full r0 r1 c0 c1).Feas p z → S' p z = S p z) : K.At κ a r0 r1 c0 c1 i w' S' := by
  obtain ⟨ax, M₀, b₀, G₀, g₀, u₀, hB, ⟨G, hG⟩, hc, sm⟩ := h
  exact ⟨ax, M₀, b₀, G₀, g₀, u₀, hB, ⟨G, is_congr ⟨ax.1, ax.2.1⟩ hG ew eS⟩, hc, sm.congr ew eS⟩

theorem At.mono {κ' : ℕ} (h : K.At κ a r0 r1 c0 c1 i w S) (l : κ ≤ κ') : K.At κ' a r0 r1 c0 c1 i w S := by
  obtain ⟨ax, M₀, b₀, G₀, g₀, u₀, hB, hG, hc, sm⟩ := h
  exact ⟨ax, M₀, b₀, G₀, g₀, u₀, OldRow.baseMono hB l, hG, hc.trans l, sm⟩

theorem At.later {a' : ℕ} (h : K.At κ a r0 r1 c0 c1 i w S) (l : a ≤ a') : K.At κ a' r0 r1 c0 c1 i w S := by
  obtain ⟨ax, M₀, b₀, G₀, g₀, u₀, hB, hG, hc, sm⟩ := h
  exact ⟨ax, M₀, b₀, G₀, g₀, u₀, hB, hG, hc, sm.mono l⟩

theorem At.rising (h : K.At κ a r0 r1 c0 c1 i w S) : Rising (full r0 r1 c0 c1) S := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, hG⟩, _⟩ := h
  exact hG.rising

end Cel

/-! ### What a calculation asks -/

/-- **A right cell is a right old state** of `lem:old-row`, for the weights `F i` that differ from the normalised ones by `F i X₀`. -/
theorem cel_old : ∃ P : Price, ∀ (n κ a : ℕ) (K : Cel) (r0 r1 c0 c1 i0 i1 X₀ : ℤ) (N F S : Mat) (c : ℤ → ℤ) (f g s : Entry), r1 - r0 ≤ n → c1 - c0 ≤ n → (∀ i, i0 ≤ i → i ≤ i1 → K.At κ a r0 r1 c0 c1 i (N i) S) →
    (∀ i p, i0 ≤ i → i ≤ i1 → r0 ≤ p → p ≤ r1 → F i p = N i p + c i) → (∀ i, i0 ≤ i → i ≤ i1 → (f i X₀).val = c i ∧ (f i X₀).cost ≤ κ) → g.Reads (full i0 i1 r0 r1) F κ → s.Reads (full r0 r1 c0 c1) S κ →
    ∃ I, (K.old X₀ f s g).Good r0 r1 c0 c1 i0 i1 F S I (P.unit n κ) := by
  obtain ⟨P₁, h₁⟩ := Dual.liveGood
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + 2 * κ := by cheap
  refine ⟨P, fun n κ a K r0 r1 c0 c1 i0 i1 X₀ N F S c f g s h1 h2 hK hF hf hg hs => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  have key : ∀ i, ∃ I : Dual.Roots × ℤ → (ℤ → ℤ) → Prop, i0 ≤ i → i ≤ i1 → ((live (K.base i) s).lift).Good (full r0 r1 c0 c1) S (P₁.unit n κ) I ∧ I ((K.cur i).val, c i) (F i) := fun i => by
    by_cases hi : i0 ≤ i ∧ i ≤ i1
    · obtain ⟨⟨a1, a2, a3, a4⟩, M₀, b₀, G₀, g₀, u₀, hB, ⟨G, hG⟩, -⟩ := hK i hi.1 hi.2
      have l := live_solver h₁ hB (by rw [a1, a2]; exact h1) (by rw [a3, a4]; exact h2) (m := s) hs
      refine ⟨_, fun _ _ => ⟨solver_lift l, ⟨fun p => F i p - c i, ⟨G, is_congr ⟨a1, a2⟩ hG (fun p p1 p2 => by have := hF i p hi.1 hi.2 p1 p2; omega) fun _ _ _ => rfl⟩, fun p => by simp⟩⟩⟩
    · exact ⟨fun _ _ => True, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose I hI using key
  refine ⟨I, fun i a b => OldRow.Solver.Good.mono' (hI i a b).1 (by omega), fun i a b => ?_, fun i p a b c d => ?_, fun p z a b c d => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hK i a b
    obtain ⟨e, l⟩ := hf i a b
    simp only [Cel.old, val_bind, val_pure, cost_bind, cost_pure, e]
    exact ⟨(hI i a b).2, by omega⟩
  · exact ⟨(hg i p (feas_full.2 ⟨⟨a, b⟩, c, d⟩)).1, (hg i p (feas_full.2 ⟨⟨a, b⟩, c, d⟩)).2.trans (by omega)⟩
  · exact ⟨(hs p z (feas_full.2 ⟨⟨a, b⟩, c, d⟩)).1, (hs p z (feas_full.2 ⟨⟨a, b⟩, c, d⟩)).2.trans (by omega)⟩

/-! ### Renewal -/

/-- A maximum is determined by its weights and scores. -/
theorem top_same {r0 r1 c0 c1 : ℤ} {w G H : ℤ → ℤ} {S : Mat} (h : Top (full r0 r1 c0 c1) w S G) (h' : Top (full r0 r1 c0 c1) w S H) {z : ℤ} (z1 : c0 ≤ z) (z2 : z ≤ c1) : H z = G z := by
  obtain ⟨p, f, e⟩ := h.hit z (col_full.2 ⟨z1, z2⟩)
  obtain ⟨q, f', e'⟩ := h'.hit z (col_full.2 ⟨z1, z2⟩)
  have := h.le q z f'; have := h'.le p z f; omega

theorem runs_tops {r0 r1 c0 c1 x0 x1 : ℤ} {w w' G G' H H' : ℤ → ℤ} {S S' : Mat} {L : List Piece} (e0 : x0 = c0) (e1 : x1 = c1) (h : Top (full r0 r1 c0 c1) w S G) (h' : Top (full r0 r1 c0 c1) w' S' G')
    (t : Top (full r0 r1 c0 c1) w S H) (t' : Top (full r0 r1 c0 c1) w' S' H') (s : Runs (fun z => G' z - G z) x0 x1 L) : Runs (fun z => H' z - H z) c0 c1 L := by
  subst e0; subst e1
  exact ⟨splits_congr (fun z z1 z2 => by rw [top_same h t z1 z2, top_same h' t' z1 z2]) s.1, s.2⟩

/-- **lem:renew for one name of a cell**: the weights change by the sum of `ws`, the scores by a path of `k` patches with the screen `Q`.  The other names keep their versions. -/
theorem renew_spec : ∃ P : Price, ∀ (n κ a φ ρ k : ℕ) (K : Cel) (r0 r1 c0 c1 i i₁ : ℤ) (w : ℤ → ℤ) (S S' : Mat) (m : Entry) (Q : Screen) (ws : List (Bool × ℤ × ℤ)),
    K.Fits n κ a r0 r1 c0 c1 i₁ → K.i₀ ≤ i → i ≤ i₁ → K.At κ a r0 r1 c0 c1 i w S → m.Reads (full r0 r1 c0 c1) S κ → Path (full r0 r1 c0 c1) k S S' → Q.Good (full r0 r1 c0 c1) (fun p z => S' p z - S p z) κ φ ρ →
    let r := K.renewT i m Q ws
    r.val.1.Fits n κ (a + (k + ws.length + 1)) r0 r1 c0 c1 i₁ ∧ (r.val.1.i₀ = K.i₀ ∧ r.val.1.d = K.d) ∧ r.val.1.At κ (a + (k + ws.length + 1)) r0 r1 c0 c1 i (fun p => w p + total ws p) S' ∧
      (∀ κ' a' q0 q1 d0 d1 j v T, K.i₀ ≤ j → j ≤ i₁ → j ≠ i → K.At κ' a' q0 q1 d0 d1 j v T → r.val.1.At κ' a' q0 q1 d0 d1 j v T) ∧
      (∀ G G', Top (full r0 r1 c0 c1) w S G → Top (full r0 r1 c0 c1) (fun p => w p + total ws p) S' G' → Runs (fun z => G' z - G z) c0 c1 r.val.2) ∧
      r.val.2.length ≤ 2 * (k + ws.length) + 1 ∧ r.cost ≤ P.unit n κ * (k + ws.length + φ + ρ + 1) := by
  obtain ⟨P₁, h₁⟩ := swapGood
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + 2 * κ := by cheap
  refine ⟨P, fun n κ a φ ρ k K r0 r1 c0 c1 i i₁ w S S' m Q ws fit i0 i1 hK hm hp hQ => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  obtain ⟨⟨a1, a2, a3, a4⟩, M₀, b₀, G₀, g₀, u₀, hB, ⟨G, hG⟩, hc, sm⟩ := hK
  have new := swap_sm ⟨a1, a2, a3, a4⟩ hB fit.rows.2 fit.cols.2 (ws := ws) hG hm hp hQ sm (Cel.cur_sm fit.small i)
  have eS : full (K.base i).lo (K.base i).hi (K.base i).x0 (K.base i).x1 = full r0 r1 c0 c1 := by rw [a1, a2, a3, a4]
  have key := h₁ n κ φ ρ k (K.base i) M₀ b₀ G₀ g₀ u₀ (by rw [eS]; exact hB) (by have := fit.rows; omega) (by have := fit.cols; omega) (K.cur i).val S S' w G m Q ws
    (by rw [eS]; exact hG) (by rw [eS]; exact hm) (by rw [eS]; exact hp) (by rw [eS]; exact hQ)
  rw [eS] at key
  dsimp only at key
  obtain ⟨G', s1, s2, s3, s4⟩ := key
  have num : ∀ j, K.i₀ ≤ j → j ≤ i₁ → (j - K.i₀).toNat < 2 ^ K.d := fun j j0 j1 => by
    have := fit.names
    have e : ((2 ^ K.d : ℕ) : ℤ) = 2 ^ K.d := by push_cast; rfl
    omega
  set R' := (swapT (K.base i) m Q (K.cur i).val ws).val with eR
  have all : (K.got.putT R'.1 K.d (i - K.i₀).toNat).val.All (Sm (a + (k + ws.length + 1))) := Dic.All.put ⟨new, (sm.move hp ws).frames ⟨a1, a2, a3, a4⟩ s1⟩ _ _ _ (fit.small.imp fun _ q => q.mono (Nat.le_add_right _ _))
  set K' : Cel := { K with got := (K.got.putT R'.1 K.d (i - K.i₀).toNat).val } with eK
  have rv : (K.renewT i m Q ws).val = (K', R'.2) := rfl
  have rc : (K.renewT i m Q ws).cost = (K.cur i).cost + ((swapT (K.base i) m Q (K.cur i).val ws).cost + ((K.got.putT R'.1 K.d (i - K.i₀).toNat).cost + 0)) := rfl
  have get : ∀ j, K.i₀ ≤ j → j ≤ i₁ → (K'.got.getT K.d (j - K.i₀).toNat).val = if j = i then some R'.1 else (K.got.getT K.d (j - K.i₀).toNat).val := fun j j0 j1 => by
    rw [eK, Dic.getT_putT _ _ _ _ _ (num i i0 i1) (num j j0 j1)]
    exact if_congr (by omega) rfl rfl
  have curv : ∀ j, (K'.cur j).val = (match (K'.got.getT K.d (j - K.i₀).toNat).val with | some R => return R | none => Dual.start (K.base j) : Steps Dual.Roots).val := fun j => rfl
  have curc : ∀ j, (K'.cur j).cost = (K'.got.getT K.d (j - K.i₀).toNat).cost + (match (K'.got.getT K.d (j - K.i₀).toNat).val with | some R => return R | none => Dual.start (K.base j) : Steps Dual.Roots).cost := fun j => rfl
  have deep : ∀ j, (K'.got.getT K.d (j - K.i₀).toNat).cost ≤ κ := fun j => (Dic.getT_cost _ _ _).trans fit.deep
  intro r
  have rv : r.val = (K', R'.2) := rv
  have rc : r.cost = _ := rc
  rw [rv]
  refine ⟨⟨fit.rows, fit.cols, fit.names, fit.deep, all⟩, ⟨rfl, rfl⟩, ⟨⟨a1, a2, a3, a4⟩, M₀, b₀, G₀, g₀, u₀, hB, ⟨G', ?_⟩, ?_, sm.move hp ws⟩, fun κ' a' q0 q1 d0 d1 j v T j0 j1 ne h => ?_, fun H H' t t' => ?_, s3, ?_⟩
  · rw [curv, get i i0 i1, if_pos rfl]; exact s1
  · rw [curc, get i i0 i1, if_pos rfl]; exact deep i
  · obtain ⟨ax, N₀, b₁, G₁, g₁, u₁, hB₁, ⟨G₂, hG₂⟩, hc₂, sm₂⟩ := h
    have e := get j j0 j1
    rw [if_neg ne] at e
    refine ⟨ax, N₀, b₁, G₁, g₁, u₁, hB₁, ⟨G₂, ?_⟩, ?_, sm₂⟩
    · rw [curv, e]; exact hG₂
    · have o : (K.cur j).cost = (K.got.getT K.d (j - K.i₀).toNat).cost + (match (K.got.getT K.d (j - K.i₀).toNat).val with | some R => return R | none => Dual.start (K.base j) : Steps Dual.Roots).cost := rfl
      rw [o, Dic.getT_cost_eq] at hc₂
      rw [curc, e, Dic.getT_cost_eq]
      exact hc₂
  · dsimp only
    have s2' : Runs (fun j => G' j - G j) (K.base i).x0 (K.base i).x1 R'.2 := by rw [eR]; exact s2
    have q := runs_tops a3 a4 hG.top s1.top t t' s2'
    exact q
  · rw [rc]
    have q1 := Dic.putT_cost R'.1 K.d (i - K.i₀).toNat K.got
    have q2 := fit.deep
    calc _ ≤ P₁.unit n κ * (k + ws.length + φ + ρ + 1) + 2 * κ * 1 := by omega
      _ ≤ P₁.unit n κ * (k + ws.length + φ + ρ + 1) + 2 * κ * (k + ws.length + φ + ρ + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (P₁.unit n κ + 2 * κ) * (k + ws.length + φ + ρ + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ pr

end RangeLIS.Short
