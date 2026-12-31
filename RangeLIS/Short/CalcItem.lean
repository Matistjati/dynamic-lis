import RangeLIS.Short.CalcTree

/-!
# Short proof, thm:calc: a box with the paths of its corners

**Paper:** `sec:calc-helper`, "*Boxes*": "We solve the first and last corner of each.  The box at the cut `c` is names × `[x^c_1, x^c_2]`. … `ΔF` is a constant on it, or the box is flagged."

`ItemOk`: a box with two right paths between which few layers are lost; `block_ok`: the question for lem:group-boxes is right (the clause `most` by the lost layers); `open_spec`: the boxes whose names all begin at one cut.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Screen Box Ordered full full_feas)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open Grp (zipT optT there Opt zipT_spec)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {T : Trio τ} {dep ψ : ℕ}

local notation "EE" => envOf T n C W K X u D dep

variable (C W X D) in
/-- **A right box with its paths.** -/
structure ItemOk (ψ : ℕ) (q : Item) : Prop where
  names : q.w₁.i = q.B.r₁ ∧ q.w₂.i = q.B.r₂ ∧ q.B.r₁ ≤ q.B.r₂
  ends : q.w₁.z = q.B.c₁ ∧ q.w₂.z = q.B.c₂ ∧ q.B.c₁ ≤ q.B.c₂
  ways : WayOk C W X D q.w₁ ∧ WayOk C W X D q.w₂
  loss : Loss C W X D ψ (some q.w₁) (some q.w₂)

def Item.Before (q q' : Item) : Prop := q.B.r₂ ≤ q'.B.r₁ ∧ q.B.c₂ ≤ q'.B.c₁

variable (C) in
/-- The box at the cut `c`. -/
def Item.box (q : Item) (c : ℕ) : Box := ⟨q.B.r₁, q.B.r₂, q.w₁.out C.t c, q.w₂.out C.t c⟩

variable (C u D) in
/-- The constant at the cut `c` is right. -/
def Const (q : Item) (c : ℕ) (o : Option ℤ) : Prop := ∀ ξ ∈ o, C.fst c ≤ q.B.r₁ ∧ ∀ i x, (q.box C c).Has i x → C.F D c i x - C.F u c i x = ξ

theorem box_in (A : At b n ω κ cφ cρ C W K X u D src) {q : Item} (h : ItemOk C W X D ψ q) {c : ℕ} (hc : c ≤ C.t) (a : C.fst c ≤ q.B.r₁) :
    C.I.d ≤ q.w₁.out C.t c ∧ q.w₁.out C.t c ≤ q.w₂.out C.t c ∧ q.w₂.out C.t c ≤ C.I.e := by
  have a1 : C.fst c ≤ q.w₁.i := by rw [h.names.1]; exact a
  have i12 : q.w₁.i ≤ q.w₂.i := by rw [h.names.1, h.names.2.1]; exact h.names.2.2
  exact ⟨(h.ways.1.out_in hc a1).1, way_mono A h.ways.1 h.ways.2 i12 (by rw [h.ends.1, h.ends.2.1]; exact h.ends.2.2) hc a1, (h.ways.2.out_in hc (a1.trans i12)).2⟩

/-- Boxes at one cut are ordered. -/
theorem box_before (A : At b n ω κ cφ cρ C W K X u D src) {q q' : Item} (h : ItemOk C W X D ψ q) (h' : ItemOk C W X D ψ q') (o : q.Before q') {c : ℕ} (hc : c ≤ C.t) (a : C.fst c ≤ q.B.r₁) :
    (q.box C c).r₂ ≤ (q'.box C c).r₁ ∧ (q.box C c).c₂ ≤ (q'.box C c).c₁ :=
  ⟨o.1, way_mono A h.ways.2 h'.ways.1 (by rw [h.names.2.1, h'.names.1]; exact o.1) (by rw [h.ends.2.1, h'.ends.1]; exact o.2) hc (by rw [h.names.2.1]; exact a.trans h.names.2.2)⟩

/-! ### The clause `most` -/

theorem quarter {N l : ℕ} (h : L W.n ^ 3 * N ≤ ψ * l) (hψ : 4 * ψ ≤ L W.n ^ 3) : 4 * N ≤ l := by
  have Lp : 0 < L W.n ^ 3 := Nat.pow_pos (by have := Curve.Text.six_le W.n; omega)
  refine Nat.le_of_mul_le_mul_left ?_ Lp
  calc L W.n ^ 3 * (4 * N) = 4 * (L W.n ^ 3 * N) := by ring
    _ ≤ 4 * (ψ * l) := Nat.mul_le_mul_left _ h
    _ = (4 * ψ) * l := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hψ

theorem count_zip {α β γ : Type} (f : α × β → Bool) (g : γ × ℕ → Bool) : ∀ (ps : List α) (ps' : List β) (ls : List γ) (k : ℕ), ps.length = ls.length → ps'.length = ls.length →
    (∀ q a b l, ps[q]? = some a → ps'[q]? = some b → ls[q]? = some l → f (a, b) = true → g (l, k + q) = true) → (List.zip ps ps').countP f ≤ (ls.zipIdx k).countP g
  | [], _, _, _, _, _, _ => by simp
  | _ :: _, [], _, _, _, _, _ => by simp
  | a :: ps, b :: ps', [], _, h, _, _ => by simp at h
  | a :: ps, b :: ps', l :: ls, k, h, h', H => by
    have ih := count_zip f g ps ps' ls (k + 1) (by simpa using h) (by simpa using h') fun q a b l h1 h2 h3 h4 => by
      have := H (q + 1) a b l (by simpa using h1) (by simpa using h2) (by simpa using h3) h4
      rwa [show k + (q + 1) = k + 1 + q by omega] at this
    have h0 : f (a, b) = true → g (l, k) = true := by simpa using H 0 a b l rfl rfl rfl
    rw [List.zip_cons_cons, List.zipIdx_cons, List.countP_cons, List.countP_cons]
    by_cases e : f (a, b) = true
    · rw [if_pos e, if_pos (h0 e)]; omega
    · rw [if_neg e]; omega

theorem said_of {f j q : ℕ} {r : Rep} {ps : List (Option ℤ)} {t : Pass.Term} {l : LayerView} {o : Option ℤ} (e : r.high = some (j, ps)) (e' : ps[q]? = some o) (hs : t.Site r.x ∧ t.End r.z) (h : Fine C W D f r j q t l) : o.isNone = false := by
  obtain ⟨ps', p, h1, h2⟩ := (h hs.1).1 hs.2
  rw [e] at h1; cases h1
  rw [e'] at h2; cases h2; rfl

/-- "By (eq:lost) these are at least `3/4 Q` layers." -/
theorem corner_most {f : ℕ} {r r' : Rep} (h : RepOk C W (X.group f) D f r) (h' : RepOk C W (X.group f) D f r') (hl : Lost C W X D f ψ (some r) (some r')) (hψ : 4 * ψ ≤ L W.n ^ 3) :
    ∀ j ps, r.high = some (j, ps) → ∀ ps', r'.high = some (j, ps') → 4 * ((List.zip ps ps').countP fun x => x.1.isNone || x.2.isNone) ≤ ps.length := by
  intro j ps e ps' e'
  obtain ⟨σ, ls, a1, a2, a3, a4, -⟩ := h.some_ j ps e
  obtain ⟨σ', ls', b1, b2, b3, b4, -⟩ := h'.some_ j ps' e'
  rw [a1] at b1; cases b1
  rw [a2] at b2; cases b2
  classical
  rw [a4]
  refine quarter (le_trans (Nat.mul_le_mul_left _ ?_) (hl j σ ls a1 a2)) hψ
  refine count_zip _ _ ps ps' ls 0 a4 b4 fun q x y l h1 h2 _ h4 => decide_eq_true fun g => ?_
  rw [Nat.zero_add] at g
  have s1 := said_of e h1 a3 (g.1 r rfl)
  have s2 := said_of e' h2 b3 (g.2 r' rfl)
  simp [s1, s2] at h4

/-- **The question for a box is right.** -/
theorem block_ok (A : At b n ω κ cφ cρ C W K X u D src) {q : Item} (h : ItemOk C W X D ψ q) (hψ : 4 * ψ ≤ L W.n ^ 3) {c : ℕ} (hc : c < C.t) {ξ : ℤ} (hs : Const C u D q c (some ξ)) :
    ∃ r r', q.w₁.at_ c = some r ∧ q.w₂.at_ c = some r' ∧ (⟨q.box C (c + 1), r, r', ξ⟩ : Block).Ok C W (X.group (c + 1)) D (c + 1) u := by
  obtain ⟨a, hx⟩ := hs ξ rfl
  have a1 : C.fst c ≤ q.w₁.i := by rw [h.names.1]; exact a
  have a2 : C.fst c ≤ q.w₂.i := by rw [h.names.2.1]; exact a.trans h.names.2.2
  obtain ⟨r, r1, -⟩ := h.ways.1.on c hc a1
  obtain ⟨r', r1', -⟩ := h.ways.2.on c hc a2
  obtain ⟨-, r2, r3, r4, r5⟩ := h.ways.1.rep hc r1
  obtain ⟨-, r2', r3', r4', r5'⟩ := h.ways.2.rep hc r1'
  have hl := h.loss c hc
  simp only [Option.bind_some, r1, r1'] at hl
  refine ⟨r, r', r1, r1', ⟨r3.trans h.names.1, r3'.trans h.names.2.1, h.names.2.2⟩, ⟨r4, r4', (box_in A h hc ((A.calc_.suffix.1 c hc).trans a)).2.1⟩, ⟨r2, r2'⟩, fun i x i1 i2 x1 x2 => ?_, corner_most r2 r2' hl hψ⟩
  exact hx i x ⟨⟨i1, i2⟩, by show q.w₁.out C.t c ≤ x; rw [r5]; exact x1, by show x ≤ q.w₂.out C.t c; rw [r5']; exact x2⟩

/-! ### Lists -/

variable (n C W X D) in
/-- The boxes of one call. -/
structure Items {N : ℕ} (ψ : ℕ) (q : Fin N → Item) : Prop where
  ok : ∀ i, ItemOk C W X D ψ (q i)
  ord : ∀ i j, i < j → (q i).Before (q j)
  small : N ≤ n ^ 2
  few : 4 * ψ ≤ L W.n ^ 3

/-- `1` for a flag. -/
def flag (o : Option ℤ) : ℕ := if o.isNone then 1 else 0

theorem flag_sum (R : List (Option ℤ)) : (R.map flag).sum = R.countP Option.isNone := by
  induction R with
  | nil => rfl
  | cons o R ih => rw [List.map_cons, List.sum_cons, ih, List.countP_cons]; unfold flag; omega

/-- **The boxes whose names all begin at the cut `c`.** -/
theorem open_spec {N : ℕ} {q : Fin N → Item} (A : At b n ω κ cφ cρ C W K X u D src) (H : Items n C W X D ψ q) {c : ℕ} (hc : c ≤ C.t) :
    ∃ v : Fin N → Option (Option ℤ), (openT EE c (List.ofFn q)).val = List.ofFn (fun i => (v i).join) ∧ (∀ i, Const C u D (q i) c (v i).join) ∧
      (∀ i, C.fst c ≤ (q i).B.r₁ → (c = 0 ∨ (q i).B.r₂ < C.fst (c - 1)) → v i ≠ none) ∧ (openT EE c (List.ofFn q)).cost ≤ κ * (N + 1) + cρ * C.evts W u D c + 4 * (N + 1) ∧ sumO flag v ≤ cφ * C.evts W u D c := by
  obtain ⟨r₁, good, hr⟩ := enter_side A hc
  set U : Fin N → Option Box := fun i => if (EE).enters c (q i).B.r₁ && (EE).enters c (q i).B.r₂ then some ((q i).box C c) else none with hU
  have some_ : ∀ i x, U i = some x → x = (q i).box C c ∧ (C.fst c ≤ (q i).B.r₁ ∧ (q i).B.r₂ ≤ r₁) := fun i x h => by
    simp only [hU] at h
    split_ifs at h with g
    rw [Bool.and_eq_true] at g
    have g1 := enters_iff.1 g.1; have g2 := enters_iff.1 g.2
    exact ⟨by cases h; rfl, g1.1, (hr _ (by rw [← (H.ok i).names.2.1]; exact (H.ok i).ways.2.name.2) g2).2⟩
  have mem : ∀ x ∈ there (List.ofFn U), x.In (full (C.fst c) r₁ C.I.d C.I.e) := fun x hx => by
    obtain ⟨i, e⟩ := Grp.reduce_mem hx
    obtain ⟨rfl, h1, h2⟩ := some_ i x e
    obtain ⟨b1, b2, b3⟩ := box_in A (H.ok i) hc h1
    refine ⟨⟨(H.ok i).names.2.2, b2⟩, fun p j hp => full_feas.2 ?_⟩
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
    exact ⟨⟨h1.trans p1, le_trans p2 h2⟩, b1.trans p3, le_trans p4 b3⟩
  have ord : Ordered (there (List.ofFn U)) := Grp.reduce_pairwise fun i j ij x hx y hy => by
    obtain ⟨rfl, h1, -⟩ := some_ i x hx
    obtain ⟨rfl, -⟩ := some_ j y hy
    exact box_before A (H.ok i) (H.ok j) (H.ord i j ij) hc h1
  obtain ⟨g1, g2, g3⟩ := good.test _ mem ord
  obtain ⟨v, v1, v2, v3, v4⟩ := opt_fn (R := fun (b : Box) (o : Option ℤ) => ∀ ξ ∈ o, ∀ i z, b.Has i z → C.F D c i z - C.F u c i z = ξ) flag ⟨g1, g3, (flag_sum _).trans_le g2⟩
  have eU : (List.ofFn q).map (fun q : Item => if (EE).enters c q.B.r₁ && (EE).enters c q.B.r₂ then some (q.at_ EE c) else none) = List.ofFn U := by rw [List.map_ofFn]; rfl
  have v1' : (optT (X.enter c).diff.test (List.ofFn U)).val = List.ofFn v := v1
  refine ⟨v, ?_, fun i ξ hξ => ?_, fun i h1 h2 e => ?_, ?_, v4⟩
  · unfold openT
    simp only [val_bind, val_mapL, eU]
    change List.map Option.join (optT (X.enter c).diff.test (List.ofFn U)).val = _
    rw [v1', List.map_ofFn]; rfl
  · rcases v2 i with ⟨e, -⟩ | ⟨x, y, e1, e2, h⟩
    · rw [e] at hξ; cases hξ
    · obtain ⟨rfl, h1, -⟩ := some_ i x e1
      rw [e2] at hξ
      exact ⟨h1, h ξ hξ⟩
  · rcases v2 i with ⟨-, e'⟩ | ⟨x, y, -, e2, -⟩
    · have n1 := (H.ok i).names.2.2
      simp only [hU] at e'
      rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨enters_iff.2 ⟨h1, h2.imp_right (by omega)⟩, enters_iff.2 ⟨h1.trans n1, h2⟩⟩)] at e'
      cases e'
    · rw [e] at e2; cases e2
  · unfold openT
    simp only [val_bind, cost_bind, val_mapL, cost_mapL, eU, List.length_ofFn]
    change N + 1 + ((optT (X.enter c).diff.test (List.ofFn U)).cost + ((optT (X.enter c).diff.test (List.ofFn U)).val.length + 1)) ≤ _
    rw [v1', List.length_ofFn]
    have : κ * ((there (List.ofFn U)).length + 1) ≤ κ * (N + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Grp.reduce_length U))
    omega

end

end RangeLIS.Short.Calcul
