import RangeLIS.Curve.THLayer

/-!
# One layer of a large high cell: the edge trees at the birth, at an event and at an adoption

**Paper:** `lem:adoptions`, `lem:edges`, `lem:endpoints`.

* `trees_birth`: `layerT` stores the four trees of T2 for the direct profiles at the birth.
* `trees_hit`: an event on the span does not touch them.
* `trees_adopt`: an adoption at the date `D = tms (size + 1)` adds the trees for the new profiles; **"all older versions stay readable"**: the older profiles have the same values, so the older trees are still those of T2 (`Layer.old`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little.Log

open Steps
open DynLIS.CubeOuter (Price lg)

variable {α : Type} {n : ℕ} {L : Log α} {date : ℕ → ℕ} {ver : ℕ → α}

/-- The version of an adoption date. -/
theorem Is.at_date (h : L.Is n date ver) {i : ℕ} (hi : i ≤ L.size) : (L.at_ (date i)).val = some (ver i) ∧ (L.at_ (date i)).cost ≤ 2 * Log.price.1.unit n 0 := by
  obtain ⟨-, g, f⟩ := (Log.price.2 α n).2 L date ver h
  obtain ⟨⟨f1, f2, f3⟩, f4⟩ := f (date i) (h.mono.monotone (Nat.zero_le i))
  have e : (L.find (date i)).val = i := by
    rw [f3, Nat.findGreatest_eq_iff]
    exact ⟨hi, fun _ => le_rfl, fun m h1 _ h3 => absurd (h.mono h1) (not_lt.2 h3)⟩
  obtain ⟨g1, g2⟩ := g i hi
  refine ⟨by simp only [Log.at_, val_bind, val_pure, e, g1, Option.map_some], ?_⟩
  simp only [Log.at_, cost_bind, cost_pure, e]; omega

/-- One more version. -/
theorem Is.pushed (h : L.Is n date ver) (hs : L.size < n) {D : ℕ} (hD : date (L.size + 1) = D) (x : α) :
    ∃ ver', (L.push D x).val.Is n date ver' ∧ (L.push D x).val.size = L.size + 1 ∧ (∀ i ≤ L.size, ver' i = ver i) ∧ ver' (L.size + 1) = x ∧ (L.push D x).cost ≤ Log.price.1.unit n 0 := by
  have h' : L.Is n date (fun i => if i = L.size + 1 then x else ver i) := by
    obtain ⟨a, b, F, c, d⟩ := h
    exact ⟨a, b, F, c, fun i hi => by rw [if_neg (by omega)]; exact d i hi⟩
  obtain ⟨p, -⟩ := (Log.price.2 α n).2 L date _ h'
  obtain ⟨p1, p2, p3⟩ := p D x hs hD (if_pos rfl)
  exact ⟨_, p1, p2, fun i hi => if_neg (by omega), if_pos rfl, p3⟩

theorem Is.top_val (h : L.Is n date ver) : L.top.val = some (ver L.size) := by
  obtain ⟨-, g, -⟩ := (Log.price.2 α n).2 L date ver h
  simp only [Log.top, val_bind, val_pure, (g L.size le_rfl).1, Option.map_some]

end RangeLIS.Curve.Little.Log

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Little (Log Lay)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker}

/-! ### Reading a leg through a longer log -/

/-- What a reader of `F'` needs from `F`: everything but the versions and the groups is the same. -/
structure Flank.Like (F' F : Flank A) : Prop where
  J : F'.J = F.J
  n₀ : F'.n₀ = F.n₀
  base : F'.base = F.base
  ways : F'.ways = F.ways

theorem Flank.Like.score {F' F : Flank A} (h : F'.Like F) {s : ℕ} (hv : (F'.log.at_ s).val = (F.log.at_ s).val) (c i x : ℤ) : (F'.scoreT s c i x).val = (F.scoreT s c i x).val := by
  have b : F'.bornT c i x = F.bornT c i x := by unfold Flank.bornT; rw [h.base, h.n₀, h.J]
  have g : ∀ v, F'.gainT v c i x = F.gainT v c i x := fun v => by unfold Flank.gainT Flank.way; rw [h.ways, h.n₀]
  simp only [Flank.scoreT, val_bind, hv, b]
  cases (F.log.at_ s).val with
  | none => rfl
  | some v => simp only [val_bind, g]

/-- The same for both legs. -/
structure Layer.Like (L' L : Layer A) (s : ℕ) : Prop where
  lay : L'.lay = L.lay
  one : L'.one.Like L.one ∧ (L'.one.log.at_ s).val = (L.one.log.at_ s).val
  two : L'.two.Like L.two ∧ (L'.two.log.at_ s).val = (L.two.log.at_ s).val

theorem ext_same {r r' : Entry} {h : ℤ → Steps ℤ} {Λ : ℤ} (e : ∀ x p, (r x p).val = (r' x p).val) (x p : ℤ) : (extA r h Λ x p).val = (extA r' h Λ x p).val ∧ (extC r h Λ x p).val = (extC r' h Λ x p).val := by
  constructor
  · simp only [extA, val_bind]; split_ifs; exacts [e _ _, rfl]
  · simp only [extC, val_bind]; split_ifs; exacts [e _ _, rfl]

theorem Layer.Like.reads {L' L : Layer A} {s : ℕ} (h : L'.Like L s) (fx : Fix) (x p : ℤ) : (L'.readA fx s x p).val = (L.readA fx s x p).val ∧ (L'.readC fx s x p).val = (L.readC fx s x p).val := by
  unfold Layer.readA Layer.readC
  rw [h.lay, h.one.1.J, h.two.1.J]
  exact ⟨(ext_same (fun x p => h.one.1.score h.one.2 _ _ _) x p).1, (ext_same (fun p j => h.two.1.score h.two.2 _ _ _) x p).2⟩

theorem edgeOf_same (z : Box) (l : Lay) {ra rc ra' rc' : Entry} (hA : ∀ x p, (ra x p).val = (ra' x p).val) (hC : ∀ p j, (rc p j).val = (rc' p j).val) (a s : Bool) : (edgeOf z l ra rc a s).val = (edgeOf z l ra' rc' a s).val := by
  cases a
  · exact edgeTree_same _ _ _ _ (fun p => hA _ _) hC
  · exact edgeTree_same _ _ _ _ (fun p => hC _ _) fun p x => hA _ _

theorem treesT_at (z : Box) (l : Lay) (ra rc : Entry) (a s : Bool) : (treesT z l ra rc).val.at_ a s = (edgeOf z l ra rc a s).val := by cases a <;> cases s <;> rfl

/-! ### An adoption of one leg -/

theorem Flank.adoptT_form (F : Flank A) (b D : ℕ) (f : ℤ → Piece → Shift) (ix : List Shift → Steps RectIndex) {v : Ver} (h : F.log.top.val = some v) :
    ∃ x K, (F.adoptT b D f ix).val = { F with log := (F.log.push D x).val, kids := K } := by
  simp only [Flank.adoptT, val_bind, h, val_pure]
  exact ⟨_, _, rfl⟩

theorem Flank.adopted {F : Flank A} {n : ℕ} {tms : ℕ → ℕ} (h : ∃ ver, F.log.Is n tms ver) (hs : F.log.size < n) {D : ℕ} (hD : tms (F.log.size + 1) = D) (b : ℕ) (f : ℤ → Piece → Shift) (ix : List Shift → Steps RectIndex) :
    let F' := (F.adoptT b D f ix).val
    F'.Like F ∧ (∃ ver, F'.log.Is n tms ver) ∧ F'.log.size = F.log.size + 1 ∧ ∀ i ≤ F.log.size, (F'.log.at_ (tms i)).val = (F.log.at_ (tms i)).val := by
  obtain ⟨ver, h⟩ := h
  obtain ⟨x, K, e⟩ := F.adoptT_form b D f ix h.top_val
  obtain ⟨ver', p1, p2, p3, -⟩ := h.pushed hs hD x
  intro F'
  have e' : F' = { F with log := (F.log.push D x).val, kids := K } := e
  rw [e']
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨ver', p1⟩, p2, fun i hi => by
    show ((F.log.push D x).val.at_ (tms i)).val = _
    rw [(p1.at_date (by omega : i ≤ (F.log.push D x).val.size)).1, (h.at_date hi).1, p3 i hi]⟩

/-! ### The three steps -/

variable {fx : Fix} {z : Box} {tms : ℕ → ℕ} {L : Layer A}

/-- **An event** changes the groups only. -/
theorem trees_hit (h : L.TreesGood fx z tms) (D : ℕ) (v : Ev) : (L.hitT fx D v).val.TreesGood fx z tms ∧ (∀ s, (L.hitT fx D v).val.Like L s) ∧ (L.hitT fx D v).val.trees = L.trees :=
  ⟨⟨h.size, h.one, h.two, h.trees⟩, fun _ => ⟨rfl, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩

/-- **An adoption**: the new trees are those of T2 for the adopted profiles, and the older ones are still those for the older profiles. -/
theorem trees_adopt (h : L.TreesGood fx z tms) (hs : L.trees.size < fx.sd.n) {D : ℕ} (hD : tms (L.trees.size + 1) = D) : let L' := (L.adoptT fx z D).val
    L'.TreesGood fx z tms ∧ L'.trees.size = L.trees.size + 1 ∧ ∀ i ≤ L.trees.size, L'.Like L (tms i) ∧ (L'.trees.at_ (tms i)).val = (L.trees.at_ (tms i)).val := by
  obtain ⟨⟨s1, s2⟩, o, t, ver, T, hT⟩ := h
  have a1 := Flank.adopted (F := L.one) (D := D) o (by omega) (by rw [s1]; exact hD) fx.b (fun i P => (-i, fx.sd.n - P.2.1, fx.sd.n - P.1, P.2.2)) fun V => do
    let R ← Little.rectsA V
    rectsT z.r₁ z.r₂ 0 L.lay.last R
  have a2 := Flank.adopted (F := L.two) (D := D) t (by omega) (by rw [s2]; exact hD) fx.b (fun i P => (i, P)) fun V => do
    let R ← Little.rectsC V
    rectsT 0 L.lay.last z.c₁ z.c₂ R
  intro L'
  obtain ⟨b1, b2, b3, b4⟩ := a1
  obtain ⟨c1, c2, c3, c4⟩ := a2
  obtain ⟨ver', p1, p2, p3, p4, -⟩ := T.pushed hs hD (treesT z L.lay (L'.readA fx D) (L'.readC fx D)).val
  have old : ∀ i ≤ L.trees.size, L'.Like L (tms i) := fun i hi => ⟨rfl, ⟨b1, b4 i (by omega)⟩, c1, c4 i (by omega)⟩
  have e1 : L'.one.log.size = L'.trees.size := b3.trans ((congrArg (· + 1) s1).trans p2.symm)
  have e2 : L'.two.log.size = L'.trees.size := c3.trans ((congrArg (· + 1) s2).trans p2.symm)
  refine ⟨⟨⟨e1, e2⟩, b2, c2, ver', p1, fun i hi a s => ?_⟩, p2, fun i hi => ⟨old i hi, ?_⟩⟩
  · have hi' : i ≤ L.trees.size + 1 := hi.trans p2.le
    by_cases c : i = L.trees.size + 1
    · subst c
      rw [p4, hD]
      exact treesT_at _ _ _ _ _ _
    · have l := old i (by omega)
      rw [p3 i (by omega), hT i (by omega)]
      exact (edgeOf_same z L.lay (fun x p => (l.reads fx x p).1) (fun p j => (l.reads fx p j).2) a s).symm
  · show ((L.trees.push D (treesT z L.lay (L'.readA fx D) (L'.readC fx D)).val).val.at_ (tms i)).val = _
    rw [(p1.at_date (hi.trans (by rw [p2]; exact Nat.le_succ _))).1, (T.at_date hi).1, p3 i hi]

end RangeLIS.Curve.Ind.Tall
