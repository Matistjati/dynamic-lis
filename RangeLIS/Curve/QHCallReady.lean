import RangeLIS.Curve.QHCallUnits
import RangeLIS.Curve.USLab

/-!
# What the three calls need at one command, and their prices

**Paper:** `lem:row-screen`, `cor:row-long`.

`StartReady`, `MoveReady`, `SetReady`: the hypotheses of `start_spec`, `move_spec`, `set_spec` (`USGen.lean`) for one generation at one command; `USReady.lean` proves them for all commands.  `StartReady.cost`, `MoveReady.cost`, `SetReady.cost`: the prices in the units of `CallCosts`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open DynLIS.CubeOuter (Price)
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.Curve.Ind (Desk₀ Depth startP moveP touch)
open RangeLIS.Curve.Little (Log)

/-- **A birth, or the first family**, of `g` at the date `D` for the family of the date `π`; `e`: the exponent of the number of events. -/
structure StartReady (L : Lab) (P : Price) (g : Gen) (x : Desk₀) (π D e : ℕ) : Prop where
  ok : L.Ok g P
  birth : L.u = D
  desk : L.Desk g x D
  lends : L.Lends x π
  per : L.per (keyOf π D) = π
  room : L.N = 2 * x.fx.sd.n ^ e + 2

/-- **The event `v` that `g` sees and survives**, at the date `D`; `s`: the searches before it, right on the keys `a … b`. -/
structure MoveReady (L : Lab) (P : Price) (g : Gen) (x : Desk₀) (D : ℕ) (v : Ev) (s : St) (a b : ℕ) : Prop where
  ok : L.Ok g P
  desk : L.Desk g x D
  use : L.u ≤ D ∧ D ≤ L.L
  row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length
  lends : L.Lends x s.π
  turns : ∀ C ∈ g.terms, L.hi C = true → C.dom.Sees v.c.2 → Turns x.kit C (L.tale C) (L.ev C) L.K D
  finds : Finds x g L.K
  seen : ∀ C ∈ g.terms, (C.dom.Sees v.c.2 → 1 ≤ L.ev C (D - 1)) ∧ (¬ C.dom.Sees v.c.2 → L.ev C (D - 1) = 0)
  old : L.StIs g true a b s
  fam : L.φ.Ok L.I L.W.n L.S (L.per b)
  keys : b < 2 * D ∧ L.u ≤ a / 2 ∧ a ≤ b
  quiet : ∀ C ∈ g.terms, ∀ v, b / 2 ≤ v → v + 1 < D → L.ev C v = 0
  per : ∀ k, b < k → k ≤ 2 * D → L.per k = L.per b

/-- **The next real family** at the date `D`, with the changes `V` that cut `g`; the searches `s` are right on the keys `a … 2 D`. -/
structure SetReady (L : Lab) (P : Price) (g : Gen) (x : Desk₀) (D : ℕ) (V : List Shift) (s : St) (a : ℕ) : Prop where
  ok : L.Ok g P
  desk : L.Desk g x D
  use : L.u ≤ D ∧ D ≤ L.L
  row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length
  lends : L.Lends x s.π ∧ L.Lends x D
  finds : Finds x g L.K
  box : ∀ C ∈ g.terms, C.dom.r₂ ≤ C.dom.c₂
  per : L.per (2 * D + 1) = D
  old : L.StIs g true a (2 * D) s
  keys : L.u ≤ a / 2 ∧ a ≤ 2 * D
  change : ∀ C ∈ g.terms, ∀ i y, (full L.φ.n₀ L.φ.n₁ C.dom.r₁ C.dom.r₂).Feas i y → L.Φ C (2 * D + 1) i y = L.Φ C (2 * D) i y + nameLine (localOf L.φ.lo C.dom.r₁ C.dom.r₂ (named L.φ.n₀ L.φ.n₁ (cutting C.dom.r₁ C.dom.r₂ V))) i y

variable {L : Lab} {P P₁ P₂ P₃ P₄ P₅ P₆ : Price} {g : Gen} {x : Desk₀} {D π e K n a b : ℕ} {s : St} {V : List Shift} {w : Ev}

/-! ### The values, for the induction over the commands -/

theorem StartReady.value (h : StartReady L P g x π D e) (h₁ : ClipBirthGood P₁) (h₂ : BirthGood P₂) (h₃ : FlatPickGood P₃) (hP : ∀ n κ, P₁.unit n κ + P₃.unit n κ ≤ P.unit n κ) (real : Bool) :
    L.StIs g real (keyOf π D) (keyOf π D) (startT x e real π g D).val ∧ (startT x e real π g D).val.π = π := by
  obtain ⟨ok, rfl, desk, lends, per, room⟩ := h
  obtain ⟨a, b, -⟩ := Lab.start_spec (real := real) h₁ h₂ h₃ hP ok desk lends per room
  exact ⟨a, b⟩

theorem MoveReady.value (h : MoveReady L P g x D w s a b) (h₃ : FlatPickGood P₃) (h₄ : RefitGood P₄) (hP : ∀ n κ, P₃.unit n κ ≤ P.unit n κ) :
    L.StIs g true a (2 * D) (moveT x g D w s).val ∧ (moveT x g D w s).val.π = s.π := by
  obtain ⟨a, b, -⟩ := Lab.move_spec (f := fun C l => ((x.kit.stand C).mapIdx fun γ _ => (1 + (L.φ.n₁ + 1 - L.φ.n₀).toNat + (L.tale C).marks γ) * evs (L.ev C) ((L.tale C).ref γ (D - 1)) D).sum) h₃ h₄ hP h.ok h.desk h.use.2 h.row h.old h.lends h.fam h.turns h.keys h.finds h.seen h.quiet h.per fun C _ _ γ l hγ => by
    obtain ⟨h1, -⟩ := List.getElem?_eq_some_iff.1 hγ
    exact List.le_sum_of_mem (List.mem_iff_getElem.2 ⟨γ, by simpa using h1, by simp⟩)
  exact ⟨a, b⟩

theorem SetReady.value (h : SetReady L P g x D V s a) (h₅ : ReweighGood P₅) (h₆ : JointGood P₆) (h₂ : RangeLIS.BelowHalf.Store.TableGood Table.Is P₂) :
    L.StIs g true a (2 * D + 1) (setT x g D V s).val ∧ (setT x g D V s).val.π = D := by
  obtain ⟨a, b, -⟩ := Lab.set_spec h₅ h₆ h₂ h.ok h.desk h.use h.row h.old h.lends.1 h.lends.2 h.per h.keys.1 h.keys.2 h.finds h.box h.change
  exact ⟨a, b⟩

/-! ### The prices -/

theorem StartReady.cost (h : StartReady L P g x π D e) (h₁ : ClipBirthGood P₁) (h₂ : BirthGood P₂) (h₃ : FlatPickGood P₃) (hP : ∀ n κ, P₁.unit n κ + P₃.unit n κ ≤ P.unit n κ) (N : Nums L P e n K) (hb : x.kit.b = bits n)
    (hR : ∀ C, (L.flat C).R = L.I.score L.W) (some : ∀ C ∈ g.terms, L.hi C = true → x.kit.stand C ≠ []) (real : Bool) :
    (startT x e real π g D).cost ≤ 2 * callC P P₂ P₄ P₅ P₆ e n K * (1 + g.terms.length + (g.terms.map (startP L.W L.I x.kit (if real then (L.φ.n₁ + 1 - L.φ.n₀).toNat else 0) D)).sum) := by
  obtain ⟨ok, rfl, desk, lends, per, room⟩ := h
  have c := (Lab.start_spec (real := real) h₁ h₂ h₃ hP ok desk lends per room).2.2
  have u := Lab.sum_le_mul g.terms _ (startP L.W L.I x.kit (if real then (L.φ.n₁ + 1 - L.φ.n₀).toNat else 0) L.u) 2 fun C hC => firstP_le (real := real) ok desk hC (hR C) (some C hC)
  have k := startC_le (P₂ := P₂) (P₄ := P₄) (P₅ := P₅) (P₆ := P₆) N hb
  refine c.trans ((Nat.mul_le_mul k (show 1 + g.terms.length + (g.terms.map (L.firstP x real L.u)).sum ≤ 2 * (1 + g.terms.length + (g.terms.map (startP L.W L.I x.kit (if real then (L.φ.n₁ + 1 - L.φ.n₀).toNat else 0) L.u)).sum) by omega)).trans (le_of_eq ?_))
  ring

theorem MoveReady.cost {v : ℕ} (h : MoveReady L P g x (v + 1) w s a b) (h₃ : FlatPickGood P₃) (h₄ : RefitGood P₄) (hP : ∀ n κ, P₃.unit n κ ≤ P.unit n κ) (N : Nums L P e n K)
    (hR : ∀ C, (L.flat C).R = L.I.score L.W) (he : ∀ C, L.ev C = L.I.seen L.W C.dom) (hl : ∀ C, (L.flat C).last = fun t => (x.kit.last C t).val) {Y : Depth}
    (ref : ∀ C (γ : ℕ) (l : StandLayer), (x.kit.stand C)[γ]? = some l → (L.tale C).marks γ = (l.p₁ + 1 - l.p₀).toNat ∧ (L.tale C).ref γ v = Ind.refOf (Y.at_ C l) v) :
    (moveT x g (v + 1) w s).cost ≤ 2 * callC P P₂ P₄ P₅ P₆ e n K * (1 + g.terms.length + ((g.terms.filter fun C => decide (C.dom.Sees w.c.2)).map (moveP L.W L.I Y x.kit (L.φ.n₁ + 1 - L.φ.n₀).toNat L.u v)).sum) := by
  have c := (Lab.move_spec (f := turnP L.W L.I Y (L.φ.n₁ + 1 - L.φ.n₀).toNat v) h₃ h₄ hP h.ok h.desk h.use.2 h.row h.old h.lends h.fam h.turns h.keys h.finds h.seen h.quiet h.per fun C hC hh γ l hγ => by
    obtain ⟨r1, r2⟩ := ref C γ l hγ
    rw [Nat.add_sub_cancel, r1, r2, he C]; exact le_rfl).2.2
  have sp := h.ok.span
  have use := h.use
  have u : ((g.terms.filter fun C => decide (C.dom.Sees w.c.2)).map (L.moveQ x (turnP L.W L.I Y (L.φ.n₁ + 1 - L.φ.n₀).toNat v) (v + 1))).sum ≤ ((g.terms.filter fun C => decide (C.dom.Sees w.c.2)).map (moveP L.W L.I Y x.kit (L.φ.n₁ + 1 - L.φ.n₀).toNat L.u v)).sum :=
    List.sum_le_sum fun C hC => moveQ_le h.ok h.desk ⟨use.1, use.2.trans sp.2.2⟩ (List.mem_filter.1 hC).1 (hR C) (he C) (hl C)
  refine c.trans (Nat.mul_le_mul ((moveC_le (P₂ := P₂) (P₄ := P₄) (P₅ := P₅) (P₆ := P₆) N).trans (Nat.le_mul_of_pos_left _ two_pos)) (Nat.add_le_add_left u _))

theorem SetReady.cost (h : SetReady L P g x D V s a) (h₅ : ReweighGood P₅) (h₆ : JointGood P₆) (h₂ : RangeLIS.BelowHalf.Store.TableGood Table.Is P₂) (N : Nums L P e n K) (hm : g.terms.length ≤ termsC n K) :
    (setT x g D V s).cost ≤ 2 * callC P P₂ P₄ P₅ P₆ e n K * (1 + V.length + (g.terms.map fun C => touch V C.dom).sum) := by
  have c := (Lab.set_spec h₅ h₆ h₂ h.ok h.desk h.use h.row h.old h.lends.1 h.lends.2 h.per h.keys.1 h.keys.2 h.finds h.box h.change).2.2
  exact c.trans (Nat.mul_le_mul_right _ ((setC_le (P₂ := P₂) (P₄ := P₄) (P₅ := P₅) (P₆ := P₆) N hm).trans (Nat.le_mul_of_pos_left _ two_pos)))

end RangeLIS.Curve.Quest
