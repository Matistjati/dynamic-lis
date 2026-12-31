import RangeLIS.Curve.USLoops

/-!
# One generation: its three programs, value and price

**Paper:** `lem:joint`, `lem:layer-solvers`.

`StIs`: the state of a generation is right on the keys `a … b`.

| program | theorem | price |
|---|---|---|
| `startT`, a birth or the first family | `start_spec` | R2, R5, O4 for every term |
| `moveT`, an event in the span | `move_spec` | R5 for the terms that see it |
| `setT`, a new real family | `set_spec` | only for the terms that a change cuts: B5, "no pass over all cells" |
| nothing | `StIs.wait` | `0` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ topOf unitsOf touch)
open RangeLIS.BelowHalf.Store (Table TableGood)
open DynLIS.CubeOuter (Price lg)

namespace Lab

/-- **The searches of the generation `g` are right on the keys `a … b`**; `s.π`: a family with the weights of the present one, for all terms of `g`. -/
structure StIs (B : Lab) (g : Gen) (rl : Bool) (a b : ℕ) (s : St) : Prop where
  real : s.real = rl
  o : s.o = headOf g
  size : s.a.size = g.terms.length
  item : ∀ (i : ℕ) (C : Term), g.terms[i]? = some C → ∃ it, s.a[i]? = some it ∧ B.ItemIs rl s.π a b C it
  past : rl = true → ∀ C ∈ g.terms, SameOn C.dom B.φ (wts B.φ B.Λ C.dom.r₁ s.π) (B.Φ C b)

variable {B : Lab} {g : Gen} {P : Price} {x : Desk₀} {real : Bool} {π a b D : ℕ} {s : St} {v : Ev}

/-- **Nothing changes for the generation** until the key `b'`. -/
theorem StIs.wait (h : B.StIs g real a b s) (hB : B.Ok g P) (ha : B.u ≤ a / 2) (hab : a ≤ b) {b' : ℕ} (hb : b ≤ b') (hE : b' / 2 ≤ B.L) (no : real = true → ∀ C ∈ g.terms, ∀ v, b / 2 ≤ v → v < b' / 2 → B.ev C v = 0)
    (hΦ : real = true → ∀ C ∈ g.terms, ∀ k, b < k → k ≤ b' → SameOn C.dom B.φ (B.Φ C k) (B.Φ C b)) : B.StIs g real a b' s where
  real := h.real
  o := h.o
  size := h.size
  item i C hC := by
    obtain ⟨it, e, h1⟩ := h.item i C hC
    have mC := List.mem_of_getElem? hC
    exact ⟨it, e, h1.wait hB mC ha hb fun hr => ⟨calm_of hB mC (ha.trans (Nat.div_le_div_right hab)) (by omega) fun v v1 v2 => no hr C mC v v1 (by omega), hΦ hr C mC⟩⟩
  past hr C hC i y f := by
    rcases hb.eq_or_lt with e | e
    · rw [← e]; exact h.past hr C hC i y f
    · exact (h.past hr C hC i y f).trans (hΦ hr C hC b' e le_rfl i y f).symm

/-! ### The birth -/

theorem powerT_spec (n : ℕ) : ∀ k, (powerT n k).val = n ^ k ∧ (powerT n k).cost = k + 1
  | 0 => ⟨by simp [powerT], by simp [powerT]⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := powerT_spec n k
    exact ⟨by simp only [powerT, val_bind, val_pure, h1, pow_succ], by simp only [powerT, cost_bind, cost_tick, cost_pure, h2]; omega⟩

theorem sum_le_mul {α : Type} (L : List α) (f h : α → ℕ) (c : ℕ) (H : ∀ y ∈ L, f y ≤ c * h y) : (L.map f).sum ≤ c * (L.map h).sum := by
  rw [← List.sum_map_mul_left]; exact List.sum_le_sum H

theorem sum_succ {α : Type} (L : List α) (f : α → ℕ) : (L.map fun y => f y + 1).sum = (L.map f).sum + L.length := by
  induction L with
  | nil => rfl
  | cons y L ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- The price of one unit at a birth. -/
def startC (B : Lab) (x : Desk₀) (P P₂ : Price) (e : ℕ) : ℕ := P.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + B.K + x.kit.b + 4 + e + 6

/-- **A generation at its birth**, or at the first family. -/
theorem start_spec {P₁ P₂ P₃ : Price} (h₁ : ClipBirthGood P₁) (h₂ : BirthGood P₂) (h₃ : FlatPickGood P₃) (hP : ∀ n κ, P₁.unit n κ + P₃.unit n κ ≤ P.unit n κ) (hB : B.Ok g P) (hD : B.Desk g x B.u) (hL : B.Lends x π) (hper : B.per (keyOf π B.u) = π) {e : ℕ} (hN : B.N = 2 * x.fx.sd.n ^ e + 2) :
    B.StIs g real (keyOf π B.u) (keyOf π B.u) (startT x e real π g B.u).val ∧ (startT x e real π g B.u).val.π = π ∧
      (startT x e real π g B.u).cost ≤ startC B x P P₂ e * (1 + g.terms.length + (g.terms.map (firstP B x real B.u)).sum) := by
  obtain ⟨p1, p2⟩ := powerT_spec x.fx.sd.n e
  have it := fun C (hC : C ∈ g.terms) => item_start (real := real) h₁ h₂ h₃ hP hB hD hC hL hper
  have e1 : (startT x e real π g B.u).val = ⟨real, π, headOf g, (g.terms.map fun C => (itemT x real π B.u B.N C).val).toArray⟩ := by simp only [startT, val_bind, val_pure, p1, val_traverseL, val_toArrayL, ← hN]
  have e2 : (startT x e real π g B.u).cost = (e + 1) + (((g.terms.map fun C => (itemT x real π B.u B.N C).cost).sum + g.terms.length + 1) + (g.terms.length + 1)) := by
    simp only [startT, cost_bind, cost_pure, p1, p2, cost_traverseL, cost_toArrayL, val_traverseL, List.length_map, ← hN, Nat.add_zero]
  rw [e1, e2]
  refine ⟨⟨rfl, rfl, by simp, fun i C hC => ⟨_, by rw [List.getElem?_toArray, List.getElem?_map, hC]; rfl, (it C (List.mem_of_getElem? hC)).1⟩, fun _ C _ i y _ => by unfold Φ; rw [hper]⟩, rfl, ?_⟩
  have s1 := sum_le_mul g.terms _ (fun C => firstP B x real B.u C + 1) _ fun C hC => (it C hC).2
  rw [sum_succ] at s1
  unfold startC
  set c := P.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + B.K + x.kit.b + 4
  set q := (g.terms.map (firstP B x real B.u)).sum
  have : (c + e + 6) * (1 + g.terms.length + q) = c * (q + g.terms.length) + c + (e + 6) * (1 + g.terms.length + q) := by ring
  have := Nat.le_mul_of_pos_right (e + 6) (show 0 < 1 + g.terms.length + q by omega)
  have : (e + 6) * (1 + g.terms.length + q) = e * (1 + g.terms.length + q) + 6 * (1 + g.terms.length + q) := by ring
  have := Nat.le_mul_of_pos_right e (show 0 < 1 + g.terms.length + q by omega)
  omega

/-! ### An event -/

/-- The price of one unit at an event. -/
def moveC (B : Lab) (P₄ : Price) : ℕ := P₄.unit (B.W.n + B.K * ((B.W.n + 1) * B.H)) B.κ' * (B.K + 1) + 3 * Log.price.1.unit B.N 0 + B.κ' + 3 * B.K + 4 + B.K + 4

/-- What an event costs at the term `C` that sees it; `f`: the price of an adoption of a layer. -/
def moveQ (B : Lab) (x : Desk₀) (f : Term → StandLayer → ℕ) (D : ℕ) (C : Term) : ℕ :=
  if B.hi C then (if (x.kit.turned C).isSome then ((x.kit.stand C).map (f C)).sum else 0) else if topOf (B.ev C) (B.flat C).last B.u (D - 1) < (B.flat C).last D then flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z ((B.flat C).last D)) ((B.flat C).R ((B.flat C).last D)) + 1 else 0

/-- The names of the terms tell their places. -/
theorem place_ne (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) {C C' : Term} (h : C ∈ g.terms) (h' : C' ∈ g.terms) (e : C.name - headOf g = C'.name - headOf g) : C = C' := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h'
  have h1 := name_place row hi
  have h2 := name_place row hj
  have : i = j := by omega
  subst this
  exact Option.some.inj (hi.symm.trans hj)

theorem terms_nodup (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) : g.terms.Nodup := by
  obtain ⟨o, h⟩ := row
  exact List.Nodup.of_map _ (h ▸ List.nodup_range')

/-- **An event that the generation sees**, at the present date `D`. -/
theorem move_spec {P₃ P₄ : Price} (h₃ : FlatPickGood P₃) (h₄ : RefitGood P₄) (hP : ∀ n κ, P₃.unit n κ ≤ P.unit n κ) (hB : B.Ok g P) (hD : B.Desk g x D) (hDE : D ≤ B.L) (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) (h : B.StIs g true a b s)
    (hL : B.Lends x s.π) (hL₀ : B.φ.Ok B.I B.W.n B.S (B.per b)) (ht : ∀ C ∈ g.terms, B.hi C = true → C.dom.Sees v.c.2 → Turns x.kit C (B.tale C) (B.ev C) B.K D) (hb : b < 2 * D ∧ B.u ≤ a / 2 ∧ a ≤ b) (hf : Finds x g B.K)
    (hev : ∀ C ∈ g.terms, (C.dom.Sees v.c.2 → 1 ≤ B.ev C (D - 1)) ∧ (¬ C.dom.Sees v.c.2 → B.ev C (D - 1) = 0)) (no : ∀ C ∈ g.terms, ∀ v, b / 2 ≤ v → v + 1 < D → B.ev C v = 0) (hper : ∀ k, b < k → k ≤ 2 * D → B.per k = B.per b) {f : Term → StandLayer → ℕ}
    (hq : ∀ C ∈ g.terms, B.hi C = true → ∀ (γ : ℕ) (l : StandLayer), (x.kit.stand C)[γ]? = some l → (1 + (B.φ.n₁ + 1 - B.φ.n₀).toNat + (B.tale C).marks γ) * evs (B.ev C) ((B.tale C).ref γ (D - 1)) D ≤ f C l) :
    B.StIs g true a (2 * D) (moveT x g D v s).val ∧ (moveT x g D v s).val.π = s.π ∧
      (moveT x g D v s).cost ≤ moveC B P₄ * (1 + g.terms.length + ((g.terms.filter fun C => decide (C.dom.Sees v.c.2)).map (moveQ B x f D)).sum) := by
  have sp := hB.span
  obtain ⟨f1, f2, -⟩ := hf v.c.2
  rw [f1] at f2
  set L := g.terms.filter fun C => decide (C.dom.Sees v.c.2) with eL
  have mem : ∀ {C}, C ∈ L → C ∈ g.terms ∧ C.dom.Sees v.c.2 := fun h => by rw [eL, List.mem_filter, decide_eq_true_eq] at h; exact h
  have pw : L.Pairwise fun C C' => C.name - s.o ≠ C'.name - s.o := by
    have : L.Nodup := (terms_nodup row).filter _
    refine this.imp_of_mem fun h1 h2 ne e => ne ?_
    rw [h.o] at e
    exact place_ne row (mem h1).1 (mem h2).1 e
  obtain ⟨i1, i2, i3, i4⟩ := itemsT_spec (moveItemT x s.π D) s.o L s.a pw
  have calm := fun C (hC : C ∈ g.terms) => calm_of (B := B) (t := D) hB hC (hb.2.1.trans (Nat.div_le_div_right hb.2.2)) (by omega) (no C hC)
  have hΦ : ∀ C : Term, ∀ k, b < k → k ≤ 2 * D → SameOn C.dom B.φ (B.Φ C k) (B.Φ C b) := fun C k k1 k2 i y _ => by unfold Φ; rw [hper k k1 k2]
  have one := fun C (hC : C ∈ g.terms) (hs : C.dom.Sees v.c.2) it (hi : B.ItemIs true s.π a b C it) =>
    item_move (f := f C) h₃ h₄ hP hB hD (by omega) hC hL hL₀ (fun hh => ht C hC hh hs) hi ⟨hb.1, hb.2.1⟩ (calm C hC) ((hev C hC).1 hs) (hΦ C) (h.past rfl C hC) (hq C hC)
  have e1 : (moveT x g D v s).val = { s with a := (itemsT (moveItemT x s.π D) s.o L s.a).val } := by simp only [moveT, val_bind, h.real, if_true, f1, val_pure]
  have e2 : (moveT x g D v s).cost = 1 + ((x.log.hit g v.c.2).cost + (itemsT (moveItemT x s.π D) s.o L s.a).cost) := by simp only [moveT, cost_bind, cost_tick, val_bind, h.real, if_true, f1, cost_pure, Nat.add_zero]
  rw [e1, e2]
  refine ⟨⟨h.real, h.o, i1.trans h.size, fun i C hC => ?_, fun _ C hC i y f => ?_⟩, rfl, ?_⟩
  · have mC := List.mem_of_getElem? hC
    have pl : C.name - s.o = i := by rw [h.o, name_place row hC]; omega
    obtain ⟨it, k1, k2⟩ := h.item i C hC
    by_cases hs : C.dom.Sees v.c.2
    · refine ⟨_, ?_, (one C mC hs it k2).1⟩
      have := i2 C it (List.mem_filter.2 ⟨mC, by simpa using hs⟩) (by rw [pl]; exact k1)
      rw [pl] at this; exact this
    · refine ⟨it, (i3 i fun C' hC' e => ?_).trans k1, ?_⟩
      · rw [← pl, h.o] at e
        exact hs (place_ne row (mem hC').1 mC e ▸ (mem hC').2)
      · refine k2.wait hB mC hb.2.1 hb.1.le fun _ => ⟨calm_of hB mC (hb.2.1.trans (Nat.div_le_div_right hb.2.2)) (by omega) fun w w1 w2 => ?_, hΦ C⟩
        rcases (show w + 1 ≤ D by omega).eq_or_lt with c | c
        · have := (hev C mC).2 hs; rwa [← c, Nat.add_sub_cancel] at this
        · exact no C mC w w1 c
  · exact (h.past rfl C hC i y f).trans (hΦ C _ hb.1 le_rfl i y f).symm
  · have c1 := i4 (fun C => (moveC B P₄ - B.K - 4) * (moveQ B x f D C + 1)) fun C hC it hi => by
      obtain ⟨mC, hs⟩ := mem hC
      obtain ⟨i, hi'⟩ := List.getElem?_of_mem mC
      have pl : C.name - s.o = i := by rw [h.o, name_place row hi']; omega
      obtain ⟨it', k1, k2⟩ := h.item i C hi'
      rw [pl, k1] at hi
      obtain rfl := Option.some.inj hi
      have := (one C mC hs it' k2).2
      rw [show moveC B P₄ - B.K - 4 = P₄.unit (B.W.n + B.K * ((B.W.n + 1) * B.H)) B.κ' * (B.K + 1) + 3 * Log.price.1.unit B.N 0 + B.κ' + 3 * B.K + 4 by unfold moveC; omega, Nat.add_comm (moveQ B x f D C)]
      exact this
    have c2 := sum_le_mul L _ (fun C => moveQ B x f D C + 1) _ fun C _ => le_rfl (a := (moveC B P₄ - B.K - 4) * (moveQ B x f D C + 1))
    rw [sum_succ] at c2
    have lL : L.length ≤ g.terms.length := List.length_filter_le _ _
    obtain ⟨c, hc⟩ : ∃ c, moveC B P₄ = c + B.K + 4 := ⟨moveC B P₄ - B.K - 4, by unfold moveC; omega⟩
    have hcc : moveC B P₄ - B.K - 4 = c := by omega
    rw [hcc] at c1 c2
    rw [hc]
    generalize (L.map (moveQ B x f D)).sum = q at *
    have a1 := Nat.mul_le_mul_left B.K (Nat.succ_le_succ lL)
    have a2 := Nat.mul_le_mul_left c (show q + L.length ≤ 1 + g.terms.length + q by omega)
    have : (c + B.K + 4) * (1 + g.terms.length + q) = c * (1 + g.terms.length + q) + B.K * (g.terms.length + 1) + B.K * q + 4 * (1 + g.terms.length + q) := by ring
    simp only [Nat.succ_eq_add_one] at a1
    omega

/-! ### A new family -/

theorem sum_sub {α : Type} {L M : List α} (h : L.Nodup) (hs : ∀ y ∈ L, y ∈ M) (f : α → ℕ) : (L.map f).sum ≤ (M.map f).sum := by
  obtain ⟨L', p, q⟩ := h.subperm hs
  rw [← (p.map f).sum_eq]
  exact (q.map f).sum_le_sum fun _ _ => Nat.zero_le _

/-- The price of one unit for a new family. -/
def setC (B : Lab) (P₅ P₆ P₂ : Price) (m : ℕ) : ℕ := dealP B.K (P₂.unit m 0) + 2 * P₂.unit m 0 + 2 * (B.κ₀ + (B.K + 1) * (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) + 2) + 3

/-- **A new real family** at the present date `D`; `L`: its changes, or those that cut `g`. -/
theorem set_spec {P₅ P₆ P₂ : Price} (h₅ : ReweighGood P₅) (h₆ : JointGood P₆) (h₂ : TableGood Table.Is P₂) (hB : B.Ok g P) (hD : B.Desk g x D) (hDE : B.u ≤ D ∧ D ≤ B.L) (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) (h : B.StIs g true a (2 * D) s)
    (hL : B.Lends x s.π) (hL' : B.Lends x D) (hper : B.per (2 * D + 1) = D) (ha : B.u ≤ a / 2) (hab : a ≤ 2 * D) (hf : Finds x g B.K) (box : ∀ C ∈ g.terms, C.dom.r₂ ≤ C.dom.c₂) {L : List Shift}
    (hG : ∀ C ∈ g.terms, ∀ i y, (full B.φ.n₀ B.φ.n₁ C.dom.r₁ C.dom.r₂).Feas i y → B.Φ C (2 * D + 1) i y = B.Φ C (2 * D) i y + nameLine (localOf B.φ.lo C.dom.r₁ C.dom.r₂ (named B.φ.n₀ B.φ.n₁ (cutting C.dom.r₁ C.dom.r₂ L))) i y) :
    B.StIs g true a (2 * D + 1) (setT x g D L s).val ∧ (setT x g D L s).val.π = D ∧
      (setT x g D L s).cost ≤ setC B P₅ P₆ P₂ g.terms.length * (1 + L.length + (g.terms.map fun C => touch L C.dom).sum) := by
  have sp := hB.span
  have lt : ∀ {C}, C ∈ g.terms → C.name - s.o < s.a.size := fun hC => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hC
    rw [h.o, name_place row hi, h.size]
    have := (List.getElem?_eq_some_iff.1 hi).1
    omega
  obtain ⟨d1, d2⟩ := dealT_spec (o := s.o) (m := s.a.size) h₂ (terms_nodup row) (fun C hC => (lt hC).le) (fun C hC C' hC' e => place_ne row hC hC' (by rw [h.o] at e; exact e)) box hf L
  set r := dealT x g s.o s.a.size L with er
  obtain ⟨F, t1, t2⟩ := d1.tab
  have pw : r.val.2.Pairwise fun C C' => C.name - s.o ≠ C'.name - s.o := by
    refine d1.once.imp_of_mem fun h1 h2 ne e => ne ?_
    rw [h.o] at e
    exact place_ne row ((d1.mem _).1 h1).1 ((d1.mem _).1 h2).1 e
  obtain ⟨i1, i2, i3, i4⟩ := itemsT_spec (setItemT x s.π D s.o r.val.1) s.o r.val.2 s.a pw
  have get : ∀ C ∈ g.terms, (r.val.1.get ((C.name - s.o : ℕ) : ℤ)).val.getD [] = cutting C.dom.r₁ C.dom.r₂ L ∧ (r.val.1.get ((C.name - s.o : ℕ) : ℤ)).cost ≤ P₂.unit s.a.size 0 := fun C hC => by
    obtain ⟨⟨g1, g2⟩, -⟩ := (h₂ (List Shift) s.a.size 0 (s.a.size : ℤ) (Int.natCast_nonneg _) (by omega)).2 r.val.1 F t1 ((C.name - s.o : ℕ) : ℤ) (Int.natCast_nonneg _) (by have := lt hC; omega)
    refine ⟨?_, g2⟩
    rw [g1, t2 C hC]
    split_ifs with k
    · exact k.symm
    · rfl
  have one := fun C (hC : C ∈ g.terms) it (hi : B.ItemIs true s.π a (2 * D) C it) =>
    item_set h₅ h₆ h₂ hB hD ⟨hDE.1, by omega⟩ hC hL hL' hper hi ha (h.past rfl C hC) (get C hC) (hG C hC)
  have e1 : (setT x g D L s).val = { s with π := D, a := (itemsT (setItemT x s.π D s.o r.val.1) s.o r.val.2 s.a).val } := by simp only [setT, val_bind, ← er, val_pure]
  have e2 : (setT x g D L s).cost = r.cost + (itemsT (setItemT x s.π D s.o r.val.1) s.o r.val.2 s.a).cost := by simp only [setT, cost_bind, val_bind, ← er, cost_pure, Nat.add_zero]
  rw [e1, e2]
  refine ⟨⟨h.real, h.o, i1.trans h.size, fun i C hC => ?_, fun _ C hC i y f => by unfold Φ; rw [hper]⟩, rfl, ?_⟩
  · have mC := List.mem_of_getElem? hC
    have pl : C.name - s.o = i := by rw [h.o, name_place row hC]; omega
    obtain ⟨it, k1, k2⟩ := h.item i C hC
    have free : ∀ {it' : Item} {π' b' : ℕ}, B.ItemIs true s.π a b' C it' → B.ItemIs true π' a b' C it' := fun h => h
    by_cases hc : cutting C.dom.r₁ C.dom.r₂ L = []
    · refine ⟨it, (i3 i fun C' hC' e => ?_).trans k1, free (k2.wait hB mC ha (by omega) fun _ => ⟨calm_of hB mC (by omega) (by omega) fun w w1 w2 => by omega, fun k q1 q2 i' y f => ?_⟩)⟩
      · rw [← pl, h.o] at e
        obtain ⟨m1, m2⟩ := (d1.mem _).1 hC'
        exact m2 (place_ne row m1 mC e ▸ hc)
      · rw [show k = 2 * D + 1 by omega, hG C mC i' y f, hc]
        show _ + 0 = _
        rw [add_zero]
    · refine ⟨_, ?_, free (one C mC it k2).1⟩
      have := i2 C it ((d1.mem C).2 ⟨mC, hc⟩) (by rw [pl]; exact k1)
      rw [pl] at this; exact this
  · set q := B.κ₀ + (B.K + 1) * (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) + 2 with eq
    rw [h.size] at get d2
    have c1 := i4 (fun C => (P₂.unit g.terms.length 0 + 2 * q) * touch L C.dom) fun C hC it hi => by
      obtain ⟨mC, ne⟩ := (d1.mem C).1 hC
      obtain ⟨i, hi'⟩ := List.getElem?_of_mem mC
      have pl : C.name - s.o = i := by rw [h.o, name_place row hi']; omega
      obtain ⟨it', k1, k2⟩ := h.item i C hi'
      rw [pl, k1] at hi
      obtain rfl := Option.some.inj hi
      have c := (one C mC it' k2).2
      rw [h.size] at c
      have u : 1 ≤ touch L C.dom := (List.length_pos_iff.2 ne).trans_le (length_units _)
      have et : unitsOf (cutting C.dom.r₁ C.dom.r₂ L) = touch L C.dom := rfl
      rw [et] at c
      have a1 := Nat.mul_le_mul_left (P₂.unit g.terms.length 0) u
      have a2 := Nat.mul_le_mul_left q (show touch L C.dom + 1 ≤ 2 * touch L C.dom by omega)
      have : (P₂.unit g.terms.length 0 + 2 * q) * touch L C.dom = P₂.unit g.terms.length 0 * touch L C.dom + q * (2 * touch L C.dom) := by ring
      omega
    have ln : r.val.2.length ≤ (r.val.2.map fun C => touch L C.dom).sum := by
      have := List.length_nsmul_le_sum (r.val.2.map fun C => touch L C.dom) 1 fun n hn => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hn
        exact (List.length_pos_iff.2 ((d1.mem C).1 hC).2).trans_le (length_units _)
      simpa using this
    have c2 := sum_sub d1.once (fun C hC => ((d1.mem C).1 hC).1) fun C => touch L C.dom
    rw [List.sum_map_mul_left] at c1
    generalize (g.terms.map fun C => touch L C.dom).sum = w at *
    generalize (r.val.2.map fun C => touch L C.dom).sum = w' at *
    unfold setC
    rw [← eq]
    generalize P₂.unit g.terms.length 0 = p at *
    have a1 := Nat.mul_le_mul_left (p + 2 * q) c2
    have : (dealP B.K p + 2 * p + 2 * q + 3) * (1 + L.length + w) = dealP B.K p * L.length + (p + 2 * q) * w + (dealP B.K p * (1 + w) + p * (1 + L.length + w) + (p + 2 * q) * (1 + L.length) + 3 * (1 + L.length + w)) := by ring
    have a2 := Nat.le_mul_of_pos_right p (show 0 < 1 + L.length + w by omega)
    omega

end Lab

end RangeLIS.Curve.Quest
