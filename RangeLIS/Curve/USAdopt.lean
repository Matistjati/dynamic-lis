import RangeLIS.Curve.USBirth

/-!
# The searches of one high cell after an event in its span

**Paper:** `lem:joint`, `lem:layer-solvers`.

R5: "The total cost beyond the leg adoption itself is `≲ (1 + N + r) c`"; P1: "For real names it is a leg adoption".

* `HighIs.wait`: no adoption and no change of the weights: nothing to do.
* `move_high`: `moveItemT` at a high cell: all layers have adopted at this event, or none.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ refOf)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

variable {x : Desk₀} {φ : Fam} {W : Ind.Truth} {I : Ind.Place} {n S κ₀ K κ N D E π a b : ℕ} {Λ : ℤ} {C : Term} {J : Tale} {ev : ℕ → ℕ} {Φ : ℕ → Mat} {cs : Array Cell}

theorem KeyLine.room {α : Type} {L : Log α} {H : ℕ → α → Prop} (h : KeyLine N L a b H) : L.size + a ≤ b := by
  obtain ⟨date, ver, l1, ⟨l2, l3⟩, -⟩ := h.log
  have : ∀ i, i + date 0 ≤ date i := fun i => by
    induction i with
    | zero => omega
    | succ i ih => have := l1.mono (Nat.lt_add_one i); omega
  have := this L.size
  omega

/-- The weights agree on the domain of the term. -/
def SameOn (J : Box) (φ : Fam) (f g : Mat) : Prop := ∀ i y, (full φ.n₀ φ.n₁ J.r₁ J.r₂).Feas i y → f i y = g i y

/-- Between two dates a layer with no adoption has the same reference. -/
theorem ref_quiet (hJ : J.Ok I.d I.e ev n E) {γ s t : ℕ} (hγ : γ < J.m) (hs : J.u ≤ s) (hst : s ≤ t) (no : ∀ i, J.ad γ i ≤ t → J.ad γ i ≤ s) : J.ref γ t = J.ref γ s ∧ ∃ i, J.ref γ s = J.ad γ i ∧ J.ad γ i ≤ s ∧ t < J.ad γ (i + 1) := by
  obtain ⟨h1, h2⟩ := hJ.dates γ hγ
  classical
  have h0 : J.ad γ 0 ≤ s := by rw [h2]; exact hs
  have grow : ∀ i, i ≤ J.ad γ i := fun i => h1.le_apply
  have sp := Nat.findGreatest_spec (P := fun i => J.ad γ i ≤ s) (n := s) (Nat.zero_le s) h0
  set i := Nat.findGreatest (fun i => J.ad γ i ≤ s) s with ei
  have nx : s < J.ad γ (i + 1) := by
    by_contra k
    have k := not_lt.1 k
    have := Nat.le_findGreatest (P := fun i => J.ad γ i ≤ s) ((grow (i + 1)).trans k) k
    omega
  have nt : t < J.ad γ (i + 1) := by
    by_contra k
    have := no (i + 1) (not_lt.1 k)
    omega
  exact ⟨(Tale.ref_eq h1 (sp.trans hst) nt).trans (Tale.ref_eq h1 sp nx).symm, i, Tale.ref_eq h1 sp nx, sp, nt⟩

/-- **Nothing changes for the cell** until the key `b'`. -/
theorem HighIs.wait (h : HighIs cs J φ Φ a b N n κ) (hJ : J.Ok I.d I.e ev n E) (ha : J.u ≤ a / 2) {b' : ℕ} (hb : b ≤ b') (no : ∀ γ < J.m, ∀ i, J.ad γ i ≤ b' / 2 → J.ad γ i ≤ b / 2) (hΦ : ∀ k, b < k → k ≤ b' → SameOn J.z φ (Φ k) (Φ b)) : HighIs cs J φ Φ a b' N n κ := by
  refine ⟨h.1, fun γ c hc => ?_⟩
  obtain ⟨d, hd⟩ := h.2 γ c hc
  have hγ : γ < J.m := h.1 ▸ (Array.getElem?_eq_some_iff.1 hc).1
  have ab : a ≤ b := by obtain ⟨O, g, l⟩ := hd.good; exact l.span
  exact ⟨d, hd.wait hb (fun k k1 k2 => (ref_quiet hJ hγ (by omega) (by omega) fun i hi => no γ hγ i (by omega)).1) hΦ⟩

/-! ### Two loops -/

theorem alongT_spec {α β : Type} (f : ℕ → β → α → Steps α) : ∀ (L : List β) (γ : ℕ) (a : Array α), let r := alongT f γ L a
    r.val.size = a.size ∧ (∀ (j : ℕ) (c' : α), r.val[j]? = some c' → ∃ c, a[j]? = some c ∧ ((∃ y, γ ≤ j ∧ L[j - γ]? = some y ∧ c' = (f j y c).val) ∨ ((j < γ ∨ L[j - γ]? = none) ∧ c' = c))) ∧
      ∀ g : β → ℕ, (∀ i y c, L[i]? = some y → a[γ + i]? = some c → (f (γ + i) y c).cost ≤ g y) → r.cost ≤ (L.map g).sum + 2 * L.length + 1
  | [], γ, a => ⟨rfl, fun j c' h => ⟨c', h, Or.inr ⟨Or.inr rfl, rfl⟩⟩, fun _ _ => by simp [alongT]⟩
  | y :: L, γ, a => by
    cases hc : a[γ]? with
    | none =>
      obtain ⟨h1, h2, h3⟩ := alongT_spec f L (γ + 1) a
      have e : alongT f γ (y :: L) a = (do tick; alongT f (γ + 1) L a) := by simp only [alongT, hc]
      rw [e]
      refine ⟨h1, fun j c' h => ?_, fun g hg => ?_⟩
      · obtain ⟨c, c1, c2⟩ := h2 j c' h
        have big : a.size ≤ γ := Array.getElem?_eq_none_iff.1 hc
        have : j < a.size := (Array.getElem?_eq_some_iff.1 c1).1
        rcases c2 with ⟨y', k1, -⟩ | ⟨-, k⟩
        · omega
        · exact ⟨c, c1, Or.inr ⟨Or.inl (by omega), k⟩⟩
      · have := h3 g fun i y' c hy hc' => by have := hg (i + 1) y' c (by rw [List.getElem?_cons_succ]; exact hy) (by rw [show γ + (i + 1) = γ + 1 + i by omega]; exact hc'); rwa [show γ + (i + 1) = γ + 1 + i by omega] at this
        simp only [cost_bind, cost_tick, List.map_cons, List.sum_cons, List.length_cons]
        omega
    | some c =>
      obtain ⟨h1, h2, h3⟩ := alongT_spec f L (γ + 1) (a.setIfInBounds γ (f γ y c).val)
      have lt : γ < a.size := (Array.getElem?_eq_some_iff.1 hc).1
      have ev' : (alongT f γ (y :: L) a).val = (alongT f (γ + 1) L (a.setIfInBounds γ (f γ y c).val)).val := by simp only [alongT, hc, val_bind, val_writeA]
      have ec : (alongT f γ (y :: L) a).cost = 1 + ((f γ y c).cost + (1 + (alongT f (γ + 1) L (a.setIfInBounds γ (f γ y c).val)).cost)) := by simp only [alongT, hc, cost_bind, cost_tick, val_writeA, cost_writeA]
      intro r
      refine ⟨by show (alongT f γ (y :: L) a).val.size = _; rw [ev', h1, Array.size_setIfInBounds], fun j c' h => ?_, fun g hg => ?_⟩
      · obtain ⟨c₁, c1, c2⟩ := h2 j c' (by rw [← ev']; exact h)
        rcases lt_trichotomy j γ with k | k | k
        · rw [Array.getElem?_setIfInBounds_ne (by omega)] at c1
          refine ⟨c₁, c1, Or.inr ⟨Or.inl k, ?_⟩⟩
          rcases c2 with ⟨y', k1, -⟩ | ⟨-, k'⟩
          · omega
          · exact k'
        · subst k
          rw [Array.getElem?_setIfInBounds_self_of_lt lt] at c1
          have c1 := Option.some.inj c1
          refine ⟨c, hc, Or.inl ⟨y, le_rfl, by rw [Nat.sub_self]; rfl, ?_⟩⟩
          rcases c2 with ⟨y', k1, -⟩ | ⟨-, k'⟩
          · omega
          · rw [k', ← c1]
        · rw [Array.getElem?_setIfInBounds_ne (by omega)] at c1
          have e : ∀ i, γ < i → (y :: L)[i - γ]? = L[i - (γ + 1)]? := fun i hi => by rw [show i - γ = (i - (γ + 1)) + 1 by omega, List.getElem?_cons_succ]
          refine ⟨c₁, c1, ?_⟩
          rcases c2 with ⟨y', k1, k2, k3⟩ | ⟨k1, k2⟩
          · exact Or.inl ⟨y', by omega, by rw [e j k]; exact k2, k3⟩
          · exact Or.inr ⟨Or.inr (by rw [e j k]; rcases k1 with k1 | k1; exacts [by omega, k1]), k2⟩
      · have a1 := hg 0 y c rfl hc
        have := h3 g fun i y' c' hy hc' => by
          rw [Array.getElem?_setIfInBounds_ne (by omega)] at hc'
          have := hg (i + 1) y' c' (by rw [List.getElem?_cons_succ]; exact hy) (by rw [show γ + (i + 1) = γ + 1 + i by omega]; exact hc')
          rwa [show γ + (i + 1) = γ + 1 + i by omega] at this
        show (alongT f γ (y :: L) a).cost ≤ _
        rw [ec]
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_zero] at a1 ⊢
        omega

theorem pairsT_spec {α β : Type} : ∀ (L : List α) (M : List β), (pairsT L M).val = L.zip M ∧ (pairsT L M).cost ≤ L.length + 1
  | [], M => by cases M <;> simp [pairsT]
  | x :: L, [] => by simp [pairsT]
  | x :: L, y :: M => by
    obtain ⟨a, b⟩ := pairsT_spec L M
    exact ⟨by simp only [pairsT, val_bind, val_pure, a, List.zip_cons_cons], by simp only [pairsT, cost_bind, cost_tick, cost_pure, List.length_cons]; omega⟩

/-! ### An adoption -/

/-- **One layer adopts** at the present date `D`: from the reference `ad γ i` to `D = ad γ (i+1)`. -/
theorem refit_layer {P : Price} (hP : RefitGood P) (hJ : J.Ok I.d I.e ev n E) (hT : Tells x.kit C J n K D) (hL : LentOk x φ W I n S κ₀ Λ π) (hκ : K ≤ κ ∧ 4 * κ₀ ≤ κ) {γ d i H : ℕ} {l : StandLayer} {c : Cell} (hl : (x.kit.stand C)[γ]? = some l) (hE : D ≤ E)
    (h : c.Is (J.slab φ γ d) J.z.c₁ J.z.c₂ Φ (J.A γ) (J.C γ) (fun k => J.ref γ (k / 2)) a b N n κ) (hb : b < 2 * D ∧ J.u ≤ b / 2) (room : 2 * D ≤ N) (h1 : J.ad γ i < D) (h2 : D = J.ad γ (i + 1)) (h3 : J.ad γ i ≤ b / 2)
    (hΦ : ∀ k, b < k → k ≤ 2 * D → SameOn J.z φ (Φ k) (Φ b)) (hw : SameOn J.z φ (wts φ Λ J.z.r₁ π) (Φ b)) {VA VC : List Shift} (hH : evs ev (J.ad γ i) D ≤ H)
    (t1 : (∀ v ∈ VA, (J.p₀ γ ≤ v.1 ∧ v.1 ≤ J.p₁ γ) ∧ v.2.1 ≤ v.2.2.1) ∧ ∀ v ∈ VC, (J.p₀ γ ≤ v.1 ∧ v.1 ≤ J.p₁ γ) ∧ v.2.1 ≤ v.2.2.1) (t2 : ∀ y p, (J.first γ).Feas y p → J.A γ D y p = J.A γ (J.ad γ i) y p + nameLine VA p y)
    (t3 : ∀ p j, (J.second γ).Feas p j → J.C γ D p j = J.C γ (J.ad γ i) p j + nameLine VC p j) (t4 : VA.length + VC.length ≤ K * (J.marks γ * evs ev (J.ad γ i) D)) (t5 : 1 ≤ evs ev (J.ad γ i) D) : let r := refitCellT x π D C γ (l, VA, VC) c
    r.val.Is (J.slab φ γ d) J.z.c₁ J.z.c₂ Φ (J.A γ) (J.C γ) (fun k => J.ref γ (k / 2)) a (2 * D) N n κ ∧
      r.cost ≤ P.unit (n + K * ((n + 1) * H)) κ * (K + 1) * ((1 + (φ.n₁ + 1 - φ.n₀).toNat + J.marks γ) * evs ev (J.ad γ i) D) + 3 * Log.price.1.unit N 0 := by
  have hγ : γ < J.m := hT.size ▸ (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨q1, q2⟩ := hJ.dates γ hγ
  have u0 : J.u ≤ J.ad γ i := by rw [← q2]; exact q1.monotone (Nat.zero_le i)
  obtain ⟨O, g, line⟩ := h.good
  obtain ⟨⟨v, y⟩, y1, ⟨y2, y3⟩, y4⟩ := line.top
  have R1 : ∀ t, J.ad γ i ≤ t → t < D → J.ref γ t = J.ad γ i := fun t a1 a2 => Tale.ref_eq q1 a1 (by omega)
  have R2 : J.ref γ (2 * D / 2) = D := by rw [show 2 * D / 2 = D by omega]; exact (Tale.ref_eq q1 h2.ge (by rw [h2]; exact q1 (by omega))).trans h2.symm
  have Rb : J.ref γ (b / 2) = J.ad γ i := R1 _ h3 (by omega)
  have ev0 : v = J.ad γ i := y2.trans Rb
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩, b7⟩ := hJ.box
  have rf := hL.reads (C := C) (by rw [hT.dom]; exact b3) (by rw [hT.dom]; omega)
  rw [hT.dom] at rf
  obtain ⟨r1, r2⟩ := hT.reads γ l hl i h1.le
  obtain ⟨r3, -⟩ := hT.reads γ l hl (i + 1) h2.ge
  rw [← h2] at r3
  obtain ⟨p1, p2⟩ := hJ.paths γ hγ _ D u0 h1.le hE
  have mono : ∀ {r : Entry} {S : Shape} {M : Mat} {k : ℕ}, r.Reads S M k → k ≤ κ → r.Reads S M κ := fun h hk y p f => ⟨(h y p f).1, (h y p f).2.trans hk⟩
  have mk : c.K.marks = J.marks γ := by unfold Birth.marks; rw [h.axes.1]; rfl
  have nm : c.K.names = (φ.n₁ + 1 - φ.n₀).toNat := by unfold Birth.names; rw [h.axes.1]; rfl
  have size := line.room
  obtain ⟨s1, -, -, s4⟩ := h.refit (e := evs ev (J.ad γ i) D) (w := K) (rf := weightsT x π C) (ra := l.rA (J.ad γ i)) (ra' := l.rA D) (rc := l.rC (J.ad γ i)) (VA := VA) (VC := VC) hP hb.1 (by omega) (fun k k1 k2 => by rw [Rb]; exact R1 _ (by omega) (by omega)) hΦ
    (fun i' y' f => ⟨(rf i' y' f).1.trans (hw i' y' f), (rf i' y' f).2.trans hκ.2⟩) (by rw [Rb]; exact mono r1 hκ.1) (by rw [R2]; exact mono r3 hκ.1) (by rw [Rb]; exact mono r2 hκ.1)
    (fun v hv => by rcases List.mem_append.1 hv with k | k; exacts [(t1.1 v k).2, (t1.2 v k).2]) (fun v hv => (t1.1 v hv).1) (by rw [Rb, R2]; exact t2) (by rw [Rb, R2]; exact t3) (by rw [Rb, R2]; exact p1) (by rw [Rb, R2]; exact p2) t5 (by rw [mk]; exact t4)
  simp only [R2] at s1 s4
  have e1 : (refitCellT x π D C γ (l, VA, VC) c).val = (c.refitT (2 * D) D (weightsT x π C) (l.rA (J.ad γ i)) (l.rA D) (l.rC (J.ad γ i)) VA VC).val.1 := by simp only [refitCellT, val_bind, y1, ev0, val_pure]
  have e2 : (refitCellT x π D C γ (l, VA, VC) c).cost = c.L.top.cost + (c.refitT (2 * D) D (weightsT x π C) (l.rA (J.ad γ i)) (l.rA D) (l.rC (J.ad γ i)) VA VC).cost := by simp only [refitCellT, cost_bind, val_bind, y1, ev0, cost_pure, Nat.add_zero]
  intro r
  show (refitCellT x π D C γ (l, VA, VC) c).val.Is _ _ _ _ _ _ _ _ _ _ _ _ ∧ (refitCellT x π D C γ (l, VA, VC) c).cost ≤ _
  rw [e1, e2]
  refine ⟨s1, ?_⟩
  rw [mk, nm] at s4
  obtain ⟨⟨m1, m2⟩, -, -⟩ := hJ.marks γ hγ
  have mb : J.marks γ ≤ n + 1 := by unfold Tale.marks; omega
  have un := unit_le (P := P) (κ := κ) (Nat.add_le_add_left (Nat.mul_le_mul_left K (Nat.mul_le_mul mb hH)) n)
  have := Nat.mul_le_mul_right ((1 + (φ.n₁ + 1 - φ.n₀).toNat + J.marks γ) * evs ev (J.ad γ i) D) (Nat.mul_le_mul_right (K + 1) un)
  omega
where
  unit_le {P : Price} {n m κ : ℕ} (h : n ≤ m) : P.unit n κ ≤ P.unit m κ := DynLIS.CubeBlock.K3.unit_mono_left P κ h

/-- **After an event that the cell sees**: either no layer has adopted, or all have.  `f l`: a bound for the work of the layer `l`, as `moveP` has it. -/
theorem move_high {P : Price} (hP : RefitGood P) (hJ : J.Ok I.d I.e ev n E) (hT : Tells x.kit C J n K D) (ht : Turns x.kit C J ev K D) (hL : LentOk x φ W I n S κ₀ Λ π) (hκ : K ≤ κ ∧ 4 * κ₀ ≤ κ) {H : ℕ} (hE : D ≤ E)
    (h : HighIs cs J φ Φ a b N n κ) (hb : b < 2 * D ∧ J.u ≤ a / 2) (room : 2 * D ≤ N) (no : ∀ γ < J.m, ∀ i, J.ad γ i < D → J.ad γ i ≤ b / 2) (hΦ : ∀ k, b < k → k ≤ 2 * D → SameOn J.z φ (Φ k) (Φ b)) (hw : SameOn J.z φ (wts φ Λ J.z.r₁ π) (Φ b))
    (hH : ∀ s, evs ev s D ≤ H) {f : StandLayer → ℕ} (hf : ∀ (γ : ℕ) (l : StandLayer), (x.kit.stand C)[γ]? = some l → (1 + (φ.n₁ + 1 - φ.n₀).toNat + J.marks γ) * evs ev (J.ref γ (D - 1)) D ≤ f l) :
    ∃ cs', (moveItemT x π D C (.high cs)).val = .high cs' ∧ HighIs cs' J φ Φ a (2 * D) N n κ ∧
      (moveItemT x π D C (.high cs)).cost ≤ (P.unit (n + K * ((n + 1) * H)) κ * (K + 1) + 3 * Log.price.1.unit N 0 + 4) * (1 + if (x.kit.turned C).isSome then ((x.kit.stand C).map f).sum else 0) + 3 * J.m := by
  have dt : 2 * D / 2 = D := by omega
  -- no adoption now
  by_cases c0 : ∀ γ < J.m, ∀ i, J.ad γ i ≠ D
  · have w := h.wait hJ hb.2 hb.1.le (fun γ hγ i hi => no γ hγ i (lt_of_le_of_ne (dt ▸ hi) (c0 γ hγ i))) hΦ
    rcases ht.quiet with q | q
    · refine ⟨cs, by simp only [moveItemT, q, val_pure], w, by simp only [moveItemT, q, cost_pure]; exact Nat.zero_le _⟩
    · have m0 : J.m = 0 := by
        by_contra k
        obtain ⟨i, -, i2⟩ := q 0 (by omega)
        exact c0 0 (by omega) (i + 1) i2.symm
      have e0 : x.kit.stand C = [] := List.eq_nil_of_length_eq_zero (hT.size.trans m0)
      cases tt : x.kit.turned C with
      | none => exact ⟨cs, by simp only [moveItemT, tt, val_pure], w, by simp only [moveItemT, tt, cost_pure]; exact Nat.zero_le _⟩
      | some L =>
        have e1 : (moveItemT x π D C (.high cs)).val = .high cs := by cases L <;> simp only [moveItemT, tt, e0, pairsT, alongT, val_bind, val_pure]
        have e2 : (moveItemT x π D C (.high cs)).cost = 2 := by cases L <;> simp only [moveItemT, tt, e0, pairsT, alongT, cost_bind, cost_tick, cost_pure, val_bind, val_pure]
        exact ⟨cs, e1, w, by rw [e2, Nat.add_mul]; simp only [Nat.mul_add, Nat.mul_one]; omega⟩
  · push_neg at c0
    obtain ⟨γ₀, hγ₀, i₀, hi₀⟩ := c0
    have up : J.u < D := by
      have k : γ₀ < cs.size := h.1 ▸ hγ₀
      obtain ⟨d, hd⟩ := h.2 γ₀ cs[γ₀] (Array.getElem?_eq_getElem k)
      obtain ⟨O, g, l⟩ := hd.good
      have := l.span
      omega
    have ex₀ : ∃ i, J.ad γ₀ i < D ∧ D = J.ad γ₀ (i + 1) := by
      obtain ⟨q1, q2⟩ := hJ.dates γ₀ hγ₀
      cases i₀ with
      | zero => omega
      | succ i => exact ⟨i, hi₀ ▸ q1 (Nat.lt_succ_self i), hi₀.symm⟩
    obtain ⟨i₁, h1₀, h2₀⟩ := ex₀
    obtain ⟨L, -, -, tL, -⟩ := ht.turned γ₀ hγ₀ i₁ h1₀ h2₀
    have all : ∀ γ < J.m, ∃ i, J.ad γ i < D ∧ D = J.ad γ (i + 1) := by
      rcases ht.quiet with q | q
      · rw [tL] at q; exact absurd q (by simp)
      · exact q
    obtain ⟨z1, z2⟩ := pairsT_spec (x.kit.stand C) L
    set F := refitCellT x π D C with eF
    have at_ : ∀ (γ : ℕ) (y : StandLayer × List Shift × List Shift) (c : Cell), ((x.kit.stand C).zip L)[γ]? = some y → cs[γ]? = some c → (x.kit.stand C)[γ]? = some y.1 ∧ (∃ d, (F γ y c).val.Is (J.slab φ γ d) J.z.c₁ J.z.c₂ Φ (J.A γ) (J.C γ) (fun k => J.ref γ (k / 2)) a (2 * D) N n κ) ∧
        (F γ y c).cost ≤ P.unit (n + K * ((n + 1) * H)) κ * (K + 1) * f y.1 + 3 * Log.price.1.unit N 0 ∧ 1 ≤ f y.1 := fun γ y c hy hc => by
      obtain ⟨y1, y2⟩ := List.getElem?_zip_eq_some.1 hy
      have hγ : γ < J.m := h.1 ▸ (Array.getElem?_eq_some_iff.1 hc).1
      obtain ⟨i, i1, i2⟩ := all γ hγ
      obtain ⟨L', VA, VC, l1, l2, l3, l4, l5, l6, l7⟩ := ht.turned γ hγ i i1 i2
      have eL : L' = L := by rw [tL] at l1; exact (Option.some.inj l1).symm
      rw [eL] at l2
      have ey : y = (y.1, VA, VC) := Prod.ext rfl (by rw [l2] at y2; exact (Option.some.inj y2).symm)
      obtain ⟨d, hd⟩ := h.2 γ c hc
      have ab : a ≤ b := by obtain ⟨O, g, l⟩ := hd.good; exact l.span
      obtain ⟨r1, r2⟩ := refit_layer (H := H) hP hJ hT hL hκ y1 hE hd ⟨hb.1, by omega⟩ room i1 i2 (no γ hγ i i1) hΦ hw (hH _) l3 l4 l5 l6 l7
      rw [← ey] at r1 r2
      have fb := hf γ y.1 y1
      have rr : J.ref γ (D - 1) = J.ad γ i := Tale.ref_eq (hJ.dates γ hγ).1 (by omega) (by omega)
      rw [rr] at fb
      exact ⟨y1, ⟨d, r1⟩, r2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ fb) _), (Nat.mul_pos (by omega) l7).trans_le fb⟩
    obtain ⟨s1, s2, s3⟩ := alongT_spec F ((x.kit.stand C).zip L) 0 cs
    have e1 : (moveItemT x π D C (.high cs)).val = .high (alongT F 0 ((x.kit.stand C).zip L) cs).val := by simp only [moveItemT, tL, val_bind, z1, val_pure]; rfl
    have e2 : (moveItemT x π D C (.high cs)).cost = (pairsT (x.kit.stand C) L).cost + (alongT F 0 ((x.kit.stand C).zip L) cs).cost := by simp only [moveItemT, tL, cost_bind, val_bind, z1, cost_pure, Nat.add_zero]; rfl
    refine ⟨_, e1, ⟨s1.trans h.1, fun γ c' hc' => ?_⟩, ?_⟩
    · obtain ⟨c, c1, c2⟩ := s2 γ c' hc'
      have hγ : γ < J.m := h.1 ▸ (Array.getElem?_eq_some_iff.1 c1).1
      rcases c2 with ⟨y, -, y2, y3⟩ | ⟨y1, -⟩
      · rw [y3]; exact (at_ γ y c (by simpa using y2) c1).2.1
      · exfalso
        rcases y1 with y1 | y1
        · omega
        · obtain ⟨i, i1, i2⟩ := all γ hγ
          obtain ⟨L', VA, VC, l1, l2, -⟩ := ht.turned γ hγ i i1 i2
          have eL : L' = L := by rw [tL] at l1; exact (Option.some.inj l1).symm
          rw [eL] at l2
          have := (List.getElem?_eq_some_iff.1 l2).1
          have := hT.size
          rw [Nat.sub_zero, List.getElem?_eq_none_iff, List.length_zip] at y1
          omega
    · have c := s3 (fun y => P.unit (n + K * ((n + 1) * H)) κ * (K + 1) * f y.1 + 3 * Log.price.1.unit N 0) fun i y c hy hc => by rw [Nat.zero_add] at hc ⊢; exact (at_ i y c hy hc).2.2.1
      have ones : ∀ y ∈ (x.kit.stand C).zip L, 1 ≤ f y.1 := fun y hy => by
        obtain ⟨γ, hγ, rfl⟩ := List.mem_iff_getElem.1 hy
        have l1 : γ < (x.kit.stand C).length := by rw [List.length_zip] at hγ; omega
        have l2 : γ < cs.size := by rw [h.1, ← hT.size]; exact l1
        exact (at_ γ _ cs[γ] (List.getElem?_eq_getElem hγ) (Array.getElem?_eq_getElem l2)).2.2.2
      have sub : ∀ (A : List StandLayer) (B : List (List Shift × List Shift)), (∀ y ∈ A.zip B, 1 ≤ f y.1) → ((A.zip B).map fun y => P.unit (n + K * ((n + 1) * H)) κ * (K + 1) * f y.1 + 3 * Log.price.1.unit N 0).sum ≤ (P.unit (n + K * ((n + 1) * H)) κ * (K + 1) + 3 * Log.price.1.unit N 0) * (A.map f).sum := fun A => by
        induction A with
        | nil => intro B _; simp
        | cons l A ih =>
          intro B hB
          cases B with
          | nil => simp
          | cons v B =>
            have i1 := ih B fun y hy => hB y (List.mem_cons_of_mem _ hy)
            have i2 := hB (l, v) List.mem_cons_self
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons] at i1 i2 ⊢
            have := Nat.mul_le_mul_left (3 * Log.price.1.unit N 0) i2
            rw [Nat.mul_add _ (f l), Nat.add_mul _ _ (f l)]
            omega
      have s := sub _ _ ones
      have len : ((x.kit.stand C).zip L).length ≤ J.m := by rw [List.length_zip, hT.size]; exact min_le_left _ _
      rw [e2, tL]
      rw [hT.size] at z2
      simp only [Option.isSome_some, if_true]
      generalize P.unit (n + K * ((n + 1) * H)) κ * (K + 1) + 3 * Log.price.1.unit N 0 = u at *
      rw [Nat.add_mul, Nat.mul_add u, Nat.mul_one]
      omega

end RangeLIS.Curve.Quest
