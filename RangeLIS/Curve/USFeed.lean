import RangeLIS.Curve.USAdopt

/-!
# The searches of one term for a new incoming family

**Paper:** `lem:joint`, `lem:layer-solvers`.

B5: "Normalize each term by the first usable site of that name.  Updates uniform on the usable part require no action, and only the original interval ends can require a nonuniform repair"; "A new exterior family … costs `≲ 1 + N₀ + u₀` over all its terms"; R5, "a new exterior input family".

* `wts_change`: what the changes that cut the term do to its weights; `wts_same`: the others do nothing.
* `feed_high`, `feed_flat`: `feedItemT`; `set_item`: `setItemT` for a term of either kind.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ refOf unitsOf)
open RangeLIS.BelowHalf.Store (Table TableGood)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

variable {x : Desk₀} {φ : Fam} {W : Ind.Truth} {I : Ind.Place} {n S κ₀ K κ N D E π a b : ℕ} {Λ : ℤ} {C : Term} {J : Tale} {ev : ℕ → ℕ} {Φ : ℕ → Mat} {cs : Array Cell}

/-! ### The weights of a term -/

/-- The changes of `L` that begin or end between two sites of `r₁ … r₂`. -/
def cutting (r₁ r₂ : ℤ) (L : List Shift) : List Shift := L.filter fun u => decide (Cuts r₁ r₂ u)

/-- **The weights after a change of the family**: `V` are the changes in the form of the term. -/
theorem wts_change {π' : ℕ} {L : List Shift} (h : φ.Ok I n S π) (hf : ∀ i y, (φ.shape I.e).Feas i y → φ.f π' i y = φ.f π i y + nameLine L i y) {z : Box} (he : z.r₂ ≤ I.e) {i y : ℤ} (f : (full φ.n₀ φ.n₁ z.r₁ z.r₂).Feas i y) :
    wts φ Λ z.r₁ π' i y = wts φ Λ z.r₁ π i y + nameLine (localOf φ.lo z.r₁ z.r₂ (named φ.n₀ φ.n₁ (cutting z.r₁ z.r₂ L))) i y := by
  obtain ⟨f1, f2⟩ := feas_full.1 f
  rw [named_line f1]
  exact local_change (fun y' a c => hf i y' (fam_feas.2 ⟨f1, a, c⟩)) he (h.clip i i f1.1 le_rfl f1.2).2.2 f2.1 f2.2

/-- **A change that is uniform on the term is none.** -/
theorem wts_same {π' : ℕ} {L : List Shift} (h : φ.Ok I n S π) (hf : ∀ i y, (φ.shape I.e).Feas i y → φ.f π' i y = φ.f π i y + nameLine L i y) {z : Box} (he : z.r₂ ≤ I.e) (no : cutting z.r₁ z.r₂ L = []) : SameOn z φ (wts φ Λ z.r₁ π') (wts φ Λ z.r₁ π) := fun i y f => by
  rw [wts_change h hf he f, no]
  show _ + 0 = _
  rw [add_zero]

/-! ### A high cell -/

/-- **A new family at a high cell**, on the present references. -/
theorem feed_high {P P₂ : Price} (hP : ReweighGood P) (hP₂ : TableGood Table.Is P₂) (hJ : J.Ok I.d I.e ev n E) (hT : Tells x.kit C J n K D) (h0 : LentOk x φ W I n S κ₀ Λ π) (h1 : LentOk x φ W I n S κ₀ Λ D) (hΛ : 1 ≤ Λ) (hκ : K ≤ κ ∧ 4 * κ₀ ≤ κ)
    (h : HighIs cs J φ Φ a (2 * D) N n κ) (hu : J.u ≤ D) (room : 2 * D < N) (hw : SameOn J.z φ (wts φ Λ J.z.r₁ π) (Φ (2 * D))) (hw' : SameOn J.z φ (Φ (2 * D + 1)) (wts φ Λ J.z.r₁ D)) {V : List Shift} (hV : ∀ v ∈ V, φ.n₀ ≤ v.1 ∧ v.1 ≤ φ.n₁)
    (hf : ∀ i y, (full φ.n₀ φ.n₁ J.z.r₁ J.z.r₂).Feas i y → Φ (2 * D + 1) i y = Φ (2 * D) i y + nameLine V i y) :
    ∃ cs', (feedItemT x π D C V (.high cs)).val = .high cs' ∧ HighIs cs' J φ Φ a (2 * D + 1) N n κ ∧
      (feedItemT x π D C V (.high cs)).cost ≤ J.m * ((P.unit n κ + 3 * P₂.unit n 0 + 2) * (unitsOf V + 1) + 3 * Log.price.1.unit N 0 + 2) + 1 := by
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩, b7⟩ := hJ.box
  have he : J.z.r₂ ≤ I.e := by omega
  have dt : 2 * D / 2 = D := by omega
  have dt' : (2 * D + 1) / 2 = D := by omega
  have rf := h0.reads (C := C) (by rw [hT.dom]; exact b3) (by rw [hT.dom]; exact he)
  have rf' := h1.reads (C := C) (by rw [hT.dom]; exact b3) (by rw [hT.dom]; exact he)
  rw [hT.dom] at rf rf'
  have mono : ∀ {r : Entry} {S : Shape} {M : Mat} {k : ℕ}, r.Reads S M k → k ≤ κ → r.Reads S M κ := fun h hk y p f => ⟨(h y p f).1, (h y p f).2.trans hk⟩
  set F : ℕ → StandLayer → Cell → Steps Cell := fun _ l c => do
    let y ← c.L.top
    match y with
    | none => return c
    | some y => c.feedT (2 * D + 1) (weightsT x π C) (weightsT x D C) (l.rA y.1) (l.rC y.1) V with eF
  have one : ∀ (γ : ℕ) (l : StandLayer) (c : Cell), (x.kit.stand C)[γ]? = some l → cs[γ]? = some c → (∃ d, (F γ l c).val.Is (J.slab φ γ d) J.z.c₁ J.z.c₂ Φ (J.A γ) (J.C γ) (fun k => J.ref γ (k / 2)) a (2 * D + 1) N n κ) ∧
      (F γ l c).cost ≤ (P.unit n κ + 3 * P₂.unit n 0 + 2) * (unitsOf V + 1) + 3 * Log.price.1.unit N 0 := fun γ l c hl hc => by
    have hγ : γ < J.m := hT.size ▸ (List.getElem?_eq_some_iff.1 hl).1
    obtain ⟨d, hd⟩ := h.2 γ c hc
    obtain ⟨O, g, line⟩ := hd.good
    obtain ⟨⟨v, y⟩, y1, ⟨y2, y3⟩, y4⟩ := line.top
    simp only [dt] at y2
    obtain ⟨-, i, i1, i2, i3⟩ := ref_quiet hJ hγ hu le_rfl fun _ h => h
    have ev0 : v = J.ad γ i := y2.trans i1
    obtain ⟨r1, r2⟩ := hT.reads γ l hl i i2
    have size := line.room
    obtain ⟨s1, -, s3⟩ := hd.feed (s := 2 * D + 1) (rf := weightsT x π C) (rf' := weightsT x D C) (ra := l.rA (J.ad γ i)) (rc := l.rC (J.ad γ i)) (V := V) hP hP₂ (by omega) (by omega) (fun k k1 k2 => by rw [show k = 2 * D + 1 by omega, dt, dt']) (fun k k1 k2 => by omega)
      (fun i' y' f => ⟨(rf i' y' f).1.trans (hw i' y' f), (rf i' y' f).2.trans hκ.2⟩) (fun i' y' f => ⟨(rf' i' y' f).1.trans (hw' i' y' f).symm, (rf' i' y' f).2.trans hκ.2⟩) (by rw [dt, i1]; exact mono r1 hκ.1) (by rw [dt, i1]; exact mono r2 hκ.1)
      (rising_congr (h1.rising hΛ he) hw') hV hf
    have e1 : (F γ l c).val = (c.feedT (2 * D + 1) (weightsT x π C) (weightsT x D C) (l.rA (J.ad γ i)) (l.rC (J.ad γ i)) V).val := by simp only [eF, val_bind, y1, ev0]
    have e2 : (F γ l c).cost = c.L.top.cost + (c.feedT (2 * D + 1) (weightsT x π C) (weightsT x D C) (l.rA (J.ad γ i)) (l.rC (J.ad γ i)) V).cost := by simp only [eF, cost_bind, y1, ev0]
    rw [e1, e2]
    exact ⟨⟨d, s1⟩, by omega⟩
  obtain ⟨s1, s2, s3⟩ := alongT_spec F (x.kit.stand C) 0 cs
  have e1 : (feedItemT x π D C V (.high cs)).val = .high (alongT F 0 (x.kit.stand C) cs).val := rfl
  have e2 : (feedItemT x π D C V (.high cs)).cost = (alongT F 0 (x.kit.stand C) cs).cost := rfl
  refine ⟨_, e1, ⟨s1.trans h.1, fun γ c' hc' => ?_⟩, ?_⟩
  · obtain ⟨c, c1, c2⟩ := s2 γ c' hc'
    have hγ : γ < J.m := h.1 ▸ (Array.getElem?_eq_some_iff.1 c1).1
    rcases c2 with ⟨y, -, y2, y3⟩ | ⟨y1, -⟩
    · rw [y3]; exact (one γ y c (by simpa using y2) c1).1
    · have := hT.size
      rcases y1 with y1 | y1
      · omega
      · rw [Nat.sub_zero, List.getElem?_eq_none_iff] at y1; omega
  · have c := s3 (fun _ => (P.unit n κ + 3 * P₂.unit n 0 + 2) * (unitsOf V + 1) + 3 * Log.price.1.unit N 0) fun i y c hy hc => by rw [Nat.zero_add] at hc ⊢; exact (one i y c hy hc).2
    rw [List.map_const', List.sum_replicate, hT.size, smul_eq_mul] at c
    rw [e2]
    rw [Nat.mul_add J.m _ 2]
    omega

end RangeLIS.Curve.Quest
