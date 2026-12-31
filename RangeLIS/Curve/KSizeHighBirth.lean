import RangeLIS.Curve.KSizeHighLay
import RangeLIS.Curve.KBirthMain

/-!
# The size of the stored numbers, high cells 8: the birth of a layer

**Paper:** `sec:formal`, "The size of the numbers".

`flank_start`: a leg at the birth; the static oracle by `K4.build_nums`, the profiles are zero.  `lay_start`: a layer.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open WaveLIS (Point)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log Lay)
open RangeLIS.BelowHalf.Store (Table tableGood)
open DynLIS.CubeBlock.K3 (first last)

variable {A : Maker} {W : Truth} {b : ℕ} {B H : ℤ}

theorem zeros_in {J : Ind.Place} (h1 : |J.d| ≤ H) (h2 : |J.e| ≤ H) : ∀ (L : List Trail) (i : ℤ) (T : Table (Array Stripe)), profIn B H 0 T → profIn B H 0 (zerosT J i L T).val
  | [], _, _, h => h
  | w :: L, i, T, h => by
    simp only [zerosT, val_bind, val_traverseL, val_toArrayL]
    refine zeros_in h1 h2 L (i + 1) _ (h.put i fun X hX => ?_)
    simp only [List.mem_map] at hX
    obtain ⟨_, _, rfl⟩ := hX
    exact stripe_zero h1 h2

theorem filed_start (R : List Role) {hi : ℤ} (h : 0 ≤ hi) : Filed R (Table.start (α := Tall.Kid A) 0 hi).val := by
  have p := (tableGood.2 (Tall.Kid A) hi.toNat 0 hi h (by omega)).1.1
  exact ⟨⟨rfl, h⟩, p.wide, trivial⟩

/-- **One leg at the birth.** -/
theorem flank_start {fx : Fix} {p E : ℕ} {J : Ind.Place} {n₀ n₁ c₀ c₁ : ℤ} {V Z : List Point} {S : DynLIS.CubeBlock.K4.Snap} (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok b) (R : Room W.n B) (hn : |n₀| ≤ W.n ∧ |n₁| ≤ W.n) :
    Kept B W.n (grow W.n) J.D₀ (flankT (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val := by
  obtain ⟨r1, r2, -⟩ := R.facts
  have hs := H.sizes hW
  have lab := H.leg.place.labels
  have sl := H.leg.place.slab
  have hX := hW.pos
  have en : fx.sd.n = W.n := by rw [H.fix.1]; rfl
  have nm := H.leg.names
  have zero : profIn B W.n 0 (verOf fx p J n₀ n₁ V Z).prof := zeros_in (by rw [abs_le]; omega) (by rw [abs_le]; omega) _ _ _
    (tab_start (hn.1.trans (by omega)) (hn.2.trans (by omega)) (by omega) (by omega))
  have vin : verIn B (verOf fx p J n₀ n₁ V Z) := ⟨zero.imp fun P k X hX => ((k X hX).sized (by positivity)).mono (by omega), fun v hv => absurd hv List.not_mem_nil, fun X hX => by simp [verOf] at hX⟩
  rw [flankT_val]
  have t := H.tree_spec hW
  refine ⟨fun z hz => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := H.leg.inside z (by simpa [coreOf] using hz)
    exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  · have sd : (side J : ℤ) = 2 * (J.b - J.a) + 2 * (J.e - J.d) + 2 := by unfold side; omega
    show DynLIS.CubeBlock.Nums.snap B S
    rw [H.leg.base]
    refine DynLIS.CubeBlock.K4.build_nums (C := 26 * W.n + 2) (by omega) (fun q hq => ?_) (by omega) ?_
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
        have := H.leg.inside v hv
        simp only [DynLIS.CubeBlock.Nums.pt, Tall.odd, abs_le]; omega
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
        have := (Finset.mem_filter.1 ((H.leg.mem v).1 hv)).2
        simp only [DynLIS.CubeBlock.Nums.pt, Tall.even, abs_le]; omega
    · have l1 : V.length + 2 * Z.length ≤ 3 * W.n + 1 := by omega
      have l2 : side J + 2 ≤ 26 * W.n + 4 := by omega
      have l3 : (((V.map (Tall.odd J)).length + 2 * (Z.map (Tall.even J)).length) * (side J + 2) : ℕ) ≤ (3 * W.n + 1) * (26 * W.n + 4) := by
        rw [List.length_map, List.length_map]; exact Nat.mul_le_mul l1 l2
      refine le_trans (Int.ofNat_le.2 l3) (le_trans ?_ (show 1000 * ((W.n : ℤ) + 2) ^ 5 ≤ B from R))
      have a : ((W.n : ℤ) + 2) ^ 2 ≤ ((W.n : ℤ) + 2) ^ 5 := pow_le_pow_right₀ (by omega) (by norm_num)
      push_cast
      nlinarith
  · show (waysOf fx p J n₀ n₁ V Z).toArray.size ≤ (n₁ + 1 - n₀).toNat
    rw [List.size_toArray, H.ways_length hW]; exact hs.2.2.2.1.symm.le
  · refine kids_filed fx _ _ _ (filed_start _ (by omega)) fun r hr => ⟨hr, ?_⟩
    show (r.id : ℤ) ≤ 2 * (n₁ + 1 - n₀) + ((cutsOf fx p J Z).length : ℕ)
    have := t.2.1.2 r hr; have := H.split.1; omega
  · exact log_start (by rw [en]; omega) vin
  · refine ⟨verOf fx p J n₀ n₁ V Z, ?_, zero.mono (by show (0 : ℤ) ≤ ((0 : ℕ) : ℤ) * _; simp)⟩
    have l := (Log.start_is (n := fx.sd.n) (date := fun i => J.D₀ + i) (fun i j h => by dsimp only; omega) (verOf fx p J n₀ n₁ V Z)).1
    exact l.top_val
  · exact log_start (by rw [en]; omega) (by simp only [abs_zero]; omega)

/-- The pivots with their ranges. -/
theorem lay_in {a c : ℤ} {z : Box} {Z P : List Point} {n : ℕ} (hP : ∀ v ∈ P, PtIn B v) (hn : P.length ≤ n) (hB : (n : ℤ) + 1 ≤ B) : layIn B (layT a c z Z P).val ∧ ∀ e s, |(layT a c z Z P).val.end_ e s| ≤ n + 1 := by
  have f : ∀ q : ℤ → Steps Bool, |(first 0 ((P.toArray.size : ℤ) - 1) q).val| ≤ n + 1 := fun q => by
    have := RangeLIS.BelowHalf.Dual.first_near q 0 ((P.toArray.size : ℤ) - 1)
    rw [List.size_toArray] at *; rw [abs_le]; omega
  have l : ∀ q : ℤ → Steps Bool, |(last 0 ((P.toArray.size : ℤ) - 1) q).val| ≤ n + 1 := fun q => by
    have := RangeLIS.BelowHalf.Dual.first_near (fun i => do let b ← q i; return !b) 0 ((P.toArray.size : ℤ) - 1)
    simp only [last, val_bind, val_pure]
    rw [List.size_toArray] at *; rw [abs_le]; omega
  refine ⟨⟨fun v hv => hP v (by
    have hv : v ∈ (toArrayL P).val.toList := hv
    rw [val_toArrayL] at hv; simpa using hv), (f _).trans hB, (f _).trans hB, (l _).trans hB, (l _).trans hB⟩, fun e s => ?_⟩
  cases e <;> cases s <;> [exact f _; exact f _; exact l _; exact l _]

/-- **A layer at its birth.** -/
theorem lay_start {I : Ind.Place} {N : Ind.Num} {q : Plot} {v E : ℕ} {P : List Point} {p : Par} {k : ℕ × ℕ} {κ₀ κ : ℕ} (hS : Site W I N q v) (hW : W.Ok b) (hP : Picked W I q P) (hT : Thin W N E P) (hF : Fitting W b p k κ₀ κ N q.p E) (R : Room W.n B) :
    LayKept B W.n q.D (layerOf A q P).val := by
  obtain ⟨r1, -, -⟩ := R.facts
  have hX := hW.pos.2
  have pl := home_ok hS
  have sl : 0 ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ W.X := pl.slab
  have lab : 0 ≤ q.dom.r₁ ∧ q.dom.r₁ ≤ q.dom.c₂ ∧ q.dom.c₂ ≤ W.n := pl.labels
  have box := hS.box.1
  have few := hT.few.2
  have some := hP.some
  have en : q.fx.sd.n = W.n := by rw [hS.fix]; rfl
  obtain ⟨-, -, el⟩ := layer_lay (A := A) (q := q) (P := P)
  obtain ⟨l1, l2⟩ := lay_in (B := B) (a := q.fx.I.a) (c := q.fx.I.b) (z := q.dom) (Z := q.pts) (P := P) (n := W.n) (fun v hv => by
    have := mem_home (hP.inside v hv)
    exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩) few (by omega)
  have two := flank_start (A := A) (c₀ := q.dom.c₁) (c₁ := q.dom.c₂) (start_two hS hP hT hF) hW R ⟨by simp, by rw [abs_le]; omega⟩
  have one := flank_start (A := A) (c₀ := q.fx.sd.n - q.dom.r₂) (c₁ := q.fx.sd.n - q.dom.r₁) (start_one hS hP hT hF) hW R ⟨by rw [abs_le]; omega, by simp⟩
  rw [← layer_two] at two
  rw [← layer_one A hS] at one
  refine ⟨l1, l2, one, two, log_start (by rw [en]; omega) (trees_in ⟨?_, ?_, ?_, ?_⟩ (fun a s => ?_) ?_)⟩
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega
  · have := l2 a s; omega
  · have e : (layT q.fx.I.a q.fx.I.b q.dom q.pts P).val.last = (P.length : ℤ) - 1 := el
    rw [e, abs_of_nonneg (by omega)]; omega

end RangeLIS.Curve.Size.High
