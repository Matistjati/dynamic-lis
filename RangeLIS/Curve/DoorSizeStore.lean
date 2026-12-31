import RangeLIS.Curve.ALogOk
import RangeLIS.BelowHalf.SizeHighBirth

/-!
# The size of the stored numbers, part 4: versions and the index of rectangles

**Paper:** `sec:formal`, "The size of the numbers".

The lists of all numbers of `Vec`, `Table`, `Stripe`, `Sweep`, `RectIndex`, and the bound for the index that a closed generation keeps.

| here | says |
|---|---|
| `Sized B L` | every number of the list is at most `B` in absolute value |
| `vecN`, `tabN`, `stripeN`, `sweepN`, `indexN` | all numbers, with the ranges and the depths |
| `sweep_in`, `rects_in` | the index of rectangles with the weights `w`: only the ranges, the numbers of the events and sums of weights are stored; the places of the rectangles are not |

Nothing is asked of the rectangles: the bound holds for every list.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.BelowHalf.Store (Vec Table Cold)
open DynLIS.CubeOuter (lg)
open RangeLIS.Charges (lenS lenS_val)

/-- Every number of the list is at most `B` in absolute value. -/
def Sized (B : ℤ) (L : List ℤ) : Prop := ∀ x ∈ L, |x| ≤ B

theorem Sized.mono {B B' : ℤ} {L : List ℤ} (h : Sized B L) (hB : B ≤ B') : Sized B' L := fun x hx => (h x hx).trans hB

theorem sized_nil {B : ℤ} : Sized B [] := fun _ hx => absurd hx List.not_mem_nil

theorem sized_cons {B a : ℤ} {L : List ℤ} : Sized B (a :: L) ↔ |a| ≤ B ∧ Sized B L := List.forall_mem_cons

theorem sized_append {B : ℤ} {L M : List ℤ} : Sized B (L ++ M) ↔ Sized B L ∧ Sized B M := List.forall_mem_append

theorem sized_flat {α : Type} {B : ℤ} {f : α → List ℤ} {L : List α} : Sized B (L.flatMap f) ↔ ∀ x ∈ L, Sized B (f x) := by
  simp only [Sized, List.mem_flatMap]
  exact ⟨fun h x hx y hy => h y ⟨x, hx, hy⟩, fun h y ⟨x, hx, hy⟩ => h x hx y hy⟩

def vecN (v : Vec) : List ℤ := v.lo :: v.hi :: (v.d : ℤ) :: v.t.nums

def tabN {α : Type} (f : α → List ℤ) (T : Table α) : List ℤ := T.lo :: T.hi :: (T.d : ℤ) :: T.t.leaves.flatMap f

def stripeN : Stripe → List ℤ
  | ⟨lo, hi, p, m⟩ => lo :: hi :: (vecN p ++ vecN m)

def sweepN : Sweep → List ℤ
  | ⟨ver, tab⟩ => vecN ver ++ tabN stripeN tab

def indexN : RectIndex → List ℤ
  | ⟨rows, cols, cnt⟩ => sweepN rows ++ (sweepN cols ++ sweepN cnt)

/-! ### Tables and versions -/

theorem leaves_put {α : Type} (i : ℤ) (x : α) : ∀ (d : ℕ) (a b : ℤ) (t : RangeLIS.BelowHalf.Store.Arr α), ∀ y ∈ (RangeLIS.BelowHalf.Store.Arr.put i x d a b t).val.leaves, y = x ∨ y ∈ t.leaves
  | 0, a, b, t, y, hy => by
    simp only [RangeLIS.BelowHalf.Store.Arr.put, val_bind, val_pure, RangeLIS.BelowHalf.Store.Arr.leaves, List.mem_singleton] at hy
    exact .inl hy
  | d + 1, a, b, t, y, hy => by
    have l : ∀ z ∈ t.left.leaves, z ∈ t.leaves := by cases t <;> simp +contextual [RangeLIS.BelowHalf.Store.Arr.left, RangeLIS.BelowHalf.Store.Arr.leaves]
    have r : ∀ z ∈ t.right.leaves, z ∈ t.leaves := by cases t <;> simp +contextual [RangeLIS.BelowHalf.Store.Arr.right, RangeLIS.BelowHalf.Store.Arr.leaves]
    simp only [RangeLIS.BelowHalf.Store.Arr.put, val_bind, val_ite, val_pure] at hy
    split_ifs at hy <;> rcases List.mem_append.1 hy with hy | hy
    · exact (leaves_put i x d _ _ _ y hy).imp_right (l y)
    · exact .inr (r y hy)
    · exact .inr (l y hy)
    · exact (leaves_put i x d _ _ _ y hy).imp_right (r y)

theorem lg_small (n : ℕ) : lg n ≤ n + 2 := by
  unfold lg
  have : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
  omega

/-- The depth of a new table or version. -/
theorem wide_small (n : ℕ) : (DynLIS.CubeBlock.K3.wide n).val.1 ≤ n + 3 := by
  have := (DynLIS.CubeBlock.K3.wide_spec n).2.2.1
  have := lg_small n
  change _ ≤ lg n + 1 at *
  omega

/-- All numbers of a version. -/
theorem vec_sized {H O V : ℤ} {v : Vec} (h : v.In H) (f : v.Fits O V) (hV : O ≤ V) (hH : 0 ≤ H) : Sized (2 * H + O + V + 3) (vecN v) := by
  have p := f.pos
  have d : (v.d : ℤ) ≤ 2 * H + 3 := by
    have a := h.2.2
    have b := lg_small (2 * H).toNat
    have c : ((2 * H).toNat : ℤ) = 2 * H := Int.toNat_of_nonneg (by omega)
    omega
  refine sized_cons.2 ⟨h.1.trans (by omega), sized_cons.2 ⟨h.2.1.trans (by omega), sized_cons.2 ⟨by rw [abs_of_nonneg (by positivity)]; omega, fun x hx => (f.stored hV x hx).trans (by omega)⟩⟩⟩

theorem zero_small : zeroCold.Small 0 := ⟨fun _ => by simp [zeroCold], fun _ _ => by simp [zeroCold]⟩

/-- A stripe: its range, and sums of weights up to `O`. -/
structure StripeIn (H O : ℤ) (W : Stripe) : Prop where
  rng : |W.lo| ≤ H ∧ |W.hi| ≤ H
  has : W.p.In H ∧ W.m.In H
  p : W.p.Fits O O
  m : W.m.Fits O O

variable {H O B : ℤ} {W : Stripe}

theorem StripeIn.mono (h : StripeIn H O W) (hO : O ≤ B) : StripeIn H B W := ⟨h.rng, h.has, h.p.mono hO hO, h.m.mono hO hO⟩

theorem StripeIn.sized (h : StripeIn H O W) (hH : 0 ≤ H) : Sized (2 * H + 2 * O + 3) (stripeN W) := by
  have p := h.p.pos
  refine sized_cons.2 ⟨h.rng.1.trans (by omega), sized_cons.2 ⟨h.rng.2.trans (by omega), sized_append.2 ⟨?_, ?_⟩⟩⟩
  · exact (vec_sized h.has.1 h.p le_rfl hH).mono (by omega)
  · exact (vec_sized h.has.2 h.m le_rfl hH).mono (by omega)

theorem stripe_zero {lo hi : ℤ} (h1 : |lo| ≤ H) (h2 : |hi| ≤ H) : StripeIn H 0 (Stripe.zeroT lo hi).val :=
  ⟨⟨h1, h2⟩, ⟨RangeLIS.BelowHalf.Piece.vec_in h1 h2, RangeLIS.BelowHalf.Piece.vec_in h1 h2⟩, Vec.start_size lo hi le_rfl, Vec.start_size lo hi le_rfl⟩

theorem StripeIn.add (h : StripeIn H O W) (l r c : ℤ) : StripeIn H (O + |c|) (W.addT l r c).val :=
  ⟨h.rng, h.has, Vec.add_size zero_small (by omega) h.p l r c, by have := Vec.add_size zero_small (by omega) h.m l r (-c); rwa [abs_neg] at this⟩

/-! ### The sweep -/

/-- The weights of the events. -/
def mass (E : List (ℤ × Piece)) : ℤ := (E.map fun x => |x.2.2.2|).sum

theorem mass_nonneg (E : List (ℤ × Piece)) : 0 ≤ mass E := List.sum_nonneg fun x hx => by
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _

structure SweepIn (H B : ℤ) (A : Sweep) : Prop where
  ver : A.ver.In H ∧ A.ver.Fits 0 B
  rng : |A.tab.lo| ≤ B ∧ |A.tab.hi| ≤ B ∧ (A.tab.d : ℤ) ≤ B + 3
  tab : ∀ W ∈ A.tab.t.leaves, StripeIn H B W

theorem SweepIn.sized {A : Sweep} (h : SweepIn H B A) (hH : 0 ≤ H) (hB : 0 ≤ B) : Sized (2 * H + 2 * B + 3) (sweepN A) := by
  refine sized_append.2 ⟨(vec_sized h.ver.1 h.ver.2 hB hH).mono (by omega), ?_⟩
  refine sized_cons.2 ⟨h.rng.1.trans (by omega), sized_cons.2 ⟨h.rng.2.1.trans (by omega), sized_cons.2 ⟨by rw [abs_of_nonneg (by positivity)]; have := h.rng.2.2; omega, sized_flat.2 fun W hW => (h.tab W hW).sized hH⟩⟩⟩

theorem sweep_in {hi : ℤ} : ∀ (E : List (ℤ × Piece)) (e : ℤ) (W : Stripe) (A : Sweep) (O : ℤ), StripeIn H O W → 0 ≤ e → O + mass E ≤ B → e + E.length ≤ B → SweepIn H B A → SweepIn H B (sweepGoT hi E e W A).val
  | [], _, _, _, _, _, _, _, _, h => h
  | x :: E, e, W, A, O, hW, he, hO, hn, h => by
    have m : mass (x :: E) = |x.2.2.2| + mass E := by simp [mass]
    have m0 := mass_nonneg E
    rw [List.length_cons] at hn; push_cast at hn
    have hW' := hW.add x.2.1 x.2.2.1 x.2.2.2
    simp only [sweepGoT, val_bind]
    refine sweep_in E (e + 1) _ _ (O + |x.2.2.2|) hW' (by omega) (by omega) (by omega) ⟨⟨h.ver.1, Vec.set_size zero_small (by omega) h.ver.2 _ _ (by rw [abs_of_nonneg he]; omega)⟩, h.rng, fun w hw => ?_⟩
    rcases leaves_put _ _ _ _ _ _ w hw with rfl | hw
    · exact hW'.mono (by omega)
    · exact h.tab w hw

theorem rSweep_in {lo hi lo' hi' : ℤ} (h : (|lo| ≤ H ∧ |hi| ≤ H) ∧ |lo'| ≤ H ∧ |hi'| ≤ H) {E : List (ℤ × Piece)} (hm : mass E ≤ B) (hn : (E.length : ℤ) + 1 ≤ B) : SweepIn H B (rSweepT lo hi lo' hi' E).val := by
  have p := (sortT_spec (fun x y : ℤ × Piece => decide (x.1 ≤ y.1)) E).1
  have l := p.length_eq
  have m : mass (sortT (fun x y : ℤ × Piece => decide (x.1 ≤ y.1)) E).val = mass E := (p.map _).sum_eq
  have z := stripe_zero (H := H) h.2.1 h.2.2
  have B0 : 0 ≤ B := by omega
  simp only [rSweepT, val_bind, lenS_val]
  generalize (sortT (fun x y : ℤ × Piece => decide (x.1 ≤ y.1)) E).val = S at *
  generalize (Stripe.zeroT lo' hi').val = W at *
  have t : SweepIn H B ⟨(Vec.start lo hi).val, ((Table.start 0 (S.length : ℤ)).val.put 0 W).val⟩ := by
    refine ⟨⟨RangeLIS.BelowHalf.Piece.vec_in h.1.1 h.1.2, Vec.start_size lo hi le_rfl⟩, ⟨?_, ?_, ?_⟩, fun w hw => ?_⟩
    · change |(0 : ℤ)| ≤ B; simpa using B0
    · change |(S.length : ℤ)| ≤ B
      rw [l, abs_of_nonneg (by positivity)]; omega
    · have := wide_small ((S.length : ℤ) - 0).toNat
      change (((DynLIS.CubeBlock.K3.wide ((S.length : ℤ) - 0).toNat).val.1 : ℕ) : ℤ) ≤ B + 3
      omega
    · rcases leaves_put _ _ _ _ _ _ w hw with rfl | hw
      · exact z.mono B0
      · exact absurd hw List.not_mem_nil
  exact sweep_in S 1 W _ 0 z (by omega) (by omega) (by omega) t

/-! ### The index -/

/-- The weights of the rectangles. -/
def weight (L : List Rect) : ℤ := (L.map fun x => |x.2|).sum

theorem rows_mass : ∀ L : List Rect, mass (rowsT L).val = 2 * weight L ∧ (rowsT L).val.length = 2 * L.length
  | [] => ⟨rfl, rfl⟩
  | x :: L => by
    obtain ⟨a, b⟩ := rows_mass L
    simp only [mass, weight] at a ⊢
    simp only [rowsT, val_bind, val_pure, List.map_cons, List.sum_cons, List.length_cons, abs_neg, a, b]
    exact ⟨by ring, by ring⟩

theorem cols_mass : ∀ L : List Rect, mass (colsT L).val = 2 * weight L ∧ (colsT L).val.length = 2 * L.length
  | [] => ⟨rfl, rfl⟩
  | x :: L => by
    obtain ⟨a, b⟩ := cols_mass L
    simp only [mass, weight] at a ⊢
    simp only [colsT, val_bind, val_pure, List.map_cons, List.sum_cons, List.length_cons, abs_neg, a, b]
    exact ⟨by ring, by ring⟩

theorem corners_len : ∀ L : List Rect, (cornersT L).val.length = 4 * L.length
  | [] => rfl
  | x :: L => by simp only [cornersT, val_bind, val_pure, List.length_cons, corners_len L]; ring

theorem cancel_len : ∀ (m : ℕ) (L : List (ℤ × ℤ × ℤ)), L.length ≤ m → (cancelT L).val.length ≤ L.length
  | _, [], _ => by simp [cancelT]
  | _, [x], _ => by rw [cancelT]; simp only [val_bind]; split_ifs <;> simp
  | 0, _ :: _ :: _, h => by simp at h
  | m + 1, x :: y :: L, h => by
    simp only [List.length_cons] at h
    have a := cancel_len m ((x.1, x.2.1, x.2.2 + y.2.2) :: L) (by simp only [List.length_cons]; omega)
    have b := cancel_len m (y :: L) (by simp only [List.length_cons]; omega)
    simp only [List.length_cons] at a b
    rw [cancelT]
    simp only [val_bind]
    split_ifs <;> simp only [val_bind, val_pure, List.length_cons] <;> omega

theorem mixed_len (L : List Rect) : (mixedT L).val.length ≤ 4 * L.length := by
  have := cancel_len _ (sortT before (cornersT L).val).val le_rfl
  rw [(sortT_spec before (cornersT L).val).1.length_eq, corners_len] at this
  simpa only [mixedT, val_bind] using this

/-- **All numbers of the index of a list of rectangles.** -/
theorem rects_in {r₀ r₁ c₀ c₁ : ℤ} (h : (|r₀| ≤ H ∧ |r₁| ≤ H) ∧ |c₀| ≤ H ∧ |c₁| ≤ H) (L : List Rect) : Sized (2 * H + 4 * weight L + 8 * L.length + 5) (indexN (rectsT r₀ r₁ c₀ c₁ L).val) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans h.1.1
  have w0 : 0 ≤ weight L := List.sum_nonneg fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
  obtain ⟨a1, a2⟩ := rows_mass L
  obtain ⟨b1, b2⟩ := cols_mass L
  have c2 := mixed_len L
  set M := ((mixedT L).val.map fun x : ℤ × ℤ × ℤ => ((x.1, x.2.1, c₁, 1) : ℤ × Piece)) with hM
  have c1 : mass M = (mixedT L).val.length := by simp [hM, mass, Function.comp_def]
  have c3 : M.length = (mixedT L).val.length := by simp [hM]
  have one := rSweep_in (B := 2 * weight L + 4 * L.length + 1) h (E := (rowsT L).val) (by omega) (by omega)
  have two := rSweep_in (B := 2 * weight L + 4 * L.length + 1) h.symm (E := (colsT L).val) (by omega) (by omega)
  have three := rSweep_in (B := 2 * weight L + 4 * L.length + 1) h (E := M) (by omega) (by omega)
  have e : indexN (rectsT r₀ r₁ c₀ c₁ L).val = sweepN (rSweepT r₀ r₁ c₀ c₁ (rowsT L).val).val ++ (sweepN (rSweepT c₀ c₁ r₀ r₁ (colsT L).val).val ++ sweepN (rSweepT r₀ r₁ c₀ c₁ M).val) := by
    simp only [rectsT, val_bind, val_pure, val_mapL, indexN, hM]
  rw [e]
  exact sized_append.2 ⟨(one.sized H0 (by omega)).mono (by omega), sized_append.2 ⟨(two.sized H0 (by omega)).mono (by omega), (three.sized H0 (by omega)).mono (by omega)⟩⟩

end RangeLIS.Curve.Size
