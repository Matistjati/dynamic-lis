module

public import RangeLIS.BelowHalf.SizeHighCell

/-!
# The size of the numbers in a wave

A small piece returns the interval of the outputs that change. The next piece gets it, and a low term keeps it in its log. The interval is found by searches of the piece itself, so its size does
not grow from piece to piece: **`shift_close`** (at most `H + 1`, whatever the name is) and **`apply_close`** (at most `cap W M₀ X + 5 k + 3` for a name after `k` events), on every tape.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store

variable {B : Base} {C₀ O V : ℤ} {R : Roots} {E : Event} {M M' : ℤ → ℤ → Steps ℤ}

theorem edit_wave : (edit B M M' R E).val.2 = (changed B M R E).val := by
  simp only [edit, val_bind]
  cases E.wt <;> simp only [val_ite, val_bind, val_pure] <;> split_ifs <;> rfl

theorem clip_near {K : Clip} (hc : |K.c| ≤ V) (hd : |K.d| ≤ V) (D : Dir) (z : ℤ) : |(K.ends D z).val.1| ≤ V + 1 := by
  simp only [Clip.ends, val_bind, val_pure]; rw [abs_le] at *; omega

theorem spot_near (hB : B.Small C₀) (hV : C₀ + O ≤ V) (h : R.Fits O V) (hr : ∀ z, |(E.rows z).val.1| ≤ V + 1) : ∀ m, (spot B M R E).val = some m → |m| ≤ V + 1 := by
  have O0 := h.b.pos
  intro m hm
  simp only [spot] at hm
  split at hm
  · simp only [val_bind] at hm
    split at hm
    · simp at hm
    · simp only [val_bind, val_pure, Option.some.injEq] at hm
      subst hm
      exact (Vec.get_size hB.u hV h.u _).trans (by omega)
  · simp only [val_bind] at hm
    split at hm
    · simp at hm
    · rename_i z _
      simp only [val_bind, val_pure, Option.some.injEq] at hm
      subst hm
      have a := (span_size (M := M) hB (by omega : C₀ ≤ V) (R.G.get B.G) z (Vec.get_size hB.u hV h.u z)).1
      simp only [ends, val_bind]
      exact abs_max_le_max_abs_abs.trans (max_le a (hr z))

/-- **The arguments whose maximum changes**, for any event on any state. -/
theorem changed_near (hB : B.Small C₀) (hV : C₀ + O ≤ V) (h : R.Fits O V) (h0 : |B.x0| ≤ V) (hr : ∀ z, |(E.rows z).val.1| ≤ V + 1) :
    |(changed B M R E).val.1| ≤ V + 2 ∧ |(changed B M R E).val.2| ≤ V + 2 := by
  have O0 := h.b.pos
  have h1 : |B.x1| ≤ V := hB.x1.trans (by omega)
  simp only [changed, val_ite, val_bind]
  split_ifs
  · split
    · simp only [val_pure]; rw [abs_le] at *; simp only [abs_le]; omega
    · rename_i m hm
      have hm := spot_near hB hV h hr m hm
      simp only [around, val_bind, val_pure]
      have key : ∀ p : ℤ → Steps Bool, |(DynLIS.CubeBlock.K3.first B.x0 m p).val| ≤ V + 2 ∧ |(DynLIS.CubeBlock.K3.last m B.x1 p).val| ≤ V + 2 := fun p => by
        have a := first_near p B.x0 m; have b := last_near p m B.x1
        simp only [abs_le] at *; omega
      exact key _
  · simp only [gains, both, val_bind, val_pure]
    have key : ∀ p p' : ℤ → Steps Bool, |(DynLIS.CubeBlock.K3.first B.x0 B.x1 p).val| ≤ V + 2 ∧ |(DynLIS.CubeBlock.K3.last B.x0 B.x1 p').val| ≤ V + 2 := fun p p' => by
      have a := first_near p B.x0 B.x1; have b := last_near p' B.x0 B.x1
      simp only [abs_le] at *; omega
    exact key _ _

end RangeLIS.BelowHalf.Dual

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open RangeLIS.BelowHalf.Dual (first_near last_near)

/-- Both ends of an interval are at most `b`. -/
def Close (b : ℤ) (J : ℤ × ℤ) : Prop := |J.1| ≤ b ∧ |J.2| ≤ b

theorem Close.mono {b b' : ℤ} {J : ℤ × ℤ} (h : Close b J) (hb : b ≤ b') : Close b' J := ⟨h.1.trans hb, h.2.trans hb⟩

theorem close_none {b : ℤ} (hb : 1 ≤ b) : Close b (1, 0) := ⟨by simpa using hb, by simp; omega⟩

/-! ### Cells -/

section
variable {X : Ctx} {W M₀ Y c₀ : ℤ} {C : Cell} {k : ℕ}

theorem base_le (h : X.S.Small W M₀ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) : Y ≤ Seed.bound W M₀ Y c₀ := by
  have w0 := (abs_nonneg _).trans (h.F 0 0)
  have m0 := (abs_nonneg _).trans (h.M 0 0)
  have c0 := (abs_nonneg _).trans hC.1
  unfold Seed.bound; omega

theorem Cell.weight_close (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) (hs : C.Sites Y) (m : ℤ → ℤ → Steps ℤ) (up : Bool) (v w : ℤ) :
    Close (Seed.bound W M₀ Y c₀ + 5 * k + 2) (C.weight X m up v w).val.2 := by
  have y := base_le h hC
  simp only [Cell.weight, val_bind, val_pure, Dual.edit_wave]
  refine Dual.changed_near (base_small h hx hC.1 C.x0) le_rfl hC.2 (hs.x0.trans (by omega)) fun z => ?_
  change |X.B.x1 + 1| ≤ _
  rw [abs_le] at *; omega

theorem Cell.matrix_close (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) (hs : C.Sites Y) (m m' : ℤ → ℤ → Steps ℤ) (up : Bool) (D : Mask) :
    Close (Seed.bound W M₀ Y c₀ + 5 * k + 2) (C.matrix X m m' up D).val.2 := by
  have y := base_le h hC
  simp only [Cell.matrix, val_bind, val_pure, Dual.edit_wave]
  exact Dual.changed_near (base_small h hx hC.1 C.x0) le_rfl hC.2 (hs.x0.trans (by omega)) fun z => Dual.clip_near (hs.x0.trans (by omega)) (hx.trans (by omega)) _ z

end

/-! ### The majority -/

theorem mostOf_close {b : ℤ} (d : ℕ) (Vs : List (ℤ × ℤ)) : ∀ (l : List (ℤ × ℤ)), (∀ J ∈ l, Close b J) → ∀ J, (mostOf d Vs l).val = some J → Close b J
  | [], _, J, h => by simp [mostOf] at h
  | x :: xs, hl, J, h => by
    have ih := mostOf_close d Vs xs fun J h => hl J (List.mem_cons_of_mem _ h)
    obtain ⟨x1, x2⟩ := hl x List.mem_cons_self
    simp only [mostOf, val_bind, val_ite, val_pure] at h
    generalize (mostOf d Vs xs).val = r at h ih
    -- one place more
    have step : ∀ (r : Option (ℤ × ℤ)) (y : ℤ), |y| ≤ b → (∀ J, r = some J → Close b J) → ∀ J, some (match r with | none => (y, y) | some x => (min x.1 y, max x.2 y)) = some J → Close b J := by
      intro r y hy hr J hJ
      rw [Option.some.injEq] at hJ
      subst hJ
      cases r with
      | none => exact ⟨hy, hy⟩
      | some x => exact ⟨abs_min_le_max_abs_abs.trans (max_le (hr x rfl).1 hy), abs_max_le_max_abs_abs.trans (max_le (hr x rfl).2 hy)⟩
    split_ifs at h
    · exact step _ _ x2 (step r _ x1 ih) J h
    · exact step r _ x2 ih J h
    · exact step r _ x1 ih J h
    · exact ih J h
    · exact ih J h

theorem most_close {b : ℤ} (hb : 1 ≤ b) {Vs : List (ℤ × ℤ)} (h : ∀ J ∈ Vs, Close b J) : Close b (most Vs).val := by
  simp only [most, val_bind, val_pure]
  cases e : (mostOf (lenL Vs).val Vs Vs).val with
  | none => exact close_none hb
  | some J => exact mostOf_close _ Vs Vs h J e

/-! ### Terms -/

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {I : Ink} {s : Inst σs σl} {W M₀ X : ℤ} {k : ℕ}

theorem cap_pos (hI : ∀ i z, |(I.wt i z).val| ≤ W) (hM : 0 ≤ M₀) (hX : 1 ≤ X) : 1 ≤ cap W M₀ X + 5 * k + 2 := by
  have w0 := (abs_nonneg _).trans (hI 0 0)
  unfold cap Seed.bound; omega

theorem repair_close {t : Term} {B : Birth σs σl} (hI : ∀ i z, |(I.wt i z).val| ≤ W) (hB : BirthSmall K q B M₀ X) (ht : t.Near X) (G G' : TermGeo σs σl) {N : TermName}
    (hN : N.After (cap W M₀ X) W k) (hs : N.Sites X) (up : Bool) (D : TermEdit) : Close (cap W M₀ X + 5 * k + 2) (repair K q I t B G G' N up D).val.2 := by
  have one := cap_pos (k := k) hI ((abs_nonneg _).trans (hB.short 0 0)) ht.1
  unfold repair
  split
  · exact Cell.matrix_close (ctxS_small hI hB ht _) ht.2.2 hN hs _ _ _ _
  · rename_i Ls Cs Ds hL
    simp only [val_bind, val_pure, val_mapL, val_toArrayL, val_eachFrom, List.map_map, Nat.zero_add]
    refine most_close one fun J hJ => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hJ
    simp only [Function.comp_apply]
    unfold editLayer
    split
    · rename_i L C₀ D h1 h2 h3
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := layers hI hB ht hL h1
      simp only [val_bind, val_pure]
      exact Cell.weight_close b1 b2 (hN j _ h2).2 (hs j _ h2).2 _ _ _ _
    · rename_i L C₀ D h1 h2 h3
      obtain ⟨-, b1, b2⟩ := layers hI hB ht hL h1
      simp only [val_bind, val_pure]
      exact Cell.matrix_close b1 b2 (hN j _ h2).2 (hs j _ h2).2 _ _ _ _
    · exact close_none one
  · exact close_none one

/-! ### Names -/

variable {v : Name} {g : Geo σs σl}

/-- **An edit of the input** returns an interval next to the piece. -/
theorem shift_close {H : ℤ} (h1 : |v.lo| ≤ H) (h2 : |q.b| ≤ H) (up : Bool) (c d : ℤ) : Close (H + 1) (shift K q I s g v up c d).val.2 := by
  have h0 := (abs_nonneg _).trans h1
  by_cases h : c ≤ d
  · simp only [shift, h, ite_true, val_bind, val_pure, gains, both]
    have key : ∀ p p' : ℤ → Steps Bool, Close (H + 1) ((DynLIS.CubeBlock.K3.first v.lo q.b p).val, (DynLIS.CubeBlock.K3.last v.lo q.b p').val) := fun p p' => by
      have a := first_near p v.lo q.b; have b := last_near p' v.lo q.b
      simp only [Close, abs_le] at *; omega
    exact key _ _
  · simp only [shift, h, ite_false, val_pure]; exact close_none (by omega)

theorem repairAll_close (hS : Small K q I s W M₀ X) (hS' : Near X s) (hv : v.After W M₀ X k) (hs : v.Sites X) (t : Ticket σs σl) : ∀ (xs : List (Entry × TermEdit)),
    (∀ x ∈ xs, x.1.term.Near X ∧ x.1.term.In X) → ∀ (T : Table TermName), ∀ y ∈ (repairAll K q I s t v xs T).val.2, Close (cap W M₀ X + 5 * k + 2) y.2
  | [], _, T, y, h => by simp [repairAll] at h
  | x :: xs, he, T, y, h => by
    have ih := fun T => repairAll_close hS hS' hv hs t xs (fun x h => he x (List.mem_cons_of_mem _ h)) T
    simp only [repairAll, val_bind] at h
    split at h
    · rename_i V G' h1 h2
      obtain ⟨e1, e2⟩ := he x List.mem_cons_self
      obtain ⟨h3, h4⟩ := termOf_size hS e1 hv V h1
      simp only [val_bind, val_pure, List.mem_cons] at h
      rcases h with rfl | h
      · exact repair_close hS.wt h4 e1 _ _ h3 (termOf_sites hS' e2 hs V h1) _ _
      · exact ih _ y h
    · exact ih _ y h

theorem seekS_range (test : ℤ → Steps (Bool × ℤ)) (f : ℤ) (n : ℕ) : ∀ (a c : ℤ), (c - a).toNat ≤ n → ∀ m, (seekS test f a c).val = some m → a ≤ m ∧ m < c := by
  induction n with
  | zero =>
    intro a c hn m h
    rw [seekS] at h
    simp [show ¬ a < c by omega] at h
  | succ n ih =>
    intro a c hn m h
    rw [seekS] at h
    by_cases hac : a < c
    · simp only [hac, dite_true, val_bind, val_ite, val_pure] at h
      split_ifs at h
      · simp only [Option.some.injEq] at h; omega
      · have := ih _ _ (by omega) m h; omega
      · have := ih _ _ (by omega) m h; omega
    · simp [hac] at h

theorem unite_close {b : ℤ} (hb : 0 ≤ b) : ∀ (l : List (Entry × (ℤ × ℤ))), (∀ y ∈ l, Close b y.2) → Close (b + 1) (unite K q I s g v l).val
  | [], _ => close_none (by omega)
  | x :: xs, h => by
    have ih := unite_close hb xs fun y h' => h y (List.mem_cons_of_mem _ h')
    obtain ⟨x1, x2⟩ := h x List.mem_cons_self
    simp only [unite, val_bind]
    split
    · exact ih
    · rename_i m hm
      have r := seekS_range _ _ _ _ _ le_rfl m hm
      simp only [val_bind, val_pure, around]
      have key : ∀ p : ℤ → Steps Bool, Close (b + 1) ((DynLIS.CubeBlock.K3.first x.2.1 m p).val, (DynLIS.CubeBlock.K3.last m x.2.2 p).val) := fun p => by
        have a := first_near p x.2.1 m; have b := last_near p m x.2.2
        simp only [Close, abs_le] at *; omega
      split_ifs
      · exact ⟨abs_min_le_max_abs_abs.trans (max_le ih.1 (key _).1), abs_max_le_max_abs_abs.trans (max_le ih.2 (key _).2)⟩
      · exact key _

/-- **A ticket** for a name after `k` events, whatever its masks are. -/
theorem apply_close (hS : Small K q I s W M₀ X) (hS' : Near X s) (hM : 0 ≤ M₀) (hv : v.After W M₀ X k) (hs : v.Sites X) (t : Ticket σs σl)
    (ht : ∀ x ∈ t.ts, x.1.term.Near X ∧ x.1.term.In X) : Close (cap W M₀ X + 5 * k + 3) (apply K q I s t v).val.2 := by
  have one := cap_pos (k := k) hS.wt hM hS'.pos
  have r := repairAll_close hS hS' hv hs t _ ht v.t
  simp only [apply, val_bind, val_ite, val_pure]
  have e : cap W M₀ X + 5 * k + 3 = cap W M₀ X + 5 * k + 2 + 1 := by ring
  rw [e]
  split_ifs <;> exact unite_close (by omega) _ r

end RangeLIS.BelowHalf.Piece
