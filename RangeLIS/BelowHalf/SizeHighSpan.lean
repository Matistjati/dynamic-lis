module

public import RangeLIS.BelowHalf.SizeIndex

/-!
# The length of the reports of a leg index

The masks of a ticket contain numbers of marks. They are places in the list that `legsAt` reports, so the length of this list bounds them. It is at most the number of the marks at the installation,
for any state and any point, right or wrong: **`leg_build_few`**, **`leg_event_few`**, with `Few m s` for the state `s`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open CubeOuter RangeLIS RangeLIS.Steps WaveLIS

namespace K7

theorem eachS_length (X Y : ℤ) (pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)) (q : ℤ → Steps ℤ) (look : ℤ → Steps Guide) : ∀ (ps : List Point) (i : ℕ), (eachS X Y pr q look i ps).val.length = ps.length
  | [], i => rfl
  | p :: ps, i => by simp only [eachS, val_bind, val_pure, List.length_cons, eachS_length X Y pr q look ps]

theorem editS_length (n : ℕ) (X Y : ℤ) (pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)) (src : List Point) (q : ℤ → Steps ℤ) (mv : List (ℤ × ℤ × ℤ)) : (editS n X Y pr src q mv).val.length = src.length := by
  simp only [editS, val_bind, eachS_length]

end K7

namespace K8

variable {γ τ σ δ : Type} (A : Parts γ τ σ δ) (E : Env γ)

/-- The wave program returns one span for each source. -/
def Parts.Even (A : Parts γ τ σ δ) : Prop := ∀ n X Y pr src q mv, (A.wave.edit n X Y pr src q mv).val.length = src.length

theorem passes_length (g : Stage τ σ δ) : ∀ (ps : List Point) (i : ℕ) (o : List Span), (passesS A E g i ps o).val.length ≤ ps.length
  | [], i, o => by simp [passesS]
  | p :: ps, i, [] => by simp [passesS]
  | p :: ps, i, none :: o => by
    have := passes_length g ps (i + 1) o
    simp only [passesS, val_bind, val_pure, List.length_cons]; omega
  | p :: ps, i, some I :: o => by
    have := passes_length g ps (i + 1) o
    simp only [passesS, val_bind, val_pure, List.length_cons]; omega

theorem cross_length (up : Bool) (g : Stage τ σ δ) (o : List Span) : (crossS A E up g o).val.2.length ≤ E.src.length := by
  simp only [crossS, val_bind, val_ite, val_pure]
  split_ifs <;> exact passes_length ..

theorem carry_length (up : Bool) : ∀ (gs : List (Stage τ σ δ)) (o : List Span), o.length ≤ E.src.length → (carryS A E up gs o).val.2.length ≤ E.src.length
  | [], o, h => h
  | g :: gs, o, _ => by
    simp only [carryS, val_bind, val_pure]
    exact carry_length up gs _ (cross_length A E up g o)

variable {A} (hA : A.Even)
include hA

theorem strip_length (up : Bool) (z : Point) (g : Stage τ σ δ) : (editS A E up z g).val.2.length = E.src.length := by
  simp only [editS, val_bind, val_ite]
  split_ifs <;> simp only [val_bind, val_pure, val_mapL, List.length_map, hA _ _ _ _ _ _ _]

theorem enter_length (up : Bool) (z : Point) : ∀ gs : List (Stage τ σ δ), (enterS A E up z gs).val.2.length ≤ E.src.length
  | [] => by simp [enterS]
  | g :: gs => by
    simp only [enterS, val_bind, val_ite]
    split_ifs
    · exact enter_length up z gs
    · exact carry_length A E up gs _ (strip_length E hA up z g).le

omit hA in
theorem sweep_length (k : ℕ) : ∀ (ps : List Point) (mv : List (ℤ × ℤ × ℤ)) (o : Span), ps.length + mv.length ≤ k → (sweepS ps mv o).val.length = ps.length := by
  induction k with
  | zero =>
    intro ps mv o h
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [sweepS]; rfl
  | succ k ih =>
    intro ps mv o h
    match ps, mv with
    | [], mv => rw [sweepS]; rfl
    | p :: ps, [] =>
      rw [sweepS]
      simp only [val_bind, val_pure, List.length_cons]
      rw [ih ps [] o (by simp only [List.length_cons, List.length_nil] at h ⊢; omega)]
    | p :: ps, m :: mv =>
      rw [sweepS]
      simp only [val_bind, val_ite, val_pure]
      simp only [List.length_cons] at h
      split_ifs
      · exact ih (p :: ps) mv _ (by simp only [List.length_cons]; omega)
      · rw [List.length_cons, ih ps (m :: mv) o (by simp only [List.length_cons]; omega), List.length_cons]

omit hA in
theorem head_length (up : Bool) (z : Point) (s : τ) : (headS A E up z s).val.2.length = E.src.length := by
  simp only [headS, val_bind, val_pure]; exact sweep_length _ _ _ _ le_rfl

/-- **One change**: the sources stay, and there is at most one span for each source. -/
theorem toggle_length (L : Leg γ τ σ δ) (z : Point) : (toggleS A L z).val.1.env = L.env ∧ (toggleS A L z).val.2.length ≤ L.env.src.length := by
  simp only [toggleS, val_bind, val_pure, val_mapL, List.length_map]
  refine ⟨trivial, ?_⟩
  simp only [stripsS, val_bind, val_ite]
  split_ifs
  · exact enter_length _ hA _ _ _
  · exact carry_length A _ _ _ _ (head_length _ _ _ _).le

end K8

namespace K9

theorem bands_length (F : Frame) (a : Array Point) : ∀ (os : List Span) (t : ℕ) (acc : List (Option Band × Option Jump)), (bandsS F a os t acc).val.length = os.length + acc.length
  | [], t, acc => by simp [bandsS]
  | o :: os, t, acc => by simp only [bandsS, val_bind, bands_length F a os, List.length_cons]; omega

theorem parts_even : K8.Parts.Even (⟨domOps, snapOps, K5.selOps mapOps, stripOps domOps, waveOps⟩ : K8.Parts _ _ _ _) := fun n X Y pr src q mv => K7.editS_length n X Y pr src q mv

/-- Both halves of the index have at most `m` marks. -/
def Few {γ τ σ δ : Type} (m : ℕ) (s : Face (K8.Leg γ τ σ δ)) : Prop := s.up.env.src.length ≤ m ∧ s.dn.env.src.length ≤ m

/-- **A new index.** -/
theorem leg_build_few {T n m : ℕ} {l r : ℤ} (W : Win) (Z : List Point) {ps : List Point} (h : ps.length ≤ m) : Few m ((legsAt T n l r).build W Z ps).val := by
  have b := back_length (frame n l r) ps []
  constructor
  · change ((mapL (frame n l r).pivot ps).val).length ≤ m
    rw [val_mapL, List.length_map]; exact h
  · change (backS (frame n l r) ps []).val.length ≤ m
    rw [b, List.length_nil]; exact h

/-- **One change**, at any point. -/
theorem leg_event_few {T n m : ℕ} {l r : ℤ} {s : Face (K8.Leg _ _ _ _)} (h : Few m s) (z : Point) (up : Bool) :
    Few m ((legsAt T n l r).event s z up).val.2.1 ∧ ((legsAt T n l r).event s z up).val.2.2.length ≤ m := by
  change Few m (legEventS sideOps (frame n l r) s z).val.2.1 ∧ (legEventS sideOps (frame n l r) s z).val.2.2.length ≤ m
  simp only [legEventS, val_bind, val_ite]
  split_ifs
  · obtain ⟨a, b⟩ := K8.toggle_length parts_even s.up ((frame n l r).point z)
    simp only [val_bind, val_pure, val_mapL, List.length_map]
    refine ⟨⟨?_, h.2⟩, b.trans h.1⟩
    change (K8.toggleS _ s.up ((frame n l r).point z)).val.1.env.src.length ≤ m
    rw [a]; exact h.1
  · obtain ⟨a, b⟩ := K8.toggle_length parts_even s.dn ((frame n l r).turn ((frame n l r).point z))
    simp only [val_bind, val_pure, bands_length, List.length_nil, Nat.add_zero]
    refine ⟨⟨h.1, ?_⟩, b.trans h.2⟩
    change (K8.toggleS _ s.dn ((frame n l r).turn ((frame n l r).point z))).val.1.env.src.length ≤ m
    rw [a]; exact h.2

end K9

end DynLIS.CubeBlock
