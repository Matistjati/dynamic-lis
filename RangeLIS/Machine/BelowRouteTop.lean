import RangeLIS.Machine.BelowRoute

/-!
# The conditions of an assignment, 4: one phase at a high and at a low term, for ANY kit

* `high_push_safe`: a high term has layers, each with two families and the inner families of the main pieces (`Duo`); each gets the point, and pieces of age `T` are installed anew.
* `low_push_safe`: a low term has two families and a log; when the log is full there is a capture (`capture_safe`): new installations and one strand for each level of `q` (`sweep_safe`).

As in `BelowRoute.lean`, the kit is only assumed to be `Ready`. The states are those of the size theorems (`HighK`, `LowK`), with the ages of the pieces.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Route WaveLIS
open BlocksSafe (Far far_pos far_top)
open BelowStart (wd_fit)

variable {σ : Setting} {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {H b : ℤ} {r₀ m M k t : ℕ}
  {rd : ρ → ℤ → Prop} {fix : ρ → Wave → Prop} {build : Route.Frame → List (ℤ × ρ) → List Point → Prop} {edit : γ → Point → Bool → Prop} {apply : τ → ν → Prop} {shift : γ → ν → Wave → Prop}
  {raw : γ → ℤ → ℤ → Prop}

/-- A point of the grid, as it is and turned. -/
structure Seen (H X Y : ℤ) (z : Point) : Prop where
  here : |z.1| ≤ H ∧ |z.2| ≤ H
  back : |(turnP X Y z).1| ≤ H ∧ |(turnP X Y z).2| ≤ H

theorem turnP_safe {X Y : ℤ} {z : Point} (S : Span σ H b m) (hX : |X| ≤ H) (hY : |Y| ≤ H) (h : |z.1| ≤ H ∧ |z.2| ≤ H) : C.RangeLIS.BelowHalf.turnP.Safe σ X Y z := by
  have := S.far; have := S.le; have := S.one; have := far_pos (σ := σ)
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at hX hY h1 h2
  exact ⟨wd_fit (by rw [abs_le]; omega), wd_fit (by rw [abs_le]; omega), wd_fit (by rw [abs_le]; omega), wd_fit (by rw [abs_le]; omega)⟩

theorem young_old {ss : List (Slab γ)} (ht : (t : ℤ) ≤ Far σ) (h : ∀ s ∈ ss, s.age < t) : Old σ ss := fun s hs => by have := h s hs; omega

/-- The change of `q` from that of the turned vector. -/
theorem turnsW_safe (S : Span σ H b m) {Y l c : ℤ} (hY : |Y| ≤ H) {es : List Wave} (h : ∀ e ∈ es, e.Near b) : C.RangeLIS.BelowHalf.Route.Low.turnsW.Safe σ Y l c es := by
  have f := S.far; have g := S.le; have o := S.one; have p := far_pos (σ := σ)
  rintro e xs rfl
  obtain ⟨a, d⟩ := h e List.mem_cons_self
  rw [abs_le] at a d hY
  exact ⟨wd_fit (by rw [abs_le]; omega), wd_fit (by rw [abs_le]; omega)⟩

section
variable (R : Ready σ K P N G T H b r₀ m M rd fix build edit apply shift)
include R

/-! ### High terms -/

theorem pushInner_safe (S : Span σ H b m) (hk : k + 1 ≤ m) (ht : (t : ℤ) ≤ Far σ) {z : Point} (h1 : |z.1| ≤ H) (h2 : |z.2| ≤ H) (up : Bool) (ss : List (Slab γ)) {Fs : List (Family ρ γ ν)}
    (h : ∀ F ∈ Fs, FamK P N G H r₀ k F ∧ ∀ s ∈ F.slabs, s.age < t) : C.RangeLIS.BelowHalf.Route.pushInner.Safe σ ρ γ τ ν K t z up ss Fs rd fix build edit apply shift raw := by
  refine ⟨fun t' z' _ _ Fs => t' = t ∧ z' = z ∧ ∀ F ∈ Fs, FamK P N G H r₀ k F ∧ ∀ s ∈ F.slabs, s.age < t, ⟨rfl, rfl, h⟩, ?_⟩
  rintro t' z' up ss Fs ⟨rfl, rfl, h⟩
  refine ⟨?_, ?_⟩
  · rintro x xs rfl F Fs rfl -
    exact ⟨rfl, rfl, fun F hF => h F (List.mem_cons_of_mem _ hF)⟩
  · rintro x xs rfl F Fs rfl -
    obtain ⟨a, c⟩ := h F List.mem_cons_self
    exact family_push_safe R S hk a (young_old ht c) _ h1 h2 up (by simp)

theorem pushInner_near (hk : k + 1 ≤ m) (t : ℕ) {z : Point} (h2 : |z.2| ≤ H) (up : Bool) : ∀ (ss : List (Slab γ)) (Fs : List (Family ρ γ ν)), (∀ F ∈ Fs, FamK P N G H r₀ k F) →
    ∀ e ∈ (pushInner K t z up ss Fs).val.2, e.Near b
  | [], Fs, _, e, he => by simp [pushInner] at he
  | s :: ss, [], _, e, he => by simp [pushInner] at he
  | s :: ss, F :: Fs, h, e, he => by
    simp only [pushInner, val_bind, val_ite] at he
    split_ifs at he
    · exact pushInner_near hk t h2 up ss Fs (fun F hF => h F (List.mem_cons_of_mem _ hF)) e he
    · exact push_waves (R.waves ((Nat.le_of_succ_le hk).trans R.le)) R.meter (h F List.mem_cons_self) t h2 up (by simp) e he

theorem duo_push_safe (S : Span σ H b m) (hk : k + 1 ≤ m) (ht : (t : ℤ) ≤ Far σ) {D : Duo ρ γ ν} (h : DuoK P N G H r₀ k t D) {z : Point} (h1 : |z.1| ≤ H) (h2 : |z.2| ≤ H) (up : Bool) :
    C.RangeLIS.BelowHalf.Route.Duo.push.Safe σ ρ γ τ ν K t D z up rd fix build edit apply shift raw := by
  refine ⟨pushInner_safe R S hk ht h1 h2 up _ fun F hF => ⟨h.inner F hF, h.young.2 F hF⟩, ?_⟩
  rintro x rfl
  exact family_push_safe R S hk h.main (young_old ht h.young.1) t h1 h2 up (pushInner_near R hk t h2 up _ _ h.inner)

/-- **One phase at a high term.** -/
theorem high_push_safe (S : Span σ H b m) (hk : k + 1 ≤ m) (ht : (t : ℤ) ≤ Far σ) {X Y : ℤ} (hX : |X| ≤ H) (hY : |Y| ≤ H) {A : High ρ γ ν} (h : HighK P N G H r₀ k t X Y A) {z : Point} (hz : Seen H X Y z)
    (up : Bool) : C.RangeLIS.BelowHalf.Route.High.push.Safe σ ρ γ τ ν K t A z up rd fix build edit apply shift raw := by
  refine ⟨fun Ls => ∀ L ∈ Ls, DuoK P N G H r₀ k t L.fwd ∧ DuoK P N G H r₀ k t L.rot, h.layers, ?_⟩
  rintro Ls h'
  refine ⟨?_, ?_⟩
  · rintro L xs rfl
    obtain ⟨a, c⟩ := h' L List.mem_cons_self
    rw [h.X, h.Y]
    exact ⟨duo_push_safe R S hk ht a hz.here.1 hz.here.2 up, turnP_safe S hX hY hz.here, duo_push_safe R S hk ht c hz.back.1 hz.back.2 up⟩
  · rintro L xs rfl
    exact fun L hL => h' L (List.mem_cons_of_mem _ hL)

/-! ### Low terms -/

/-- **One strand for each level** of `q` on `l … c`. -/
theorem sweep_safe (S : Span σ H b m) {q : ℤ → Steps ℤ} {D : ℤ → Prop} {l c : ℤ} (hl : |l| ≤ H) (hc : |c| ≤ H) (hD : ∀ i, |i| ≤ H → D i) {j : ℕ} (hj : k + j ≤ M) {s : Strand ρ γ ν} (hs : StrandK P N G H k s) :
    C.RangeLIS.BelowHalf.Route.sweep.Safe σ ρ γ τ ν K q l c j s rd fix build edit apply shift raw D := by
  have f := S.far; have g := S.le; have o := S.one; have p := far_pos (σ := σ); have ft := far_top σ
  refine ⟨fun l' c' j s => l' = l ∧ c' = c ∧ ∃ k, k + j ≤ M ∧ StrandK P N G H k s, ⟨rfl, rfl, k, hj, hs⟩, ?_⟩
  rintro l' c' j s ⟨rfl, rfl, k, hj, hs⟩
  rw [abs_le] at hl hc
  have near : ∀ i : ℕ, Wave.Near b ⟨false, l', (DynLIS.CubeBlock.K3.first l' c' fun t => do let v ← q t; pure (decide (v ≤ (i : ℤ)))).val - 1⟩ := fun i => by
    have := DynLIS.CubeBlock.K3.first_near (fun t => do let v ← q t; pure (decide (v ≤ (i : ℤ)))) l' c'
    unfold Wave.Near; dsimp only; rw [abs_le, abs_le]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x rfl
    exact BlocksSafe.first_safe (B := H) (by omega) (by rw [abs_le]; exact hl) (by rw [abs_le]; exact hc) fun i h1 h2 => hD i (by rw [abs_le]; omega)
  · rintro x rfl i rfl
    have := (near x).2
    exact wd_fit (this.trans (by omega))
  · rintro x rfl i rfl
    exact wave_safe R (by omega) (near x) hs
  · rintro x rfl i rfl r rfl
    exact ⟨rfl, rfl, k + 1, by omega, wave_count R.meter _ _ _ hs⟩

/-- **What a phase needs of a low term**: the numbers (`LowK`), the coordinates, the clocks. -/
structure LowAt (σ : Setting) (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (T : ℕ → τ → Prop) (H : ℤ) (r₀ Y m k : ℕ) (L : Low ρ γ τ ν) : Prop where
  runs : LowK P N G T H r₀ Y m k L
  X : |L.X| ≤ H
  Y : |L.Y| ≤ H
  l : |L.l| ≤ H
  c : |L.c| ≤ H
  count : L.count + 1 ≤ m
  old : Old σ L.fwd.slabs ∧ Old σ L.rot.slabs

/-- **A capture.** `Y`: no reading of a vector is larger (`vec_top`). -/
theorem capture_safe (S : Span σ H b m) (hk : k ≤ m) {Y : ℕ} (hY : ∀ {r} i, P m r → (K.rd r i).val ≤ Y) (hM : m + Y ≤ M) {d : ℕ} (hd : (d : ℤ) ≤ Far σ) {L : Low ρ γ τ ν} (h : LowK P N G T H r₀ Y m k L)
    (h1 : |L.Y| ≤ H) (h2 : |L.l| ≤ H) (h3 : |L.c| ≤ H) : C.RangeLIS.BelowHalf.Route.Low.capture.Safe σ ρ γ τ ν K d L rd fix build edit apply shift raw := by
  have f := S.far; have g := S.le; have o := S.one; have p := far_pos (σ := σ)
  rw [abs_le] at h1 h2
  have back : ∀ i, |i| ≤ H → |L.Y - i| ≤ 2 * H := fun i hi => by rw [abs_le] at hi ⊢; omega
  refine ⟨wd_fit (by push_cast; rw [abs_le]; omega), family_refresh_safe R S hk h.fwd _, ?_, ?_, ?_⟩
  · rintro x rfl x₁ xs - y ys -
    exact wd_fit (by rw [abs_le]; omega)
  · rintro x rfl x₁ xs - y ys e
    exact R.read (hk.trans R.le) (h.rot.lines y (by rw [e]; exact List.mem_cons_self)).1.2 ((back _ (by rw [abs_le]; exact h2)).trans (by omega))
  · rintro x rfl x₁ xs e y ys e' v rfl
    have hy := (h.rot.lines y (by rw [e']; exact List.mem_cons_self)).1.2
    have hx := (renewal_count R.meter h.fwd hk ((d + 1) / 2)).lines x₁ (by rw [e]; exact List.mem_cons_self)
    have top := hY (L.Y - L.l) (R.meter.moreP hk hy)
    exact sweep_safe R S (by rw [abs_le]; exact h2) h3 (fun i hi => ⟨wd_fit ((back i hi).trans (by omega)), R.read (hk.trans R.le) hy ((back i hi).trans (by omega))⟩) (by omega) hx.1

/-- **One phase at a low term**, with the capture when the log is full. -/
theorem low_push_safe (S : Span σ H b m) (hk : k + 1 ≤ m) {Y : ℕ} (hY : ∀ {r} i, P m r → (K.rd r i).val ≤ Y) (hM : m + Y ≤ M) {d : ℕ} (hd : (d : ℤ) ≤ Far σ) (D : ℕ) {L : Low ρ γ τ ν}
    (h : LowAt σ P N G T H r₀ Y m k L) {z : Point} (hz : Seen H L.X L.Y z) (up : Bool) : C.RangeLIS.BelowHalf.Route.Low.push.Safe σ ρ γ τ ν K d D L z up rd fix build edit apply shift raw := by
  have f := S.count; have p := far_pos (σ := σ); have hc := h.count
  have more : ∀ {F : Family ρ γ ν}, FamK P N G H r₀ k F → FamK P N G H r₀ (k + 1) F := fun h => h.more R.meter (Nat.le_succ k)
  have fits : σ.fits ((L.count + 1 : ℕ) : ℤ) = true := wd_fit (by push_cast; rw [abs_le]; omega)
  have ed := family_edit_safe (raw := raw) R S hk h.runs.fwd h.old.1 hz.here.1 hz.here.2 up (es := []) (by simp)
  obtain ⟨e1, e2⟩ := edit_count R.meter h.runs.fwd hz.here.2 up []
  have log := fun E hE => And.imp (R.meter.moreG (Nat.le_succ k)) (R.meter.moreT (Nat.le_succ k)) (h.runs.log E hE)
  -- the state before a capture
  have cap : ∀ (B : Family ρ γ ν) (w : Wave) (e : γ × τ), FamK P N G H r₀ (k + 1) B → (L.fwd.edit K z up []).val.2.1 = some e →
      C.RangeLIS.BelowHalf.Route.Low.capture.Safe σ ρ γ τ ν K d
        { Y := L.Y, X := L.X, l := L.l, c := L.c, fwd := (L.fwd.edit K z up []).val.1, rot := B, saved := L.saved, q₀ := L.q₀, log := ⟨w, z.1, e.1, e.2⟩ :: L.log, count := L.count + 1 }
        rd fix build edit apply shift raw := fun B w e hB he =>
    capture_safe R S hk hY hM hd ⟨e1, hB, h.runs.q₀, h.runs.saved, fun E hE => by
      rcases List.mem_cons.1 hE with rfl | hE
      · exact e2 e he
      · exact log E hE, by simp only [List.length_cons]; have := h.runs.len; omega⟩ h.Y h.l h.c
  have w := push_waves (R.waves ((Nat.le_of_succ_le hk).trans R.le)) R.meter h.runs.rot d hz.back.2 up (es := []) (by simp)
  have hr := push_count R.meter h.runs.rot hk d hz.back.2 up []
  refine ⟨fun _ => turnP_safe S h.X h.Y hz.here, fun _ => family_push_safe R S hk h.runs.rot h.old.2 d hz.back.1 hz.back.2 up (by simp), fun _ => ed, ?_, fun _ _ _ _ _ => fits, fun _ _ _ _ _ => fits, ?_,
    fun _ => ed, ?_, fun _ _ _ _ _ => fits, fun _ _ _ _ _ => fits, ?_⟩
  · rintro - x rfl y rfl e -
    exact turnsW_safe S h.Y w
  · rintro - x rfl y rfl e he w' rfl L' rfl -
    exact cap _ _ e hr he
  · rintro - x rfl y rfl e -
    exact turnsW_safe S h.Y (fun _ q => by simp at q)
  · rintro - x rfl y rfl e he w' rfl L' rfl -
    exact cap _ _ e (more h.runs.rot) he

end

end RangeLIS.Machine.BelowSafe
