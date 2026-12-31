import RangeLIS.Machine.BelowReady
import RangeLIS.Machine.BelowStartStores

/-!
# The conditions of an assignment, 3: one phase at a family of routes, for ANY kit

If a kit is `Ready` (`BelowReady.lean`), then the conditions of the programs that change a family of routes hold: a wave through a strand, a ticket at a strand (`wave_safe`, `editAt_safe`, from `BelowAskKit.lean`), the pieces and the lines of a family
(`editSlabs_safe`, `editLines_safe`, `family_edit_safe`), new installations (`refresh_safe`), and a whole phase (`family_push_safe`).

`Span σ H b m`: heights and columns up to `H`, ends of waves up to `b`, `m` phases have room. The ages of the pieces are asked for apart (`Old`), because `FamK` does not bound them.
The numbers in the state come from the size theorems (`FamK`, `SizeRoute.lean`), for every tape. That the kit of the program is `Ready` is not said here.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Route WaveLIS
open BlocksSafe (Far far_pos far_top)
open BelowStart (wd_fit TabOk shelf_put shelf_fill shelf_list)

/-- **Room for the numbers of a route.** -/
structure Span (σ : Setting) (H b : ℤ) (m : ℕ) : Prop where
  one : 1 ≤ H
  le : H + 2 ≤ b
  far : 2 ^ 20 * b ≤ Far σ
  count : (m : ℤ) + 1 ≤ Far σ

variable {σ : Setting} {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {H b : ℤ} {r₀ m M k : ℕ}
  {rd : ρ → ℤ → Prop} {fix : ρ → Wave → Prop} {build : Route.Frame → List (ℤ × ρ) → List Point → Prop} {edit : γ → Point → Bool → Prop} {apply : τ → ν → Prop} {shift : γ → ν → Wave → Prop}
  {raw : γ → ℤ → ℤ → Prop}

/-- The ages of the pieces of a list fit. -/
def Old (σ : Setting) (ss : List (Slab γ)) : Prop := ∀ s ∈ ss, (s.age : ℤ) ≤ Far σ

theorem shelf_tab (S : Span σ H b m) {x y : ℤ} {Q : Shelf} (h : Fair H x y Q) (h1 : -H ≤ x) (h2 : x ≤ y) (h3 : y ≤ H) : TabOk σ Q := by
  have := S.far; have := S.le; have := S.one; have := far_pos (σ := σ)
  obtain ⟨e1, e2, -⟩ := h
  unfold TabOk BelowStart.Wd
  rw [e1, e2, abs_le, abs_le]; omega

section
variable (R : Ready σ K P N G T H b r₀ m M rd fix build edit apply shift)
include R

/-! ### Strands -/

/-- **A wave through a strand.** -/
theorem wave_safe (hk : k ≤ M) {e : Wave} (he : e.Near b) {cs : List (Route.Cell ρ γ ν)} {o : ρ} (h : StrandK P N G H k ⟨cs, o⟩) :
    C.RangeLIS.BelowHalf.Route.wave.Safe σ ρ γ τ ν K e cs o rd fix build edit apply shift raw := by
  obtain ⟨_, A⟩ := R.kit
  exact Below.Ask.wave_safe A hk he h

/-- **A ticket at a strand**, and the wave after it. -/
theorem editAt_safe (hk : k ≤ M) (x : ℤ) (g : γ) {t : τ} (ht : T k t) {cs : List (Route.Cell ρ γ ν)} {o : ρ} (h : StrandK P N G H k ⟨cs, o⟩) :
    C.RangeLIS.BelowHalf.Route.editAt.Safe σ ρ γ τ ν K x g t cs o rd fix build edit apply shift raw := by
  obtain ⟨_, A⟩ := R.kit
  exact Below.Ask.editAt_safe A hk hk x g ht h

/-! ### A family -/

/-- The piece of the point. -/
theorem editSlabs_safe (S : Span σ H b m) (hk : k < m) {z : Point} (h1 : |z.1| ≤ H) (h2 : |z.2| ≤ H) (up : Bool) {ss : List (Slab γ)} (h : ∀ s ∈ ss, SlabK (G k) H s) (ha : Old σ ss) :
    C.RangeLIS.BelowHalf.Route.editSlabs.Safe σ ρ γ τ ν K z up ss rd fix build edit apply shift raw := by
  refine ⟨fun z' _ ss => z' = z ∧ (∀ s ∈ ss, SlabK (G k) H s) ∧ Old σ ss, ⟨rfl, h, ha⟩, ?_⟩
  rintro z' up ss ⟨rfl, h, ha⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x xs rfl -
    exact ⟨rfl, fun s hs => h s (List.mem_cons_of_mem _ hs), fun s hs => ha s (List.mem_cons_of_mem _ hs)⟩
  · rintro x xs rfl -
    exact R.edit up hk (h x List.mem_cons_self).1 h1 h2
  · rintro x xs rfl -
    obtain ⟨-, a, c, d, f⟩ := h x List.mem_cons_self
    exact shelf_put (shelf_tab S f a c d) z' up
  · rintro x xs rfl -
    have := ha x List.mem_cons_self; have := far_pos (σ := σ)
    exact wd_fit (by push_cast; rw [abs_le]; omega)

/-- The lines of a family. -/
theorem editLines_safe (hk : k ≤ M) (x c d : ℤ) (g : γ) {t : τ} (ht : T k t) {es : List Wave} (he : ∀ e ∈ es, e.Near b) {Ls : List (Line ρ γ ν)} (h : ∀ L ∈ Ls, LineK P N G H k L) :
    C.RangeLIS.BelowHalf.Route.editLines.Safe σ ρ γ τ ν K x c d g t es Ls rd fix build edit apply shift raw := by
  have A := R.waves hk
  refine ⟨fun _ _ _ _ t es Ls => T k t ∧ (∀ e ∈ es, e.Near b) ∧ ∀ L ∈ Ls, LineK P N G H k L, ⟨ht, he, h⟩, ?_⟩
  rintro x c d g t es Ls ⟨ht, he, h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro y xs rfl -
    exact ⟨ht, he, fun L hL => h L (List.mem_cons_of_mem _ hL)⟩
  · rintro y xs rfl -
    exact editAt_safe R hk x g ht (h y List.mem_cons_self).1
  · rintro y xs rfl - -
    exact ⟨ht, (headW_near A he).2, fun L hL => h L (List.mem_cons_of_mem _ hL)⟩
  · rintro y xs rfl - -
    exact wave_safe R hk (headW_near A he).1 (h y List.mem_cons_self).1
  · rintro y xs rfl - -
    exact ⟨ht, he, fun L hL => h L (List.mem_cons_of_mem _ hL)⟩

/-- **One point at a family.** -/
theorem family_edit_safe (S : Span σ H b m) (hk : k + 1 ≤ m) {F : Family ρ γ ν} (h : FamK P N G H r₀ k F) (ha : Old σ F.slabs) {z : Point} (h1 : |z.1| ≤ H) (h2 : |z.2| ≤ H) (up : Bool) {es : List Wave}
    (he : ∀ e ∈ es, e.Near b) : C.RangeLIS.BelowHalf.Route.Family.edit.Safe σ ρ γ τ ν K F z up es rd fix build edit apply shift raw := by
  refine ⟨editSlabs_safe R S hk h1 h2 up h.slabs ha, ?_⟩
  rintro x rfl e q
  have w := ((editSlabs_count R.meter h2 up F.slabs h.slabs).2 e q).2
  exact editLines_safe R (hk.trans R.le) z.1 e.1.1 e.1.2 e.2.1 w he fun L hL => ⟨(h.lines L hL).1.more R.meter (Nat.le_succ k), (h.lines L hL).2⟩

/-- **New installations** where they are due. -/
theorem refresh_safe (S : Span σ H b m) (hk : k ≤ m) {lo hi : ℤ} (h1 : |lo| ≤ H) (h2 : |hi| ≤ H) (d : ℕ) {ss : List (Slab γ)} {Ls : List (Line ρ γ ν)} (h : ∀ s ∈ ss, SlabK (G k) H s) (hl : Ls.length ≤ r₀)
    (hL : ∀ L ∈ Ls, LineK P N G H k L) : C.RangeLIS.BelowHalf.Route.refresh.Safe σ ρ γ τ ν K lo hi d ss Ls rd fix build edit apply shift raw := by
  refine ⟨fun lo hi _ ss Ls => |lo| ≤ H ∧ |hi| ≤ H ∧ (∀ s ∈ ss, SlabK (G k) H s) ∧ Ls.length ≤ r₀ ∧ ∀ L ∈ Ls, LineK P N G H k L, ⟨h1, h2, h, hl, hL⟩, ?_⟩
  rintro lo hi d ss Ls ⟨h1, h2, h, hl, hL⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x xs rfl
    exact ⟨h1, h2, fun s hs => h s (List.mem_cons_of_mem _ hs), hl, hL⟩
  · rintro x xs rfl -
    obtain ⟨-, a, c, e, f⟩ := h x List.mem_cons_self
    exact shelf_list (shelf_tab S f a c e)
  · rintro x xs rfl r rfl - Z rfl is rfl
    obtain ⟨-, a, c, e, f⟩ := h x List.mem_cons_self
    obtain ⟨-, rl, r2⟩ := refresh_count R.meter hk h1 h2 d xs Ls (fun s hs => h s (List.mem_cons_of_mem _ hs)) hl hL
    obtain ⟨i1, i2⟩ := inputsAt_count x.a x.b _ r2
    exact R.build ⟨a, e, h1, h2, f.list c, c⟩ (i1.trans (rl.trans_le hl)) fun p hp => ⟨(i2 p hp).1, R.meter.moreP hk (i2 p hp).2⟩
  · rintro x xs rfl - Z rfl
    obtain ⟨-, a, c, e, f⟩ := h x List.mem_cons_self
    have := S.far; have := S.le; have := S.one; have := far_pos (σ := σ)
    exact shelf_fill (by unfold BelowStart.Wd; rw [abs_le]; omega) (by unfold BelowStart.Wd; rw [abs_le]; omega) (by unfold BelowStart.Wd; rw [abs_le]; omega) _

theorem family_refresh_safe (S : Span σ H b m) (hk : k ≤ m) {F : Family ρ γ ν} (h : FamK P N G H r₀ k F) (d : ℕ) :
    C.RangeLIS.BelowHalf.Route.Family.refresh.Safe σ ρ γ τ ν K d F rd fix build edit apply shift raw := refresh_safe R S hk h.lo h.hi d h.slabs h.num h.lines

/-- **One phase at a family.** -/
theorem family_push_safe (S : Span σ H b m) (hk : k + 1 ≤ m) {F : Family ρ γ ν} (h : FamK P N G H r₀ k F) (ha : Old σ F.slabs) (d : ℕ) {z : Point} (h1 : |z.1| ≤ H) (h2 : |z.2| ≤ H) (up : Bool)
    {es : List Wave} (he : ∀ e ∈ es, e.Near b) : C.RangeLIS.BelowHalf.Route.Family.push.Safe σ ρ γ τ ν K d F z up es rd fix build edit apply shift raw := by
  refine ⟨family_edit_safe R S hk h ha h1 h2 up he, ?_⟩
  rintro x rfl
  exact family_refresh_safe R S hk (edit_count R.meter h h2 up es).1 d

end

end RangeLIS.Machine.BelowSafe
