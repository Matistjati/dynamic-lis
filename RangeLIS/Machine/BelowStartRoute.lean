import RangeLIS.Machine.BelowRouteTop

/-!
# The birth of a route fits into words, for any kit

A route is cut into small pieces, with the vector of every source at every cut. The theorems hold for any kit `K` that keeps bounds (`Meter`, `BelowHalf/SizeRoute.lean`) and whose operation `build` is safe on such arguments (`Builds`; `Ready.build` in `BelowReady.lean`).
`md i p x`: the condition of the first vector `mk i p x`.

* `cutsOf_safe`: the cuts. `feeds_safe`, `ends_safe`: the vectors at one cut. `install_safe`, `family_safe`: a family. `inners_safe`, `duo_safe`: two levels.

Nothing here says what `md` or the kit is; that is in `BelowStartKit.lean` and `BelowStartTerm.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Route WaveLIS
open BlocksSafe (Far far_pos)
open BelowSafe (Span)

variable {σ : Setting} {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {H b : ℤ} {r₀ r₁ m : ℕ}
variable {rd : ρ → ℤ → Prop} {fix : ρ → Wave → Prop} {bd : Route.Frame → List (ℤ × ρ) → List Point → Prop} {edit : γ → Point → Bool → Prop} {apply : τ → ν → Prop} {shift : γ → ν → Wave → Prop} {raw : γ → ℤ → ℤ → Prop}
variable {mk : ℕ → Point → ℤ → Steps ρ} {md : ℕ → Point → ℤ → Prop} {ps : List Point} {lo hi X : ℤ}

/-- The building of a piece is safe on the arguments of a route. -/
def Builds (P : ℕ → ρ → Prop) (H : ℤ) (r₀ m : ℕ) (bd : Route.Frame → List (ℤ × ρ) → List Point → Prop) : Prop :=
  ∀ {F : Route.Frame} {ins : List (ℤ × ρ)} {Z : List Point}, Fits H F Z → ins.length ≤ r₀ → (∀ p ∈ ins, |p.1| ≤ H ∧ P m p.2) → bd F ins Z

/-- The first vectors of the sources `ps`, with numbers below `r₁`, are safe. -/
def Firsts (md : ℕ → Point → ℤ → Prop) (H : ℤ) (r₁ : ℕ) (ps : List Point) : Prop := ∀ i p x, i < r₁ → p ∈ ps → |x| ≤ H → md i p x

/-! ### Cuts -/

theorem cutsOf_safe {d : ℤ} (hd : d ≤ Far σ) (hX : X ≤ Far σ) (cs : List ℤ) : C.RangeLIS.BelowHalf.Route.cutsOf.Safe σ d X 0 cs := by
  have p := far_pos (σ := σ)
  refine ⟨fun d' X' a _ => d' = d ∧ X' = X ∧ 0 ≤ a, ⟨rfl, rfl, le_rfl⟩, ?_⟩
  intro d' X' a cs h
  obtain ⟨rfl, rfl, h0⟩ := h
  have key : a < X' ∧ 0 < d' → 0 ≤ a / d' ∧ a / d' ≤ a ∧ 0 ≤ (a / d' + 1) * d' ∧ (a / d' + 1) * d' ≤ a + d' := fun ⟨h1, h2⟩ => by
    have q0 := Int.ediv_nonneg h0 h2.le
    have q1 := Int.ediv_mul_le a h2.ne'
    exact ⟨q0, Int.ediv_le_self _ h0, by positivity, by rw [add_mul]; omega⟩
  have f1 : a < X' ∧ 0 < d' → σ.fits (a / d' + 1) = true := fun h => wd_fit (by have := key h; rw [abs_le]; omega)
  have f2 : a < X' ∧ 0 < d' → σ.fits ((a / d' + 1) * d') = true := fun h => wd_fit (by have := key h; rw [abs_le]; omega)
  refine ⟨fun _ h => ⟨rfl, rfl, by have := key h; omega⟩, fun _ => f1, fun _ => f2, fun _ => f1, fun _ => f2, fun _ _ _ _ => ⟨rfl, rfl, h0⟩, fun _ _ _ _ => f1, fun _ _ _ _ => f2, ?_⟩
  rintro x xs - hx h _ rfl
  exact ⟨rfl, rfl, by have := key h; omega⟩

/-! ### Vectors at a cut -/

theorem feeds_safe (hr : (r₁ : ℤ) ≤ Far σ) {x : ℤ} (hx : |x| ≤ H) (h : Firsts md H r₁ ps) (hl : ps.length ≤ r₁) : C.RangeLIS.BelowHalf.Route.feeds.Safe σ ρ mk x 0 ps md := by
  have p := far_pos (σ := σ)
  refine ⟨fun x' i qs => |x'| ≤ H ∧ i + qs.length ≤ r₁ ∧ ∀ p ∈ qs, p ∈ ps, ⟨hx, by omega, fun _ h => h⟩, ?_⟩
  intro x i qs hh
  obtain ⟨h1, h2, h3⟩ := hh
  refine ⟨?_, ?_, ?_⟩ <;> rintro q xs rfl <;> rw [List.length_cons] at h2
  · exact ⟨h1, by omega, fun q hq => h3 q (List.mem_cons_of_mem _ hq)⟩
  · exact nat_fit (by omega)
  · exact fun _ => h _ _ _ (by omega) (h3 q List.mem_cons_self) h1

theorem ends_safe (hr : (r₁ : ℤ) ≤ Far σ) {x : ℤ} (hx : |x| ≤ H) (h : Firsts md H r₁ ps) (hl : ps.length ≤ r₁) : C.RangeLIS.BelowHalf.Route.ends.Safe σ ρ γ ν mk x 0 ps md := by
  have p := far_pos (σ := σ)
  refine ⟨fun x' i qs => |x'| ≤ H ∧ i + qs.length ≤ r₁ ∧ ∀ p ∈ qs, p ∈ ps, ⟨hx, by omega, fun _ h => h⟩, ?_⟩
  intro x i qs hh
  obtain ⟨h1, h2, h3⟩ := hh
  refine ⟨?_, ?_, ?_⟩ <;> rintro q xs rfl <;> rw [List.length_cons] at h2
  · exact h _ _ _ (by omega) (h3 q List.mem_cons_self) h1
  · exact ⟨h1, by omega, fun q hq => h3 q (List.mem_cons_of_mem _ hq)⟩
  · exact nat_fit (by omega)

/-! ### Families -/

/-- The points before and after the next cut. -/
theorem split_box {x c X : ℤ} {cs : List ℤ} {Z : List Point} (hx : |x| ≤ H) (hc : CutsIn H x (c :: cs)) (hZ : InBox H x X Z) :
    x < c ∧ c ≤ H ∧ |c| ≤ H ∧ CutsIn H c cs ∧ InBox H x c (upTo c Z).val.1 ∧ InBox H c X (upTo c Z).val.2 := by
  have xb : x < c := List.rel_of_pairwise_cons hc.1 List.mem_cons_self
  have bH : c ≤ H := hc.2 c List.mem_cons_self
  have u := (upTo_spec c (Z := Z) hZ.1).1
  refine ⟨xb, bH, by rw [abs_le] at *; omega, ⟨hc.1.of_cons, fun c h => hc.2 c (List.mem_cons_of_mem _ h)⟩, ?_, ?_⟩ <;> rw [u] <;> refine ⟨(hZ.sub List.filter_sublist).1, fun z hz => ?_⟩ <;> obtain ⟨h1, h2⟩ := List.mem_filter.1 hz
  · exact ⟨(hZ.2 z h1).1, by simpa using h2, (hZ.2 z h1).2.2⟩
  · exact ⟨(by simpa using h2 : c < z.1).le, (hZ.2 z h1).2⟩

/-- **The pieces of a family**, from any column on. -/
theorem install_safe (S : Span σ H b m) (B : Builds P H r₀ m bd) (Mt : Meter K P N G T H r₀ m) (h0 : Fresh P H r₁ ps mk) (hd : Firsts md H r₁ ps) (hr : ps.length ≤ r₁) (r1 : (r₁ : ℤ) ≤ Far σ) (hlo : |lo| ≤ H)
    (hhi : |hi| ≤ H) (hp : Heads H r₀ ps) {cuts : List ℤ} {x : ℤ} {Z : List Point} (hx : |x| ≤ H) (hc : CutsIn H x cuts) (hZ : InBox H x X Z) :
    C.RangeLIS.BelowHalf.Route.install.Safe σ ρ γ τ ν K mk lo hi ps x cuts Z rd fix bd edit apply shift raw md := by
  have p := far_pos (σ := σ); have f := S.far; have g := S.le
  refine ⟨fun lo' hi' ps' x cuts Z => (lo' = lo ∧ hi' = hi ∧ ps' = ps) ∧ |x| ≤ H ∧ CutsIn H x cuts ∧ InBox H x X Z, ⟨⟨rfl, rfl, rfl⟩, hx, hc, hZ⟩, ?_⟩
  intro lo' hi' ps' x cuts Z h
  obtain ⟨⟨rfl, rfl, rfl⟩, hx, hc, hZ⟩ := h
  refine ⟨fun _ => ends_safe r1 hx hd hr, ?_, fun _ _ _ => feeds_safe r1 hx hd hr, ?_, ?_⟩
  · rintro c cs rfl _ rfl
    obtain ⟨-, -, c1, c2, -, c4⟩ := split_box hx hc hZ
    exact ⟨⟨rfl, rfl, rfl⟩, c1, c2, c4⟩
  · rintro c cs rfl _ rfl _ rfl
    obtain ⟨xc, cH, -, -, c3, -⟩ := split_box hx hc hZ
    obtain ⟨fl, fe⟩ := feeds_count hx ps' 0 h0 (by omega) hp.2
    exact B ⟨(abs_le.1 hx).1, cH, hlo, hhi, c3, xc.le⟩ (fl.trans hp.1) fun q hq => ⟨(fe q hq).1, Mt.moreP (Nat.zero_le m) (fe q hq).2⟩
  · rintro c cs rfl _ rfl
    obtain ⟨-, -, c1, -, -, -⟩ := split_box hx hc hZ
    rw [abs_le] at c1 hx
    exact shelf_fill (Wd.of (by rw [abs_le]; omega)) (Wd.of (by rw [abs_le]; omega)) (Wd.of (by rw [abs_le]; omega)) _

/-- **A new family.** -/
theorem family_safe (S : Span σ H b m) (B : Builds P H r₀ m bd) (Mt : Meter K P N G T H r₀ m) (h0 : Fresh P H ps.length ps mk) (hd : Firsts md H ps.length ps) (r1 : (r₀ : ℤ) ≤ Far σ) (hlo : |lo| ≤ H)
    (hhi : |hi| ≤ H) (hp : Heads H r₀ ps) {cuts : List ℤ} {x : ℤ} {Z : List Point} (hx : |x| ≤ H) (hc : CutsIn H x cuts) (hZ : InBox H x X Z) :
    C.RangeLIS.BelowHalf.Route.Family.build.Safe σ ρ γ τ ν K mk lo hi x cuts ps Z rd fix bd edit apply shift raw md :=
  install_safe S B Mt h0 hd le_rfl (by have := hp.1; omega) hlo hhi hp hx hc hZ

/-! ### Two levels -/

theorem inners_safe (S : Span σ H b m) (B : Builds P H r₀ m bd) (Mt : Meter K P N G T H r₀ m) (h0 : Fresh P H ps.length ps mk) (hd : Firsts md H ps.length ps) (r1 : (r₀ : ℤ) ≤ Far σ) (hlo : |lo| ≤ H)
    (hhi : |hi| ≤ H) (hp : Heads H r₀ ps) {cuts : List ℤ} {a : ℤ} {k : ℕ} {qs Z : List Point} (ha : |a| ≤ H) (hc : CutsIn H a cuts) (hq : qs.Pairwise fun p q => p.1 < q.1) (hl : qs.length ≤ k) (hk : k ≤ ps.length)
    (hs : ∀ q ∈ qs, q ∈ ps) (hZ : InBox H a X Z) : C.RangeLIS.BelowHalf.Route.inners.Safe σ ρ γ τ ν K mk lo hi a cuts k qs Z rd fix bd edit apply shift raw md := by
  have p := far_pos (σ := σ)
  refine ⟨fun lo' hi' a cuts k qs Z => (lo' = lo ∧ hi' = hi) ∧ |a| ≤ H ∧ CutsIn H a cuts ∧ qs.Pairwise (fun p q => p.1 < q.1) ∧ qs.length ≤ k ∧ k ≤ ps.length ∧ (∀ q ∈ qs, q ∈ ps) ∧ InBox H a X Z,
    ⟨⟨rfl, rfl⟩, ha, hc, hq, hl, hk, hs, hZ⟩, ?_⟩
  intro lo' hi' a cuts k qs Z h
  obtain ⟨⟨rfl, rfl⟩, ha, hc, hq, hl, hk, hs, hZ⟩ := h
  refine ⟨?_, ?_⟩ <;> rintro c cs rfl _ rfl J rfl <;> obtain ⟨xc, cH, c1, c2, c3, c4⟩ := split_box ha hc hZ <;> obtain ⟨⟨a1, -⟩, a3, a4, a5, a6⟩ := takeIn_box xc qs [] k hq hl <;>
    generalize (takeIn a c k qs []).val = J at * <;> rw [List.length_nil, Nat.add_zero] at a4
  · have mem : ∀ p ∈ J.1.2, p ∈ ps := fun p h => (a3 p h).elim (hs p) (by simp)
    have l := hp.1
    have f : Fresh P H J.1.2.length J.1.2 (fun i q x => mk (J.2.1 + i) q x) := fun i q x hi hq hx => h0 _ q x (by omega) (mem q hq) hx
    refine family_safe S B Mt f (fun i q x hi hq hx => ⟨fun _ _ => nat_fit (by omega), fun _ _ => hd _ q x (by omega) (mem q hq) hx⟩) r1 hlo hhi ⟨by omega, fun q h => hp.2 q (mem q h)⟩ ha ⟨a1.1, fun x hx => (a1.2 x hx).trans cH⟩ c3
  · exact ⟨⟨rfl, rfl⟩, c1, c2, hq.sublist a6, a5, by omega, fun q h => hs q (a6.subset h), c4⟩

/-- **A new family with two levels.** -/
theorem duo_safe (S : Span σ H b m) (B : Builds P H r₀ m bd) (Mt : Meter K P N G T H r₀ m) (h0 : Fresh P H ps.length ps mk) (hd : Firsts md H ps.length ps) (r1 : (r₀ : ℤ) ≤ Far σ) {qs : List Point} (hp : Heads H r₀ ps)
    (hq : qs.Pairwise fun p q => p.1 < q.1) (hl : qs.length ≤ ps.length) (hs : ∀ q ∈ qs, q ∈ ps) (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) {X' : ℤ} (hX : X ≤ H) {Z : List Point} (hZ : InBox H 0 X' Z) {d : ℤ} (d1 : d ≤ Far σ) (h : ℕ) :
    C.RangeLIS.BelowHalf.Route.Duo.build.Safe σ ρ γ τ ν K mk lo hi d X h ps qs Z rd fix bd edit apply shift raw md := by
  have p := far_pos (σ := σ); have f := S.far; have g := S.le; have o := S.one; have l := hp.1
  have z : |(0 : ℤ)| ≤ H := by simp; omega
  refine ⟨len_ok (by omega), mapL_safe σ fun _ _ => trivial, ?_, ?_, ?_⟩
  · rintro _ rfl _ rfl; exact cutsOf_safe d1 (by omega) _
  · rintro _ rfl _ rfl _ rfl; exact family_safe S B Mt h0 hd r1 hlo hhi hp z (cuts_in hX d _) hZ
  · rintro _ rfl _ rfl _ rfl _ rfl
    exact inners_safe S B Mt h0 hd r1 hlo hhi hp z (cuts_in hX d _) hq (by rw [val_lenL]) (by rwa [val_lenL]) hs hZ

end RangeLIS.Machine.BelowStart
