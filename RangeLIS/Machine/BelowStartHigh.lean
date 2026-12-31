import RangeLIS.Machine.BelowStartRoute

/-!
# The birth of a high and of a low term fits into words, for any kit

`StartOk`: the oracle and the first vectors that a term orders are safe, for at most `r₀` sources and points with coordinates up to `H`.

* `layer_safe`: one layer (two routes, one in the turned grid). `high_safe`: a high term.
* `low_safe`: a low term: two routes, then the capture (`capture_safe` in `BelowRouteTop.lean`, for a `Ready` kit).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Route WaveLIS
open BlocksSafe (Far far_pos)
open BelowSafe (Span Ready turnP_safe capture_safe)

variable {σ : Setting} {ω ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {H b : ℤ} {r₀ m M : ℕ}
variable {rd : ρ → ℤ → Prop} {fix : ρ → Wave → Prop} {bd : Route.Frame → List (ℤ × ρ) → List Point → Prop} {edit : γ → Point → Bool → Prop} {apply : τ → ν → Prop} {shift : γ → ν → Wave → Prop} {raw : γ → ℤ → ℤ → Prop}
variable {O : Start ω ρ} {sb : List Point → List Point → Prop} {sr : ℤ → ω → ℕ → Point → ℤ → Prop} {Z ps : List Point} {lo hi X Y d : ℤ}

/-- The first vectors of a term are safe. -/
structure StartOk (O : Start ω ρ) (H : ℤ) (r₀ : ℕ) (sb : List Point → List Point → Prop) (sr : ℤ → ω → ℕ → Point → ℤ → Prop) : Prop where
  build : ∀ {ps Z}, Heads H r₀ ps → Heads H r₀ Z → sb ps Z
  root : ∀ {ps Z hi}, |hi| ≤ H → Heads H r₀ ps → Heads H r₀ Z → Firsts (sr hi (O.build ps Z).val) H ps.length ps

theorem heads_of {a c : ℤ} (ha : 0 ≤ a) (hc : c ≤ H) (h : InBox H a c Z) (hl : Z.length ≤ r₀) : Heads H r₀ Z :=
  ⟨hl, fun z hz => by obtain ⟨z1, z2, z3⟩ := h.2 z hz; exact ⟨by rw [abs_le]; omega, z3⟩⟩

/-- The turned points. -/
theorem turned_heads (hZ : Site H X Y Z) (hX : X + 1 ≤ H) (hl : Z.length ≤ r₀) : InBox H 0 (X + 1) (turnS X Y Z).val ∧ Heads H r₀ (turnS X Y Z).val := by
  have tb := turn_box hZ.box hZ.turned
  exact ⟨tb, heads_of le_rfl hX tb (by rw [(turnS_spec X Y Z).1]; simpa [turn] using hl)⟩

theorem turnS_safe (S : Span σ H b m) (hX : |X| ≤ H) (hY : |Y| ≤ H) (h : ∀ z ∈ Z, |z.1| ≤ H ∧ |z.2| ≤ H) : C.RangeLIS.BelowHalf.Route.turnS.Safe σ X Y Z :=
  mapL_safe σ fun z hz => turnP_safe S hX hY (h z hz)

theorem turnV_safe (S : Span σ H b m) (hX : |X| ≤ H) (hY : |Y| ≤ H) (h : ∀ z ∈ Z, |z.1| ≤ H ∧ |z.2| ≤ H) :
    C.RangeLIS.Steps.mapL.Safe σ Point Point (turnV X Y) Z fun x => C.RangeLIS.BelowHalf.turnV.Safe σ X Y x := by
  have f := S.far; have g := S.le; have p := far_pos (σ := σ)
  rw [abs_le] at hX hY
  exact mapL_safe σ fun z hz => by
    obtain ⟨h1, h2⟩ := h z hz
    rw [abs_le] at h1 h2
    exact ⟨wd_fit (by rw [abs_le]; omega), wd_fit (by rw [abs_le]; omega)⟩

/-- **The birth of a layer.** -/
theorem layer_safe (S : Span σ H b m) (B : Builds P H r₀ m bd) (Mt : Meter K P N G T H r₀ m) (hS : Starts P H r₀ O) (ok : StartOk O H r₀ sb sr) (r1 : (r₀ : ℤ) ≤ Far σ) {R : ℕ} (hR : ((R * R : ℕ) : ℤ) ≤ Far σ)
    (d1 : d ≤ Far σ) (hZ : Site H X Y Z) (X0 : 0 ≤ X) (hX : X + 1 ≤ H) (hY : |Y| ≤ H) (hl : Z.length ≤ r₀) (h1 : |lo| ≤ H) (h2 : |hi| ≤ H) (h3 : |Y - lo| ≤ H) (h4 : |Y - hi| ≤ H) (hp : Marked H X Y r₀ ps) :
    C.RangeLIS.BelowHalf.Route.Layer.build.Safe σ ρ γ τ ν ω K O R d X Y lo hi Z ps rd fix bd edit apply shift raw sb sr := by
  have f := S.far; have g := S.le; have p := far_pos (σ := σ)
  have eb : (back ps []).val = ps.reverse := by rw [(back_spec ps []).1, List.append_nil]
  have hz := heads_of le_rfl hZ.le hZ.box hl
  have sub := without_sub _ ps.reverse Z le_rfl
  have o : Heads H r₀ (without ps.reverse Z).val := ⟨sub.length_le.trans hl, fun z hz' => hz.2 z (sub.subset hz')⟩
  obtain ⟨tb, th⟩ := turned_heads hZ hX hl
  have pr : Heads H r₀ (ps.reverse.map (turnV X Y)) := ⟨by simpa using hp.heads.1, fun p h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h; exact hp.turned q (List.mem_reverse.1 hq)⟩
  have X' : |X| ≤ H := by rw [abs_le]; omega
  have ft : ∀ {i : ℤ}, |i| ≤ H → σ.fits i = true := fun h => wd_fit (by omega)
  have rv : ∀ q ∈ ps.reverse, |q.1| ≤ H ∧ |q.2| ≤ H := fun q h => hp.heads.2 q (List.mem_reverse.1 h)
  have sq := nat_fit (σ := σ) (a := R * R) (by omega)
  refine ⟨?_, sq, ?_, turnS_safe S X' hY hz.2, ?_, turnV_safe S X' hY hp.heads.2, ?_, ft h3, ft h4, ft h3, sq, ?_⟩
  · rintro _ rfl _ rfl; rw [eb]; exact ok.build hp.heads o
  · rintro _ rfl _ rfl _ rfl; rw [eb]
    exact duo_safe S B Mt (hS _ _ hi h2 hp.heads o) (ok.root h2 hp.heads o) r1 hp.heads (List.pairwise_reverse.2 hp.falls) (by simp) (fun q h => List.mem_reverse.1 h) h1 h2 hZ.le hZ.box d1 _
  · rintro _ rfl; rw [eb]; exact turnV_safe S X' hY rv
  · rintro _ rfl _ rfl _ rfl; rw [eb, val_mapL]; exact ok.build pr th
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl; rw [eb, val_mapL, val_mapL]
    exact duo_safe S B Mt (hS _ _ _ h3 pr th) (ok.root h3 pr th) r1 pr (List.pairwise_map.2 (hp.falls.imp fun h => by simp only [turnV]; omega)) (by simp)
      (fun q h => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact List.mem_map_of_mem (List.mem_reverse.2 hp)) h4 h3 hZ.le tb d1 _

/-- **The birth of a high term**, with the layers `Ls`. -/
theorem high_safe (S : Span σ H b m) (B : Builds P H r₀ m bd) (Mt : Meter K P N G T H r₀ m) (hS : Starts P H r₀ O) (ok : StartOk O H r₀ sb sr) (r1 : (r₀ : ℤ) ≤ Far σ) {R : ℕ} (hR : ((R * R : ℕ) : ℤ) ≤ Far σ)
    (d1 : d ≤ Far σ) (hZ : Site H X Y Z) (X0 : 0 ≤ X) (hX : X + 1 ≤ H) (hY : |Y| ≤ H) (hl : Z.length ≤ r₀) (h1 : |lo| ≤ H) (h2 : |hi| ≤ H) (h3 : |Y - lo| ≤ H) (h4 : |Y - hi| ≤ H) {Ls : List (List Point)}
    (hp : ∀ ps ∈ Ls, Marked H X Y r₀ ps) : C.RangeLIS.BelowHalf.Route.High.build.Safe σ ρ γ τ ν ω K O R d X Y lo hi Z Ls rd fix bd edit apply shift raw sb sr :=
  traverseL_safe σ fun ps h => layer_safe S B Mt hS ok r1 hR d1 hZ X0 hX hY hl h1 h2 h3 h4 (hp ps h)

/-- **The birth of a low term.** `V`: no reading of a vector is larger. -/
theorem low_safe (Rk : Ready σ K P N G T H b r₀ m M rd fix bd edit apply shift) (S : Span σ H b m) (hS : Starts P H r₀ O) (ok : StartOk O H r₀ sb sr) (r1 : (r₀ : ℤ) ≤ Far σ) (r2 : 1 ≤ r₀) {V : ℕ}
    (hV : ∀ {r} i, P m r → (K.rd r i).val ≤ V) (hM : m + V ≤ M) {t : ℕ} (ht : (t : ℤ) ≤ Far σ) (d1 : d ≤ Far σ) {l c w : ℤ} (hZ : Site H X Y Z) (X0 : 0 ≤ X) (hX : X + 1 ≤ H) (hY : |Y| ≤ H) (hl : Z.length ≤ r₀)
    (h1 : |l| ≤ H) (h2 : |w| ≤ H) (h3 : |c| ≤ H) (h4 : |Y - c| ≤ H) (h5 : |Y - l| ≤ H) :
    C.RangeLIS.BelowHalf.Route.Low.build.Safe σ ρ γ τ ν ω K O t d X Y l c w Z rd fix bd edit apply shift raw sb sr := by
  have f := S.far; have g := S.le; have o := S.one; have p := far_pos (σ := σ)
  have hz := heads_of le_rfl hZ.le hZ.box hl
  have B : Builds P H r₀ m bd := fun h1 h2 h3 => Rk.build h1 h2 h3
  have Mt := Rk.meter
  have h00 : |(0 : ℤ)| ≤ H := by simp; omega
  have X' : |X| ≤ H := by rw [abs_le]; omega
  have ft : ∀ {i : ℤ}, |i| ≤ H → σ.fits i = true := fun h => wd_fit (by omega)
  have one : ∀ {y : ℤ}, |y| ≤ H → Heads H r₀ [((0 : ℤ), y)] := fun h => ⟨by simpa using r2, fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact ⟨h00, h⟩⟩
  have hf : Site H X Y (Z.filter fun z => decide (z.2 ≤ c)) := ⟨hZ.le, hZ.pos, hZ.box.sub List.filter_sublist, fun z h => hZ.turned z (List.mem_filter.1 h).1⟩
  obtain ⟨tb, th⟩ := turned_heads hf hX ((List.length_filter_le _ _).trans hl)
  have s1 := hS _ _ w h2 (one h1) hz
  have s2 := hS _ _ (Y - l) h5 (one h4) th
  have fwd := family_count Mt s1 h1 h2 h00 (cuts_in hZ.le d []) (one h1) hZ.box
  have rot := family_count Mt s2 h4 h5 h00 (cuts_in hZ.le d []) (one h4) tb
  have q0 := Mt.moreP (Nat.zero_le m) (s2 0 (0, Y - c) X one_pos (List.mem_singleton.2 rfl) X')
  refine ⟨cutsOf_safe d1 (by omega) _, ok.build (one h1) hz, ?_, filterL_safe σ fun _ _ => trivial, ?_, ft h4, ?_, ft h5, ft h4, ft h5, ft h4, ?_, ft h5, ft h4, ?_, ?_⟩
  · rintro _ rfl _ rfl
    exact family_safe S B Mt s1 (ok.root h2 (one h1) hz) r1 h1 h2 (one h1) h00 (cuts_in hZ.le d []) hZ.box
  · rintro _ rfl; rw [val_filterL]; exact turnS_safe S X' hY fun z h => hz.2 z (List.mem_filter.1 h).1
  · rintro _ rfl _ rfl; rw [val_filterL]; exact ok.build (one h4) th
  · rintro _ rfl _ rfl _ rfl _ rfl; rw [val_filterL]
    exact family_safe S B Mt s2 (ok.root h5 (one h4) th) r1 h4 h5 (one h4) h00 (cuts_in hZ.le d []) tb
  · rintro _ rfl _ rfl _ rfl; rw [val_filterL]; exact ok.root h5 (one h4) th 0 _ X (by simp) (by simp) X'
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [val_filterL]
    exact capture_safe Rk S (Nat.zero_le m) hV hM ht (L := ⟨Y, X, l, c, _, _, _, _, [], 0⟩) ⟨fwd, rot, q0, fun i s hs => by simp at hs, by simp, Nat.zero_le _⟩ hY h1 h3

end RangeLIS.Machine.BelowStart
