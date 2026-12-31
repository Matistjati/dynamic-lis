import RangeLIS.PaperText.CExternal

/-! # §"Local events": `lem:J` and `lem:bands` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {Q : ℕ}

/-- The view in the state with the point `c`. The view in the lower state is `C` itself: the same copy, keys and profile. -/
def View.add (C : View Q) (c : ℕ × ℕ) : View Q := { C with P := insert c C.P }

/-- The higher and the lower state of a local event at `c`, after the step that puts the key of `c` into `K`: "both states have the same rows", and
"the point sets of both states are covered". -/
structure IsPair (C : View Q) (c : ℕ × ℕ) : Prop where
  dn : IsView C
  up : IsView (C.add c)
  new : c ∉ C.P
  covDn : Covered C.S C.M C.Y C.P0 C.χ C.P
  covUp : Covered C.S C.M C.Y C.P0 C.χ (insert c C.P)

/-- `J = {z : f̂↑(z) > f̂↓(z)}`. -/
def InJ (C : View Q) (c : ℕ × ℕ) (z : ℕ) : Prop := fo C.M C.P C.f z < fo C.M (insert c C.P) C.f z

section
variable {M Y : ℕ} {P : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {K : Finset ℕ} {f : ℕ → ℕ}

/-- "Every value `f(x) + T(x,z)` grows by `0` or `1` when `c*` appears, and by `0` if `x ≥ k*`." -/
theorem T_insert (x z : ℕ) : T M P x z ≤ T M (insert c P) x z ∧ T M (insert c P) x z ≤ T M P x z + 1 ∧
    (c.2 ≤ x → T M (insert c P) x z = T M P x z) ∧ (z < c.2 → T M (insert c P) x z = T M P x z) := by
  have h := ch_insert_le (P := P) (c := c) (0, x) (M, z)
  exact ⟨h.1, h.2, fun h' => ch_insert_of_not fun h2 => by have := h2.1.2; dsimp at this; omega,
    fun h' => ch_insert_of_not fun h2 => by have := h2.2.2; dsimp at this; omega⟩

theorem fo_insert (z : ℕ) : fo M P f z ≤ fo M (insert c P) f z ∧ fo M (insert c P) f z ≤ fo M P f z + 1 ∧
    (z < c.2 → fo M (insert c P) f z = fo M P f z) :=
  ⟨fo_le fun x hx => (add_le_add le_rfl (T_insert x z).1).trans (le_fo hx),
    fo_le fun x hx => by have := (T_insert (M := M) (P := P) (c := c) x z).2.1; have := le_fo (M := M) (P := P) (f := f) hx; omega,
    fun h => fo_congr fun x _ => by rw [(T_insert x z).2.2.2 h]⟩

end

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`lem:J`** (§"Local events"): "A column `z ≥ k*` is in `J` if and only if every best row `x` in the state `↑` satisfies `x < k*` and
`T↑(x,z) > T↓(x,z)`. If `z ∈ J`, then all best rows in the state `↑` are also best in the state `↓`. In particular `λ↑(z) ≥ λ↓(z)` for `z ∈ J`."
Both states have the same set `K`, which contains the key of `c*` ("So both states have the same rows"). Difference: none. -/
theorem lem_J {M Y : ℕ} {P : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {K : Finset ℕ} (hK : ∀ p ∈ insert c P, p.2 ∈ K) {f : ℕ → ℕ} (hf : IsProf Y f)
    {z : ℕ} (hz : z ≤ Y) (_hcz : c.2 ≤ z) :
    (fo M P f z < fo M (insert c P) f z ↔
      ∀ x, IsBest M (insert c P) K f z x → x < c.2 ∧ T M P x z < T M (insert c P) x z) ∧
    (fo M P f z < fo M (insert c P) f z → (∀ x, IsBest M (insert c P) K f z x → IsBest M P K f z x) ∧
      lam M P K f z ≤ lam M (insert c P) K f z) := by
  have hK' : ∀ p ∈ P, p.2 ∈ K := fun p hp => hK p (mem_insert_of_mem hp)
  have h0 := fo_insert (M := M) (P := P) (c := c) (f := f) z
  have hb : fo M P f z < fo M (insert c P) f z → ∀ x, IsBest M (insert c P) K f z x → IsBest M P K f z x := fun h x hx => by
    have h1 := T_insert (M := M) (P := P) (c := c) x z
    have h2 := le_fo (M := M) (P := P) (f := f) hx.le; have h3 := hx.2
    exact ⟨hx.1, by omega⟩
  refine ⟨⟨fun h x hx => ?_, fun h => ?_⟩, fun h => ⟨hb h, (lam_spec hK' hf hz).2 (hb h _ (lam_spec hK hf hz).1)⟩⟩
  · have h1 := T_insert (M := M) (P := P) (c := c) x z
    have h2 := le_fo (M := M) (P := P) (f := f) hx.le; have h3 := hx.2
    have h4 : T M P x z < T M (insert c P) x z := by omega
    refine ⟨?_, h4⟩
    by_contra h5; have := h1.2.2.1 (not_lt.1 h5); omega
  · by_contra h1
    obtain ⟨y, hy⟩ := exists_best (M := M) hK' hf hz
    have h2 := le_fo (M := M) (P := insert c P) (f := f) hy.le
    have h3 := T_insert (M := M) (P := P) (c := c) y z; have h4 := hy.2
    have h5 := (h y ⟨hy.1, by omega⟩).2
    omega

namespace Cube

variable {Q : ℕ} {C : View Q} {c : ℕ × ℕ}

theorem IsPair.uP (h : IsPair C c) : IsPts C.M C.Y (insert c C.P) := h.up.P
theorem IsPair.uK (h : IsPair C c) : ∀ p ∈ insert c C.P, p.2 ∈ C.K := h.up.K

theorem IsPair.dnVal (h : IsPair C c) {z : ℕ} (hz : z ≤ C.Y) : (probe C z).val = fo C.M C.P C.f z := (probe_spec h.dn h.covDn hz).1
theorem IsPair.dnLo (h : IsPair C c) {z : ℕ} (hz : z ≤ C.Y) : (probe C z).lo = lam C.M C.P C.K C.f z := (probe_spec h.dn h.covDn hz).2.1
theorem IsPair.upVal (h : IsPair C c) {z : ℕ} (hz : z ≤ C.Y) : (probe (C.add c) z).val = fo C.M (insert c C.P) C.f z :=
  (probe_spec (C := C.add c) h.up h.covUp hz).1
theorem IsPair.upLo (h : IsPair C c) {z : ℕ} (hz : z ≤ C.Y) : (probe (C.add c) z).lo = lam C.M (insert c C.P) C.K C.f z :=
  (probe_spec (C := C.add c) h.up h.covUp hz).2.1

theorem InJ.ge {z : ℕ} (h : InJ C c z) : c.2 ≤ z := by
  by_contra h1; have := (fo_insert (M := C.M) (P := C.P) (c := c) (f := C.f) z).2.2 (not_le.1 h1); unfold InJ at h; omega

/-- "`J` is an interval": between two columns of `J` there are only columns of `J`, for every entering profile `f`. (The text cites
`lem:profile-interval`, which is about the profiles of the chain; this is the same statement for one block and any profile.) -/
theorem IsPair.J_interval (h : IsPair C c) {z0 z z1 : ℕ} (h0 : InJ C c z0) (h1 : InJ C c z1) (hz : z0 ≤ z) (hz' : z ≤ z1) (hY : z1 ≤ C.Y) :
    InJ C c z := by
  have hm := (lem_rows h.uP h.uK h.dn.f).2
  have hc0 := h0.ge
  refine (lem_J h.uK h.dn.f (hz'.trans hY) (hc0.trans hz)).1.2 fun x hx => ?_
  have l0 := lam_spec (M := C.M) h.uK h.dn.f (hz.trans (hz'.trans hY))
  have r1 := rho_spec (M := C.M) h.uK h.dn.f hY
  have g0 := (lem_J h.uK h.dn.f (hz.trans (hz'.trans hY)) hc0).1.1 h0 _ l0.1
  have g1 := (lem_J h.uK h.dn.f hY (hc0.trans (hz.trans hz'))).1.1 h1 _ r1.1
  have a0 : lam C.M (insert c C.P) C.K C.f z0 ≤ x := (hm z0 z hz (hz'.trans hY)).1.trans ((lam_spec h.uK h.dn.f (hz'.trans hY)).2 hx)
  have a1 : x ≤ rho C.M (insert c C.P) C.K C.f z1 := ((rho_spec h.uK h.dn.f (hz'.trans hY)).2 hx).trans (hm z z1 hz' hY).2
  have hxc : x < c.2 := lt_of_le_of_lt a1 g1.1
  refine ⟨hxc, ?_⟩
  by_contra h2
  have e : T C.M (insert c C.P) x z = T C.M C.P x z := le_antisymm (not_lt.1 h2) (T_insert x z).1
  have hcp := h.uP.pos c (mem_insert_self _ _)
  have hxY : x ≤ C.Y := hx.le.trans (hz'.trans hY)
  rcases gain_dir h.new h.uP (u := (0, x)) (v := (C.M, z)) ⟨Nat.zero_le _, hxY⟩ ⟨le_rfl, hz'.trans hY⟩ ⟨hcp.1, hxc⟩ ⟨hcp.2, hc0.trans hz⟩ e with d | d
  · have := d (0, lam C.M (insert c C.P) C.K C.f z0) (C.M, z0) ⟨Nat.zero_le _, a0.trans hxY⟩ ⟨le_rfl, hz.trans (hz'.trans hY)⟩ le_rfl a0 le_rfl hz
    have h3 := g0.2; unfold T at h3; omega
  · have := d (0, rho C.M (insert c C.P) C.K C.f z1) (C.M, z1) ⟨Nat.zero_le _, r1.1.le.trans hY⟩ ⟨le_rfl, hY⟩ le_rfl a1 le_rfl hz'
    have h3 := g1.2; unfold T at h3; omega

theorem mem_gain {M : ℕ} {Pu Pl : Finset (ℕ × ℕ)} {α k z x : ℕ} : x ∈ gain M Pu Pl α k z ↔ α ≤ x ∧ x < k ∧ T M Pl x z < T M Pu x z := by
  simp [gain, and_assoc]

/-- "Let `[r₀,r₁]` be the interval of all `x ∈ [α,k*)` with `T↑(x,z) > T↓(x,z)`": it is an interval, by `lem:one-point`. -/
theorem IsPair.gain_interval (h : IsPair C c) {α z x0 x x1 : ℕ} (hz : z ≤ C.Y) (h0 : x0 ∈ gain C.M (insert c C.P) C.P α c.2 z)
    (h1 : x1 ∈ gain C.M (insert c C.P) C.P α c.2 z) (hx : x0 ≤ x) (hx' : x ≤ x1) : x ∈ gain C.M (insert c C.P) C.P α c.2 z := by
  rw [mem_gain] at h0 h1 ⊢
  refine ⟨h0.1.trans hx, lt_of_le_of_lt hx' h1.2.1, ?_⟩
  by_contra h2
  have e : T C.M (insert c C.P) x z = T C.M C.P x z := le_antisymm (not_lt.1 h2) (T_insert x z).1
  have hcp := h.uP.pos c (mem_insert_self _ _); have hck := h.uP.key c (mem_insert_self _ _)
  have hcz : c.2 ≤ z := by
    by_contra h3; have := (T_insert (M := C.M) (P := C.P) (c := c) x0 z).2.2.2 (not_le.1 h3); omega
  rcases gain_dir h.new h.uP (u := (0, x)) (v := (C.M, z)) ⟨Nat.zero_le _, by have := hck.2; dsimp at this ⊢; omega⟩ ⟨le_rfl, hz⟩
      ⟨hcp.1, lt_of_le_of_lt hx' h1.2.1⟩ ⟨hcp.2, hcz⟩ e with d | d
  · have := d (0, x0) (C.M, z) ⟨Nat.zero_le _, by have := hck.2; dsimp at this ⊢; omega⟩ ⟨le_rfl, hz⟩ le_rfl hx le_rfl le_rfl
    have h3 := h0.2.2; unfold T at h3; omega
  · have := d (0, x1) (C.M, z) ⟨Nat.zero_le _, by have := hck.2; have := h1.2.1; dsimp at *; omega⟩ ⟨le_rfl, hz⟩ le_rfl hx' le_rfl le_rfl
    have h3 := h1.2.2; unfold T at h3; omega

/-- Every column at which some start gains lies in a band. -/
theorem exists_band {M : ℕ} {Pu Pl : Finset (ℕ × ℕ)} {W : ℕ × ℕ} {k z : ℕ} (hk : k ≤ z) (hz : z ≤ W.2) (hne : (gain M Pu Pl W.1 k z).Nonempty) :
    ∃ s0 s1, IsBand M Pu Pl W k s0 s1 ∧ s0 ≤ z ∧ z ≤ s1 ∧ gain M Pu Pl W.1 k z = gain M Pu Pl W.1 k s0 := by
  classical
  let g := gain M Pu Pl W.1 k
  have e0 : ∃ s, k ≤ s ∧ s ≤ z ∧ ∀ t, s ≤ t → t ≤ z → g t = g z := ⟨z, hk, le_rfl, fun t h1 h2 => by rw [le_antisymm h2 h1]⟩
  obtain ⟨a1, a2, a3⟩ := Nat.find_spec e0
  let s1 := Nat.findGreatest (fun s => z ≤ s ∧ ∀ t, z ≤ t → t ≤ s → g t = g z) W.2
  obtain ⟨b1, b2⟩ : z ≤ s1 ∧ ∀ t, z ≤ t → t ≤ s1 → g t = g z :=
    Nat.findGreatest_spec (P := fun s => z ≤ s ∧ ∀ t, z ≤ t → t ≤ s → g t = g z) hz ⟨le_rfl, fun t h1 h2 => by rw [le_antisymm h2 h1]⟩
  have e1 : g z = g (Nat.find e0) := (a3 _ le_rfl a2).symm
  have hall : ∀ s, Nat.find e0 ≤ s → s ≤ s1 → g s = g z := fun s h1 h2 => by
    rcases le_total s z with h | h
    · exact a3 s h1 h
    · exact b2 s h h2
  refine ⟨Nat.find e0, s1, ⟨a2.trans b1, a1, Nat.findGreatest_le _, ?_, fun s h1 h2 => (hall s h1 h2).trans e1, ?_, ?_⟩, a2, b1, e1⟩
  · change (g (Nat.find e0)).Nonempty; rw [← e1]; exact hne
  · by_contra h; push Not at h
    have h2 := Nat.find_min e0 (m := Nat.find e0 - 1) (by omega)
    refine h2 ⟨by omega, by omega, fun t h3 h4 => ?_⟩
    by_cases h5 : Nat.find e0 ≤ t
    · exact a3 t h5 h4
    · have : t = Nat.find e0 - 1 := by omega
      rw [this]; exact h.2.trans e1.symm
  · by_contra h; push Not at h
    have h1 : s1 < W.2 := lt_of_le_of_ne (Nat.findGreatest_le _) h.1
    refine Nat.findGreatest_is_greatest (P := fun s => z ≤ s ∧ ∀ t, z ≤ t → t ≤ s → g t = g z) (Nat.lt_succ_self s1) h1 ⟨by omega, fun t h3 h4 => ?_⟩
    by_cases h5 : t ≤ s1
    · exact b2 t h3 h5
    · have : t = s1 + 1 := by omega
      rw [this]; exact h.2.trans e1.symm

end Cube

/-- **`lem:bands`** (§"Finding the interval of change"): "If there is a `z ∈ J` with `z ≤ β` and `λ↑(z) ≥ α` in a short window `(α,β]`, then one of these
tests finds an element of `J`." That the window contains `k*` follows, as the proof says ("So `α < k* ≤ z ≤ β`"). "One of
these tests" is a test of a band `[s₀,s₁]` of this window `W`: the first column `s` of the band with `λ↑(s) ≥ r₀`. Difference: none. -/
theorem lem_bands {Q : ℕ} {C : View Q} {c : ℕ × ℕ} (h : IsPair C c) {W : ℕ × ℕ} (hW : W ∈ windows C.M C.Y C.P0 C.S)
    (hz : ∃ z ≤ W.2, InJ C c z ∧ W.1 ≤ lam C.M (insert c C.P) C.K C.f z) :
    ∃ s, (W.1 < c.2 ∧ c.2 ≤ W.2 ∧ ∃ s0 s1, IsBand C.M (insert c C.P) C.P W c.2 s0 s1 ∧
        IsLeast {z | s0 ≤ z ∧ z ≤ s1 ∧ sInf (gain C.M (insert c C.P) C.P W.1 c.2 s0 : Set ℕ) ≤ (probe (C.add c) z).lo} s) ∧
      s ≤ C.Y ∧ InJ C c s := by
  classical
  obtain ⟨z, hzW, hJ, hl⟩ := hz
  have hWY := (windows_basic h.dn.P0 h.dn.hS h.dn.hY hW).2.1
  have hzY := hzW.trans hWY
  have hcz := hJ.ge
  have hall := (lem_J h.uK h.dn.f hzY hcz).1.1 hJ
  have l1 := lam_spec (M := C.M) h.uK h.dn.f hzY; have r1 := rho_spec (M := C.M) h.uK h.dn.f hzY
  have hc1 : W.1 < c.2 := lt_of_le_of_lt hl (hall _ l1.1).1
  have hc2 : c.2 ≤ W.2 := hcz.trans hzW
  -- "all best rows at `z` in the state `↑` are in `[α,k*)` and gain"
  have hg : ∀ x, IsBest C.M (insert c C.P) C.K C.f z x → x ∈ gain C.M (insert c C.P) C.P W.1 c.2 z := fun x hx =>
    mem_gain.2 ⟨hl.trans (l1.2 hx), hall x hx⟩
  obtain ⟨s0, s1, hb, b1, b2, b3⟩ := exists_band hcz hzW ⟨_, hg _ l1.1⟩
  have hr0 : sInf (gain C.M (insert c C.P) C.P W.1 c.2 s0 : Set ℕ) ∈ gain C.M (insert c C.P) C.P W.1 c.2 z := by
    rw [b3]; exact Nat.sInf_mem (s := (gain C.M (insert c C.P) C.P W.1 c.2 s0 : Set ℕ)) hb.ne
  have hzt : z ∈ {z | s0 ≤ z ∧ z ≤ s1 ∧ sInf (gain C.M (insert c C.P) C.P W.1 c.2 s0 : Set ℕ) ≤ (probe (C.add c) z).lo} := by
    refine ⟨b1, b2, ?_⟩
    rw [h.upLo hzY]
    refine Nat.sInf_le ?_
    have := hg _ l1.1; rw [b3] at this; exact this
  have hs := Nat.sInf_mem ⟨z, hzt⟩
  set s := sInf {z | s0 ≤ z ∧ z ≤ s1 ∧ sInf (gain C.M (insert c C.P) C.P W.1 c.2 s0 : Set ℕ) ≤ (probe (C.add c) z).lo} with hsdef
  have hsz : s ≤ z := Nat.sInf_le hzt
  refine ⟨s, ⟨hc1, hc2, s0, s1, hb, hs, fun y hy => Nat.sInf_le hy⟩, hsz.trans hzY, ?_⟩
  obtain ⟨t1, t2, t3⟩ := hs
  rw [h.upLo (hsz.trans hzY)] at t3
  -- "`r₀ ≤ λ↑(s) ≤ ρ↑(s) ≤ ρ↑(z) ≤ r₁`. So all best rows at `s` gain."
  refine (lem_J h.uK h.dn.f (hsz.trans hzY) (hb.lo.trans t1)).1.2 fun x hx => ?_
  have a1 := (lam_spec (M := C.M) h.uK h.dn.f (hsz.trans hzY)).2 hx
  have a2 := (rho_spec (M := C.M) h.uK h.dn.f (hsz.trans hzY)).2 hx
  have a3 := ((lem_rows h.uP h.uK h.dn.f).2 s z hsz hzY).2
  have a4 := h.gain_interval hzY hr0 (hg _ r1.1) (t3.trans a1) (a2.trans a3)
  rw [b3, ← hb.same s t1 t2] at a4
  exact (mem_gain.1 a4).2

end RangeLIS.PaperText
