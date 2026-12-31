module

public import RangeLIS.CubeOuter.SizeParts

/-!
# The numbers in one room of a block, and what its indices are (`Cut*.lean` and `Layer*.lean`, O4)

A room has what a block stores for one window. `RoomFine X k ρ`: the outer numbers of `ρ` are at most `B`, and its indices are `Made` from the points of
the window, with at most `k` changes since; `X` are the points now. No random word, no profile and no answer of an index occurs in it, so it holds on
**every tape**. The cutter gives windows, points and pivots inside the given strip (`cut_strip`), on every tape too, so a new room is fine (`mkRoom_fine`).

`Site`: what is known about the block, and what the two bounds must be: `b` for the values, `B` for all outer numbers.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

/-- The block `(l, r]` with at most `M` cells; `b` bounds the values, `n` is the bound that the parts are told, `B` bounds all outer numbers. -/
structure Site (T M n b : ℕ) (l r B : ℤ) : Prop where
  one : 1 ≤ T
  le : T ≤ M
  wide : M ≤ n
  fit : b ≤ n
  lr : l ≤ r
  width : (r - l).toNat ≤ M
  left : -B ≤ l
  right : r ≤ B
  vals : (b : ℤ) ≤ B
  many : 5 * (M : ℤ) ≤ B

/-- The values of the strip are at most `b`. -/
def Vals (b : ℕ) (l r : ℤ) (X : Grid) : Prop := ∀ z ∈ X, l < z.1 → z.1 ≤ r → |z.2| ≤ b

variable {T M R n b c : ℕ} {l r B : ℤ}

theorem Site.pos (S : Site T M n b l r B) : 0 ≤ B := le_trans (by positivity) S.vals

theorem Site.pt (S : Site T M n b l r B) {z : Point} (h1 : l < z.1) (h2 : z.1 ≤ r) (h3 : |z.2| ≤ b) : pt B z :=
  ⟨abs_le.2 ⟨by have := S.left; omega, h2.trans S.right⟩, h3.trans S.vals⟩

theorem Site.small (S : Site T M n b l r B) {X : Grid} (h : Vals b l r X) : Small n l r X :=
  ⟨S.lr, by have := S.width; have := S.wide; omega, fun z hz h1 h2 => by
    have := abs_le.1 (h z hz h1 h2); have := S.fit; unfold Fit; omega⟩

/-! ### Rooms -/

section
variable {σ τ : Type} (OL : LegOps σ) (OS : ShortOps τ) (T M n b : ℕ) (l r B : ℤ)

structure RoomFine (X : Grid) (k : ℕ) (ρ : Room (Layer σ RowTree) (ShortPart τ RowTree)) : Prop where
  win : opt b ρ.win.a ∧ opt b ρ.win.b ∧ ρ.win.k ≤ M
  short : ∀ s ∈ ρ.short, NumsS B s ∧ ∃ j ≤ k, MadeShort OS T n l r ρ.win (ρ.win.pts X l r) j s.s
  layers : ∀ s ∈ ρ.layers, Nums B s ∧ ∃ ps, s.front.ps = ps.toArray ∧ ∃ j ≤ k, MadeLegs OL T n l r ρ.win ps (ρ.win.pts X l r) j s.front.legs

end

variable {σ τ : Type} {OL : LegOps σ} {OS : ShortOps τ} {X Y : Grid} {k : ℕ} {ρ : Room (Layer σ RowTree) (ShortPart τ RowTree)}

theorem RoomFine.mono (h : RoomFine OL OS T M n b l r B X k ρ) {k' : ℕ} (hk : k ≤ k') : RoomFine OL OS T M n b l r B X k' ρ :=
  ⟨h.win, fun s hs => let ⟨a, j, j1, j2⟩ := h.short s hs; ⟨a, j, j1.trans hk, j2⟩,
    fun s hs => let ⟨a, ps, e, j, j1, j2⟩ := h.layers s hs; ⟨a, ps, e, j, j1.trans hk, j2⟩⟩

/-- Only the points of the window count. -/
theorem RoomFine.congr (h : RoomFine OL OS T M n b l r B X k ρ) (e : ρ.win.pts Y l r = ρ.win.pts X l r) : RoomFine OL OS T M n b l r B Y k ρ :=
  ⟨h.win, e ▸ h.short, e ▸ h.layers⟩

/-! ### What the cutter gives -/

/-- As `O5.cut_spec`, from the contract of the cutter alone. -/
theorem cut_strip (S : Site T M n b l r B) (ω : Tape (Shared.Scale M) R) (hY : Sorted Y) :
    let out := (cutter T c ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))).val
    (out.map WinData.win).Nodup ∧ (out.map WinData.win).toFinset = winsOf T M Y l r ∧ ∀ x ∈ out, x.pts = x.win.pts Y l r ∧
      (∀ v ∈ x.vals, ∃ z ∈ x.win.pts Y l r, z.2 = v) ∧ ∀ ps ∈ x.layers, ∃ q : Fin R, Listed x.win Y l r T c ω q ps := by
  obtain ⟨a, b', c', _⟩ := cutterGood_price M R T c ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)) l r S.one S.le (hY.filter _)
    (fun z hz => by simpa using (List.mem_filter.1 hz).2) (O5.strip_length hY S.width)
  rw [stripStmt T M Y l r hY S.one] at b'
  refine ⟨a, b', fun x hx => ?_⟩
  obtain ⟨x1, _, x3, x4, x5⟩ := c' x hx
  rw [O5.strip_pts] at x1
  refine ⟨x1, fun v hv => ?_, fun ps hp => ?_⟩
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 ((x3 v).1 hv)
    exact ⟨z, x1 ▸ hz, e⟩
  · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hp
    obtain ⟨y1, y2, y3⟩ := x5 ⟨i, x4 ▸ hi⟩ ps (by rw [List.getElem?_eq_getElem hi, e])
    rw [O5.strip_pivots] at y2
    exact ⟨⟨i, x4 ▸ hi⟩, y1, y2, y3⟩

theorem win_fine (S : Site T M n b l r B) (hY : Sorted Y) (hv : Vals b l r Y) {w : Win} (h : w ∈ winsOf T M Y l r) :
    opt b w.a ∧ opt b w.b ∧ w.k ≤ M ∧ Low T w Y l r := by
  obtain ⟨p1, _, p3, _⟩ := pivotStmt T M 0 0 Y l r hY S.one w h
  have ends : ∀ a, w.a = some a ∨ w.b = some a → |a| ≤ b := fun a ha => by
    obtain ⟨z, z1, z2, z3, rfl⟩ := p1 a ha
    exact hv z z1 z2 z3
  refine ⟨opt_iff.2 fun a ha => ends a (Or.inl ha), opt_iff.2 fun a ha => ends a (Or.inr ha), ?_, p3⟩
  have h1 := O5.win_scale h S.one
  have h2 : w.k < 2 ^ w.k := Nat.lt_two_pow_self
  have h3 : 2 ^ w.k ≤ T * 2 ^ w.k := Nat.le_mul_of_pos_left _ S.one
  omega

/-- The points of a window. -/
theorem pts_length (S : Site T M n b l r B) (hY : Sorted Y) (w : Win) : (w.pts Y l r).length ≤ M := by
  rw [← O5.strip_pts]
  exact (List.length_filter_le _ _).trans (O5.strip_length hY S.width)

theorem win_mono {w : Win} (S : Site T M n b l r B) (h : opt b w.a ∧ opt b w.b ∧ w.k ≤ M) : win n w ∧ win B w := by
  have h1 : (b : ℤ) ≤ n := by exact_mod_cast S.fit
  have h2 := S.many
  have h3 := S.wide
  exact ⟨⟨h.1.mono h1, h.2.1.mono h1, by have := h.2.2; omega⟩, h.1.mono S.vals, h.2.1.mono S.vals, by have := h.2.2; omega⟩

/-! ### A new room -/

/-- **A new room**, for every reader of the profile. -/
theorem mkRoom_fine (S : Site T M n b l r B) {β : Type} {K : Kit β (Layer σ RowTree) (ShortPart τ RowTree) M R} (hL : K.long = layerOps OL treeOps)
    (hS : K.short = shortPartOps OS treeOps) (ω : Tape (Shared.Scale M) R) (hY : Sorted Y) (hv : Vals b l r Y) (d : ℤ → Steps ℤ) {x : WinData}
    (hx : x ∈ (cutter T c ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))).val) :
    (O5.mkRoom K d x).val.win = x.win ∧ RoomFine OL OS T M n b l r B Y 0 (O5.mkRoom K d x).val := by
  obtain ⟨_, c2, c3⟩ := cut_strip (c := c) S ω hY
  obtain ⟨x1, x2, x3⟩ := c3 x hx
  have hw : x.win ∈ winsOf T M Y l r := c2 ▸ List.mem_toFinset.2 (List.mem_map_of_mem hx)
  obtain ⟨w1, w2, w3, low⟩ := win_fine S hY hv hw
  have ends := (win_mono S ⟨w1, w2, w3⟩).1
  have mem : ∀ z ∈ x.win.pts Y l r, pt B z := fun z hz => by
    obtain ⟨z1, ⟨z2, z3⟩, _⟩ := mem_win_pts.1 hz
    exact S.pt z2 z3 (hv z z1 z2 z3)
  have vals : ∀ v ∈ x.vals, |v| ≤ B := fun v h => by obtain ⟨z, hz, rfl⟩ := x2 v h; exact (mem z hz).2
  have len := pts_length S hY x.win
  have sorted : Sorted (x.win.pts Y l r) := hY.filter _
  have small := small_pts (S.small hv) x.win
  have layers : ∀ s ∈ (traverseL (fun ps => K.long.build d x.win x.pts x.vals ps) x.layers).val, Nums B s ∧ ∃ ps, s.front.ps = ps.toArray ∧
      ∃ j ≤ 0, MadeLegs OL T n l r x.win ps (x.win.pts Y l r) j s.front.legs := fun s hs => by
    rw [val_traverseL] at hs
    obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hs
    obtain ⟨q, l1, l2, l3⟩ := x3 ps hp
    have sub : ∀ p ∈ ps, p ∈ x.win.pts Y l r := fun p h => O5.pivot_pts ((l2 p).1 h)
    have cnt : ps.length ≤ M := ((l1.subperm sub).length_le).trans len
    have := S.many
    obtain ⟨a1, a2, a3⟩ := layer_build (O := OL) (d := d) S.pos x.win x.pts vals (fun p h => mem p (sub p h)) (by omega)
    rw [hL]
    refine ⟨a3, ps, a2, 0, le_rfl, ?_⟩
    rw [a1, x1]
    obtain ⟨-, -, -, -, st⟩ := pivotStmt T M c (ω (Shared.tag M x.win.k) q) Y l r hY S.one x.win hw
    exact .new ends sorted (win_pts_pts _ _ _ _) small (low_pts low) (st ps l1 l2 l3) sub (len.trans S.wide)
  simp only [O5.mkRoom, val_bind, val_ite]
  split_ifs with h0
  · refine ⟨rfl, ⟨w1, w2, w3⟩, fun s hs => ?_, layers⟩
    obtain rfl := Option.some.inj hs
    rw [hS]
    obtain ⟨a1, a2⟩ := short_build (O := OS) (d := d) S.pos x.win x.pts [] vals
    refine ⟨a2, 0, le_rfl, ?_⟩
    rw [a1, x1]
    exact .new ends sorted (win_pts_pts _ _ _ _) small (low_pts low) h0 (len.trans S.wide)
  · exact ⟨rfl, ⟨w1, w2, w3⟩, fun s hs => absurd hs (by simp), layers⟩

/-! ### A room is changed -/

variable {d d' : ℤ → Steps ℤ}

/-- **The profile that enters changes**, or whatever the two readers say: the numbers stay below the bounds, and the indices are not touched. -/
theorem shiftRoom_fine (S : Site T M n b l r B) {β : Type} {K : Kit β (Layer σ RowTree) (ShortPart τ RowTree) M R} (hL : K.long = layerOps OL treeOps)
    (hS : K.short = shortPartOps OS treeOps) (I : Jump) (h : RoomFine OL OS T M n b l r B X k ρ) :
    (O5.shiftRoom K d d' I ρ).val.win = ρ.win ∧ RoomFine OL OS T M n b l r B X k (O5.shiftRoom K d d' I ρ).val := by
  have layers : ∀ s ∈ (traverseL (K.long.shift d d' I) ρ.layers).val, Nums B s ∧ ∃ ps, s.front.ps = ps.toArray ∧
      ∃ j ≤ k, MadeLegs OL T n l r ρ.win ps (ρ.win.pts X l r) j s.front.legs := fun s hs => by
    rw [val_traverseL] at hs
    obtain ⟨s₀, h₀, rfl⟩ := List.mem_map.1 hs
    obtain ⟨a, ps, e, j, j1, j2⟩ := h.layers s₀ h₀
    rw [hL]
    obtain ⟨a1, a2, a3⟩ := layer_shift (O := OL) (d := d) (d' := d') S.pos I a
    exact ⟨a3, ps, a2.trans e, j, j1, a1 ▸ j2⟩
  simp only [O5.shiftRoom, val_bind, val_ite]
  split_ifs with h0
  · cases e : ρ.short with
    | none => exact ⟨rfl, h.win, fun s hs => absurd hs (by simp), layers⟩
    | some s₀ =>
      refine ⟨rfl, h.win, fun s hs => ?_, layers⟩
      obtain rfl := Option.some.inj hs
      obtain ⟨a, j, j1, j2⟩ := h.short s₀ e
      rw [hS]
      obtain ⟨a1, a2⟩ := short_shift (O := OS) (d := d) (d' := d') S.pos I a
      exact ⟨a2, j, j1, a1 ▸ j2⟩
  · exact ⟨rfl, h.win, h.short, layers⟩

end DynLIS.CubeOuter.Words
