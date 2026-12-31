import RangeLIS.Curve.UFPick

/-!
# A flat term through its life

**Paper:** `lem:regions`.

The birth, an event in the span (R5, O4), a new family.  `KeyLine.stay`: the version in use grows to a later key, where only this version has to be right.
The theorems have the statements of `USFlatStatements.lean`; the names end with `'`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.Curve.Little (Log)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price)

/-! ### The line of versions -/

section Line
variable {α : Type} {N : ℕ} {L : Log α} {a b : ℕ} {H : ℕ → α → Prop}

/-- **The version in use stays** until the key `b'`. -/
theorem KeyLine.stay (h : KeyLine N L a b H) {b' : ℕ} (hb : b ≤ b') (hw : ∀ x, L.top.val = some x → H b x → ∀ k, b < k → k ≤ b' → H k x) : KeyLine N L a b' H := by
  obtain ⟨date, ver, l1, ⟨l2, l3⟩, l4, l5⟩ := h.log
  obtain ⟨-, g, -⟩ := (Log.price.2 α N).2 L date ver l1
  have t : L.top.val = some (ver L.size) := by simp only [Log.top, val_bind, val_pure, (g _ le_rfl).1, Option.map_some]
  refine ⟨date, ver, l1, ⟨l2, l3.trans hb⟩, l4, fun k k1 k2 => ?_⟩
  rcases Nat.lt_or_ge b k with c | c
  · exact hw _ t (l5 b l3 le_rfl) k c k2
  · exact l5 k k1 c

/-- The version in use after a birth. -/
theorem top_start (N a : ℕ) (x : α) : (Log.start N a x).val.top.val = some x := by
  obtain ⟨p, -, -⟩ := KeyLine.start (H := fun _ y => y = x) N a rfl
  obtain ⟨y, y1, y2, -⟩ := p.top
  rw [y1, y2]

/-- The version in use after a push. -/
theorem KeyLine.top_push (h : KeyLine N L a b H) {s : ℕ} (hs : b < s) (room : L.size < N) (x : α) : (L.push s x).val.top.val = some x := by
  obtain ⟨p, -, -⟩ := (h.imp (H' := fun k y => k = s → y = x) fun k y _ k2 _ e => by omega).push (x := x) hs (fun _ => rfl) (fun _ _ k _ k2 e => by omega) room
  obtain ⟨y, y1, y2, -⟩ := p.top
  rw [y1, y2 rfl]

end Line

/-! ### Versions -/

variable {n κ κ' N a b : ℕ} {c : Flat} {X : Slab} {ext Λ α β : ℤ} {Φ Sc : ℕ → Mat} {V : ℕ → ℕ → Prop}

/-- A version sees the weights only on the domain. -/
theorem FlatVer.Is.congr {x : FlatVer} {g g' M : Mat} (h : x.Is X ext g M n κ) (e : ∀ i u, X.left.Feas i u → g' i u = g i u) : x.Is X ext g' M n κ := by
  obtain ⟨f₀, hX, h1, h2, h3, h4, h5⟩ := h.own
  exact ⟨h.axes, h.read, f₀, hX, h1, h2, h3, rising_congr h4 e, Sw.Is.congr _ _ _ h5 hX.sites.1 fun u v u1 u2 v1 v2 =>
    ⟨fun i i1 i2 => by rw [e i u (feas_full.2 ⟨⟨i1, i2⟩, u1, u2⟩), e i v (feas_full.2 ⟨⟨i1, i2⟩, v1, v2⟩)], fun _ _ _ => rfl⟩⟩

/-- **A new version is right.** -/
theorem flatVer_is {P : Price} (hP : FlatPickGood P) (hκ : P.unit n κ ≤ κ' ∧ κ ≤ κ') {v : ℕ} {Z : List Point} {g M : Mat} {lo : ℤ → ℤ} {f r : Entry} {low : ℤ → Steps ℤ} {pts : Steps (List Point)} (hF : FlatFacts X α β Z M n) (hN : FlatNames X g lo Λ ext n)
    (h1 : f.Reads X.left g κ) (h2 : r.Reads (Slab.half X) M κ) (h3 : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (low i).val = lo i ∧ (low i).cost ≤ κ) (h4 : ¬ X.x₁ ≤ X.p₀ → pts.val = Z ∧ pts.cost ≤ κ * (Z.length + 1)) :
    let x := flatVerT v X f low r pts ext
    (x.val.v = v ∧ x.val.Is X ext g M n κ') ∧ x.cost ≤ P.unit n κ * (flatNeed X Z M + 1) := by
  obtain ⟨g1, g2⟩ := hP n κ X α β Λ ext Z M g lo f r low pts hF hN h1 h2 h3 h4
  refine ⟨⟨rfl, rfl, (beyondT_reads h2 ext).mono hκ.2, g, hF.slab, g1.mono hκ.1, hN.rising, beyond_rising hF (hN.slope hF.slab), hN.rising, fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩, ?_⟩
  simp only [flatVerT, cost_bind, cost_pure, add_zero]
  exact g2

/-- **Nothing changes for the term** until the key `b'`. -/
theorem Flat.Is.wait' (h : c.Is X ext Φ Sc V a b N n κ) {b' : ℕ} (hb : b ≤ b') (hV : ∀ k v, b < k → k ≤ b' → V b v → V k v) (hΦ : ∀ k, b < k → k ≤ b' → ∀ i x, X.left.Feas i x → Φ k i x = Φ b i x) : c.Is X ext Φ Sc V a b' N n κ :=
  KeyLine.wait h hb fun x hx k k1 k2 => ⟨hV k x.v k1 k2 hx.1, hx.2.congr (hΦ k k1 k2)⟩

/-- **The birth**: `≲ need + 1`, no summand for the names. -/
theorem flatBirth_is' {P : Price} (hP : FlatPickGood P) (hκ : P.unit n κ ≤ κ' ∧ κ ≤ κ') {v : ℕ} {Z : List Point} {lo : ℤ → ℤ} {f r : Entry} {low : ℤ → Steps ℤ} {pts : Steps (List Point)} (hF : FlatFacts X α β Z (Sc v) n) (hN : FlatNames X (Φ a) lo Λ ext n) (hV : V a v)
    (h1 : f.Reads X.left (Φ a) κ) (h2 : r.Reads (Slab.half X) (Sc v) κ) (h3 : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (low i).val = lo i ∧ (low i).cost ≤ κ) (h4 : ¬ X.x₁ ≤ X.p₀ → pts.val = Z ∧ pts.cost ≤ κ * (Z.length + 1)) :
    let c := flatBirthT N a v X f low r pts ext
    c.val.Is X ext Φ Sc V a a N n κ' ∧ (c.val.L.size = 0 ∧ c.val.ref = v) ∧ c.cost ≤ P.unit n κ * (flatNeed X Z (Sc v) + 1) + Log.price.1.unit N 0 := by
  obtain ⟨⟨x1, x2⟩, x3⟩ := flatVer_is (v := v) hP hκ hF hN h1 h2 h3 h4
  set x := flatVerT v X f low r pts ext with ex
  obtain ⟨p1, p2, p3⟩ := KeyLine.start (H := fun k x => V k x.v ∧ x.Is X ext (Φ k) (Sc x.v) n κ') N a (x := x.val) ⟨by rw [x1]; exact hV, by rw [x1]; exact x2⟩
  have ev : (flatBirthT N a v X f low r pts ext).val = ⟨(Log.start N a x.val).val⟩ := by simp only [flatBirthT, val_bind, val_pure, ← ex]
  have ec : (flatBirthT N a v X f low r pts ext).cost = x.cost + (Log.start N a x.val).cost := by simp only [flatBirthT, cost_bind, cost_pure, add_zero, ← ex]
  intro c
  show (flatBirthT N a v X f low r pts ext).val.Is X ext Φ Sc V a a N n κ' ∧ _ ∧ (flatBirthT N a v X f low r pts ext).cost ≤ _
  simp only [c, ev, ec]
  exact ⟨p1, ⟨p2, by simp only [Flat.ref, top_start, Option.map_some, Option.getD_some, x1]⟩, Nat.add_le_add x3 p3⟩

/-- **An event in the span** at the key `s`: the version in use stays if its reference is not older, otherwise a new one at the latest reference. -/
theorem Flat.Is.move' {P : Price} (hP : FlatPickGood P) (hκ : P.unit n κ ≤ κ' ∧ κ ≤ κ') (h : c.Is X ext Φ Sc V a b N n κ') {s v : ℕ} (hs : b < s) (room : c.L.size < N) (hV : ∀ k u, b < k → k < s → V b u → V k u) (hΦ : ∀ k, b < k → k ≤ s → ∀ i x, X.left.Feas i x → Φ k i x = Φ b i x)
    {last : Steps ℕ} (hl : last.val = v ∧ last.cost ≤ κ) (new : V s v) (keep : ∀ u, V b u → v ≤ u → V s u) {Z : List Point} {lo : ℤ → ℤ} {f : Entry} {r : ℕ → Entry} {low : ℤ → Steps ℤ} {pts : ℕ → Steps (List Point)} (hF : FlatFacts X α β Z (Sc v) n)
    (hN : FlatNames X (Φ b) lo Λ ext n) (h1 : f.Reads X.left (Φ b) κ) (h2 : (r v).Reads (Slab.half X) (Sc v) κ) (h3 : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (low i).val = lo i ∧ (low i).cost ≤ κ) (h4 : ¬ X.x₁ ≤ X.p₀ → (pts v).val = Z ∧ (pts v).cost ≤ κ * (Z.length + 1)) :
    let r := c.moveT s last f low r pts ext
    r.val.Is X ext Φ Sc V a s N n κ' ∧ (r.val.L.size ≤ c.L.size + 1 ∧ r.val.ref = max v c.ref) ∧
      r.cost ≤ κ + 2 * Log.price.1.unit N 0 + if c.ref < v then P.unit n κ * (flatNeed X Z (Sc v) + 1) else 0 := by
  obtain ⟨x, t1, ⟨t2, t3⟩, t4⟩ := KeyLine.top h
  have er : c.ref = x.v := by simp only [Flat.ref, t1, Option.map_some, Option.getD_some]
  by_cases q : v ≤ x.v
  · have e : (c.moveT s last f low r pts ext).val = c ∧ (c.moveT s last f low r pts ext).cost = c.L.top.cost + last.cost := by
      simp only [Flat.moveT, val_bind, cost_bind, t1, hl.1, if_pos q, val_pure, cost_pure, add_zero, and_self]
    intro r'
    simp only [r', e.1, e.2]
    refine ⟨KeyLine.stay h hs.le fun y y1 y2 k k1 k2 => ⟨?_, y2.2.congr (hΦ k k1 k2)⟩, ⟨Nat.le_succ _, by rw [er]; exact (max_eq_right q).symm⟩, by have := hl.2; omega⟩
    rcases k2.eq_or_lt with rfl | k3
    · rw [t1] at y1
      obtain rfl := Option.some.inj y1
      exact keep _ y2.1 q
    · exact hV k _ k1 k3 y2.1
  · obtain ⟨⟨x1, x2⟩, x3⟩ := flatVer_is (v := v) hP hκ hF hN h1 h2 h3 h4
    set y := flatVerT v X f low (r v) (pts v) ext with ey
    have e : (c.moveT s last f low r pts ext).val = ⟨(c.L.push s y.val).val⟩ ∧ (c.moveT s last f low r pts ext).cost = c.L.top.cost + (last.cost + (y.cost + (c.L.push s y.val).cost)) := by
      simp only [Flat.moveT, val_bind, cost_bind, t1, hl.1, if_neg q, val_pure, cost_pure, add_zero, t3.axes, ← ey, and_self]
    obtain ⟨p1, p2, p3⟩ := KeyLine.push h (x := y.val) hs ⟨by rw [x1]; exact new, by rw [x1]; exact x2.congr (hΦ s hs le_rfl)⟩ (fun z hz k k1 k2 => ⟨hV k _ k1 k2 hz.1, hz.2.congr (hΦ k k1 k2.le)⟩) room
    intro r'
    simp only [r', e.1, e.2]
    refine ⟨p1, ⟨p2.le, ?_⟩, ?_⟩
    · rw [er, max_eq_left (by omega)]
      simp only [Flat.ref, KeyLine.top_push h hs room, Option.map_some, Option.getD_some, x1]
    · rw [er, if_pos (by omega)]
      have := hl.2
      omega

/-- **A new family** at the key `s`: `≲ 1 + u₀` for the changes that cut the term. -/
theorem Flat.Is.feed' {P : Price} (hP : JointGood P) (h : c.Is X ext Φ Sc V a b N n κ) {s : ℕ} (hs : b < s) (room : c.L.size < N) (hV : ∀ k u, b < k → k ≤ s → V b u → V k u) (hΦ : ∀ k, b < k → k < s → ∀ i x, X.left.Feas i x → Φ k i x = Φ b i x)
    {f f' : Entry} {U : List Shift} (h1 : f.Reads X.left (Φ b) κ) (h1' : f'.Reads X.left (Φ s) κ) (hr : Rising X.left (Φ s)) (hU : ∀ u ∈ U, X.i₀ ≤ u.1 ∧ u.1 ≤ X.i₁) (hf : ∀ i x, X.left.Feas i x → Φ s i x = Φ b i x + nameLine U i x) :
    let r := c.feedT s f' U
    r.val.Is X ext Φ Sc V a s N n κ ∧ (r.val.L.size = c.L.size + 1 ∧ r.val.ref = c.ref) ∧ r.cost ≤ P.unit n κ * (U.length + 1) + 2 * Log.price.1.unit N 0 := by
  obtain ⟨x, t1, ⟨t2, t3⟩, t4⟩ := KeyLine.top h
  obtain ⟨f₀, hX, g1, g2, g3, g4, g5⟩ := t3.own
  obtain ⟨j1, j2⟩ := ((hP n κ X x.pick f₀ _ hX g1 g2 g3).2 x.J (Φ b) _ f x.a g5 g4 g3 h1 t3.read).2 (Φ s) (beyond ext (Sc x.v)) f' x.a U [] hU (by simp) hr g3 h1' t3.read hf fun _ _ _ => by simp [nameLine]
  set J := jointSetT x.pick X f' x.a x.J U [] with eJ
  have e : (c.feedT s f' U).val = ⟨(c.L.push s { x with J := J.val }).val⟩ ∧ (c.feedT s f' U).cost = c.L.top.cost + (J.cost + (c.L.push s { x with J := J.val }).cost) := by
    simp only [Flat.feedT, val_bind, cost_bind, t1, val_pure, cost_pure, add_zero, t3.axes, ← eJ, and_self]
  obtain ⟨p1, p2, p3⟩ := KeyLine.push h (x := { x with J := J.val }) hs ⟨hV s _ hs le_rfl t2, ⟨t3.axes, t3.read, f₀, hX, g1, g2, g3, hr, j1⟩⟩ (fun z hz k k1 k2 => ⟨hV k _ k1 k2.le hz.1, hz.2.congr (hΦ k k1 k2)⟩) room
  intro r'
  simp only [r', e.1, e.2]
  refine ⟨p1, ⟨p2, ?_⟩, ?_⟩
  · simp only [Flat.ref, KeyLine.top_push h hs room, t1, Option.map_some, Option.getD_some]
  · simp only [List.length_nil, add_zero] at j2
    omega

end RangeLIS.Curve.Quest
