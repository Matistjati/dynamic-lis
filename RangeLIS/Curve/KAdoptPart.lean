import RangeLIS.Curve.KAdoptLayer
import RangeLIS.Curve.KPickReads
import RangeLIS.Curve.THAdopt

/-!
# D4, one adoption of a layer: **`Layer.Good.adopt`**

**Paper:** `lem:high-step`.

Both legs move (`Moving.adopt`), then the four edge trees of T2 for the new profiles (`adopt_trees`, `adopt_price`).  With `E ≥ names (ℓ + 1) + #roles + 1` for both legs and `G = H + 1 + Φ` the price is `layC · E G`: "`A ≲ (1 + S + r) H + r (1 + J_i + F) (H + max P'_G)`", (30).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B D K κ Φ nn v E : ℕ} {T T' : ℕ → ℕ} {N N' : Num} {I : Place} {q : Plot} {L : Layer A}

/-- The two flanks and the span of the cell. -/
theorem Layer.Good.sides (g : L.Good Z W p k κ₀ B κ I q T D) (hS : Site W I N q v) (two : Bool) : let F := L.side two
    F.J.D₀ = q.D ∧ (∀ u t, (F.J.own W u t).length = ((home I q).own W u t).length) ∧ (∀ t, F.J.loc W t = (home I q).loc W t) ∧ (F.n₁ + 1 - F.n₀).toNat = L.lay.ps.size ∧ F.c₀ ≤ F.c₁ := by
  have last : L.lay.last = (L.lay.ps.size : ℤ) - 1 := rfl
  have J2 : L.two.J = home I q := by rw [g.linked.two.1, hS.fix]; rfl
  have J1 : L.one.J = (home I q).turn W := by rw [g.linked.one.1, hS.fix]; rfl
  have box := hS.box.1
  cases two
  · obtain ⟨-, ⟨n0, n1⟩, ⟨c0, c1⟩, -⟩ := g.linked.one
    show L.one.J.D₀ = _ ∧ (∀ u t, (L.one.J.own W u t).length = _) ∧ (∀ t, L.one.J.loc W t = _) ∧ (L.one.n₁ + 1 - L.one.n₀).toNat = _ ∧ L.one.c₀ ≤ L.one.c₁
    rw [J1, n0, n1, c0, c1]
    exact ⟨rfl, fun u t => Place.own_turn W _ u t, fun t => loc_turn, by omega, by omega⟩
  · obtain ⟨-, ⟨n0, n1⟩, ⟨c0, c1⟩, -⟩ := g.linked.two
    show L.two.J.D₀ = _ ∧ (∀ u t, (L.two.J.own W u t).length = _) ∧ (∀ t, L.two.J.loc W t = _) ∧ (L.two.n₁ + 1 - L.two.n₀).toNat = _ ∧ L.two.c₀ ≤ L.two.c₁
    rw [J2, n0, n1, c0, c1]
    exact ⟨rfl, fun _ _ => rfl, fun _ => rfl, by omega, by omega⟩

/-- The factor of (30) for one layer. -/
noncomputable def layC (B n nn K κ₀ : ℕ) : ℕ := 2 * adoptC B n nn K + 6 * (idxC n + 1) + 4 * (edgeTreeGood.1.unit n (κ₀ + 1) + 9) + Log.price.1.unit n 0

set_option maxHeartbeats 1000000 in
/-- **One adoption of a layer.** -/
theorem Layer.Good.adopt (g : L.Good Z W p k κ₀ B κ I q T D) (hS : Site W I N q v) (hW : W.Ok B)
    (M : ∀ two, Moving Z W p k κ₀ B q.fx.N.F D K κ q.p Φ nn q.fx.b (L.side two) T T' N' q.fx.N) (hκ : idxC W.n ≤ κ) (hH : ((home I q).own W (T L.two.log.size) D).length = q.per) (hn : q.per ≤ W.n)
    (hE : ∀ two, (Moving.names (L.side two)).length * ((L.side two).net.width + (L.side two).m * q.fx.N.F + 1) + (L.side two).net.roles.length + 1 ≤ E) : let r := L.adoptT q.fx q.dom D
    r.val.Good Z W p k κ₀ B κ I q T' D ∧ (r.val.lay = L.lay ∧ r.val.two.log.size = L.two.log.size + 1) ∧ (∀ X, L.Bill Z W p k κ₀ T D X → r.val.Bill Z W p k κ₀ T' D X) ∧ r.cost ≤ layC B W.n nn K κ₀ * (E * (q.per + 1 + Φ)) := by
  intro r
  have en : q.fx.sd.n = W.n := by rw [hS.fix]; rfl
  have eI : q.fx.I = I := by rw [hS.fix]
  obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := hS.box
  have lab := hS.place.labels
  have sz := g.size
  have ls : 0 ≤ L.lay.last ∧ L.lay.last ≤ W.n := by
    have h1 := g.lay.some; have h2 := g.lay.few
    have : L.lay.last = (L.lay.ps.size : ℤ) - 1 := rfl
    omega
  have s1 := g.sides hS false
  have s2 := g.sides hS true
  have own1 : (L.one.J.own W (T L.one.log.size) D).length = q.per := by
    have := s1.2.1 (T L.one.log.size) D
    rw [sz] at this ⊢; exact this.trans hH
  have own2 : (L.two.J.own W (T L.two.log.size) D).length = q.per := (s2.2.1 _ _).trans hH
  have nm1 : (Moving.names L.one).length = L.lay.ps.size := (Moving.names_length _).trans s1.2.2.2.1
  have nm2 : (Moving.names L.two).length = L.lay.ps.size := (Moving.names_length _).trans s2.2.2.2.1
  have m1 : Moving Z W p k κ₀ B q.fx.N.F D K κ q.p Φ nn q.fx.b L.one T T' N' q.fx.N := M false
  have m2 : Moving Z W p k κ₀ B q.fx.N.F D K κ q.p Φ nn q.fx.b L.two T T' N' q.fx.N := M true
  -- the legs
  obtain ⟨ix1, hx1⟩ : ∃ ix : List Shift → Steps RectIndex, ix = fun V => (do let R ← Little.rectsA V; rectsT q.dom.r₁ q.dom.r₂ 0 L.lay.last R) := ⟨_, rfl⟩
  obtain ⟨ix2, hx2⟩ : ∃ ix : List Shift → Steps RectIndex, ix = fun V => (do let R ← Little.rectsC V; rectsT 0 L.lay.last q.dom.c₁ q.dom.c₂ R) := ⟨_, rfl⟩
  obtain ⟨y₁, Q₁, e1, g1, o1, l1, i1, ⟨v1, v2, v3⟩, c1⟩ := m1.adopt (turned_one q.fx.sd.n) ix1
  obtain ⟨y₂, Q₂, e2, g2, o2, l2, i2, ⟨w1, w2, w3⟩, c2⟩ := m2.adopt turned_two ix2
  have r1 : r.val.one = (L.one.adoptT q.fx.b D (fun i P => (-i, q.fx.sd.n - P.2.1, q.fx.sd.n - P.1, P.2.2)) ix1).val := by rw [hx1]; rfl
  have r2 : r.val.two = (L.two.adoptT q.fx.b D (fun i P => (i, P)) ix2).val := by rw [hx2]; rfl
  have rl : r.val.lay = L.lay := rfl
  rw [← r1] at e1 g1 o1 l1
  rw [← r2] at e2 g2 o2 l2
  rw [own1, nm1] at v2
  rw [own2, nm2] at w2
  have few := g.lay.few
  have len : L.lay.ps.size * (2 * q.per + 1) ≤ W.n * (2 * W.n + 1) := Nat.mul_le_mul few (by omega)
  have wide : L.lay.ps.size * (2 * q.per + 1) ≤ 4 * (L.lay.ps.size * (q.per + 1)) := by nlinarith [Nat.zero_le (L.lay.ps.size * q.per)]
  have t1 := line_one hS hW g v3
  have t2 := line_two hS hW g w3
  have x1 := index_one (V := y₁.V) (M := fun a b => L.true_ W I q false D a b - L.true_ W I q false (T L.one.log.size) a b) ls ⟨b1, by omega⟩ (fun u hu => (v1 u hu).2) (v2.trans len) fun a b f => by beta_reduce; rw [t1 a b f]; ring
  have x2 := index_two (V := y₂.V) (M := fun a b => L.true_ W I q true D a b - L.true_ W I q true (T L.two.log.size) a b) ls ⟨b3, by omega⟩ (fun u hu => (w1 u hu).2) (w2.trans len) fun a b f => by beta_reduce; rw [t2 a b f]; ring
  rw [show (do let R ← Little.rectsA y₁.V; rectsT q.dom.r₁ q.dom.r₂ 0 L.lay.last R : Steps RectIndex) = ix1 y₁.V by rw [hx1]] at x1
  rw [show (do let R ← Little.rectsC y₂.V; rectsT 0 L.lay.last q.dom.c₁ q.dom.c₂ R : Steps RectIndex) = ix2 y₂.V by rw [hx2]] at x2
  have z1 : r.val.one.log = (L.one.log.push D y₁).val := by rw [e1]
  have z2 : r.val.two.log = (L.two.log.push D y₂).val := by rw [e2]
  have n1 : r.val.one.log.size = L.one.log.size + 1 := by rw [z1]; rfl
  have n2 : r.val.two.log.size = L.two.log.size + 1 := by rw [z2]; rfl
  have tr := g.trees
  have ts : L.trees.size = L.two.log.size := tr.size.2.symm
  have new := m2.new
  have tr' := (adopt_trees (D := D) tr m2.mono (by rw [ts]; exact m2.old) (by rw [ts]; exact new.1) (by rw [ts, en]; exact new.2.2)).1
  have good : r.val.Good Z W p k κ₀ B κ I q T' D := by
    refine ⟨g.pick, g.lay, g.stay, ⟨?_, ?_⟩, fun two => ?_, by rw [n1, n2, sz], fun two => ?_, tr'⟩
    · rw [e2]; exact g.linked.two
    · rw [e1]; exact g.linked.one
    · cases two
      · exact ⟨g1, o1⟩
      · exact ⟨g2, o2⟩
    · cases two
      · refine Layer.Moved.push (L := L) (two := false) (y := y₁) (g.moved false) rl z1 m1.new.2.2 m1.mono m1.old m1.new.1 (fun u hu => ⟨?_, (v1 u hu).2⟩) (v2.trans wide) t1 ⟨_, i1, fun Q hQ => ⟨(x1.1 Q hQ).1, (x1.1 Q hQ).2.trans hκ⟩⟩
        obtain ⟨⟨i, a, b⟩, -⟩ := v1 u hu
        obtain ⟨-, ⟨n0, n1⟩, -⟩ := g.linked.one
        rw [b]; omega
      · refine Layer.Moved.push (L := L) (two := true) (y := y₂) (g.moved true) rl z2 m2.new.2.2 m2.mono m2.old m2.new.1 (fun u hu => ⟨?_, (w1 u hu).2⟩) (w2.trans wide) t2 ⟨_, i2, fun Q hQ => ⟨(x2.1 Q hQ).1, (x2.1 Q hQ).2.trans hκ⟩⟩
        obtain ⟨⟨i, a, b⟩, -⟩ := w1 u hu
        obtain ⟨-, ⟨n0, n1⟩, -⟩ := g.linked.two
        rw [b]; dsimp only [id]; omega
  refine ⟨good, ⟨rl, n2⟩, fun X hX => ?_, ?_⟩
  · obtain ⟨a, b, h1, h2, h3⟩ := hX
    exact ⟨a, b, l1 a h1, l2 b h2, h3⟩
  · -- the price
    have rd := good.reads hS hW (m := L.two.log.size + 1) new.1.le
    rw [new.1] at rd
    have pr := adopt_price edgeTreeGood.2 (tr.redate m2.mono (by rw [ts]; exact m2.old)) (by rw [ts]; exact new.1) (by rw [ts, en]; exact new.2.2) (by rw [eI, en]; exact g.lay) (by rw [eI, en]; exact hS.sized hW) (Z := row W I q D) (by rw [eI]; exact row_pts hW D) rd
    rw [← hx1, ← hx2, en] at pr
    have h1 := hE false
    have h2 := hE true
    change (Moving.names L.one).length * (L.one.net.width + L.one.m * q.fx.N.F + 1) + L.one.net.roles.length + 1 ≤ E at h1
    change (Moving.names L.two).length * (L.two.net.width + L.two.m * q.fx.N.F + 1) + L.two.net.roles.length + 1 ≤ E at h2
    rw [own1, en] at c1
    rw [own2] at c2
    obtain ⟨G, hG⟩ : ∃ G, G = q.per + 1 + Φ := ⟨_, rfl⟩
    rw [← hG] at c1 c2 ⊢
    have pn : L.lay.ps.size + 1 ≤ E := by
      have : L.lay.ps.size ≤ L.lay.ps.size * (L.one.net.width + L.one.m * q.fx.N.F + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      rw [nm1] at h1; omega
    have a1 := c1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right G h1)) _)
    have a2 := c2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right G h2)) _)
    have big : L.lay.ps.size * (2 * q.per + 1) + 1 ≤ 3 * (E * G) := by
      calc _ ≤ (L.lay.ps.size + 1) * (3 * G) := by nlinarith [Nat.zero_le (L.lay.ps.size * Φ), Nat.zero_le (L.lay.ps.size * q.per)]
        _ ≤ E * (3 * G) := Nat.mul_le_mul_right _ pn
        _ = _ := by ring
    have a3 : (ix1 y₁.V).cost ≤ (idxC W.n + 1) * (3 * (E * G)) := x1.2.trans (Nat.mul_le_mul_left _ (by omega))
    have a4 : (ix2 y₂.V).cost ≤ (idxC W.n + 1) * (3 * (E * G)) := x2.2.trans (Nat.mul_le_mul_left _ (by omega))
    have eg : E ≤ E * G := Nat.le_mul_of_pos_right _ (by omega)
    have a5 : 4 * ((edgeTreeGood.1.unit W.n (κ₀ + 1) + 9) * (L.lay.ps.size + 1)) ≤ 4 * ((edgeTreeGood.1.unit W.n (κ₀ + 1) + 9) * (E * G)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pn.trans eg))
    have a6 : Log.price.1.unit W.n 0 ≤ Log.price.1.unit W.n 0 * (E * G) := Nat.le_mul_of_pos_right _ (by omega)
    have e : layC B W.n nn K κ₀ * (E * G) = 2 * (adoptC B W.n nn K * (E * G)) + 2 * ((idxC W.n + 1) * (3 * (E * G))) + 4 * ((edgeTreeGood.1.unit W.n (κ₀ + 1) + 9) * (E * G)) + Log.price.1.unit W.n 0 * (E * G) := by unfold layC; ring
    rw [e]
    have pr' : r.cost ≤ _ := pr
    omega

end RangeLIS.Curve.Ind.Tall
