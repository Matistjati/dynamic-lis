import RangeLIS.Curve.KGrabCatch
import RangeLIS.Curve.QHLeg
import RangeLIS.Curve.KBillOk

/-!
# D4, (30): a private capture of a layer costs `≲ S y`

**Paper:** `lem:high-step`.

**`grabOk : PicksOk B → GrabOk B`**.  Of `PicksOk` only (23) is used, `r V ≲ S` for the pivots of a layer.

| text | here |
|---|---|
| (28) "`r (1 + J_i + F) ≲ S`": all sources with all groups on their ways | `way_le` |
| (30) "`A ≲ (1+S+r) H + r (1+J_i+F)(H + max P'_G) ≲ S y`", for a capture without the index and the solvers | `flank_cost`, `Layer.Good.grab_side` |
| both legs, extended | `Layer.Good.grab` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.BelowHalf.Store (tableGood vecGood)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Net (Role)
open DynLIS.CubeOuter (lg)
open Steps

theorem sum_scaled {α : Type} {f : α → ℕ} {c M : ℕ} : ∀ L : List α, (∀ a ∈ L, f a * c ≤ M) → (L.map f).sum * c ≤ L.length * M
  | [], _ => by simp
  | a :: L, h => by
    have h1 := h a List.mem_cons_self
    have h2 := sum_scaled L fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]; omega

/-- **(28)**: `r` sources with at most `ℓ` groups each. -/
theorem way_le {r ℓ w m B F G v S K₀ : ℕ} (hℓ : ℓ = w + m * F) (hw : w ≤ 8 * G) (hm : m ≤ B + 1) (h1 : G + F ≤ 2 * v) (h2 : 1 ≤ v) (hr : r * v ≤ K₀ * S) : r * (ℓ + 1) ≤ (2 * B + 17) * K₀ * S := by
  have a : ℓ + 1 ≤ (2 * B + 17) * v := by
    have : m * F ≤ (B + 1) * F := Nat.mul_le_mul_right _ hm
    have : (B + 1) * F + (B + 1) * G ≤ (B + 1) * (2 * v) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have e : (B + 1) * (2 * v) + 15 * v = (2 * B + 17) * v := by ring
    have : (B + 1) * G = B * G + G := by ring
    have : 0 ≤ B * G := Nat.zero_le _
    omega
  calc r * (ℓ + 1) ≤ r * ((2 * B + 17) * v) := Nat.mul_le_mul_left _ a
    _ = (2 * B + 17) * (r * v) := by ring
    _ ≤ (2 * B + 17) * (K₀ * S) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

/-- **(30) for one leg**, multiplied out.  `f j`: the sum over the way of the name `j`. -/
theorem flank_cost {A s τ V U φ r ℓ H S P C : ℕ} {f : ℕ → ℕ} (hS : 1 ≤ S) (hP : S ^ 2 ≤ P) (hH : (H + 1) * S ^ 2 ≤ 3 * P) (hf : ∀ j, f j * S ^ 2 ≤ ℓ * (φ * P)) (hr : r * (ℓ + 1) ≤ C * S)
    (hA : A ≤ s + (τ + 2 * r + 2) + (((List.range r).map fun j => U * f j + ℓ + 3).sum + r * (ℓ + 1 + 2 * V + (2 * V + 1) * (2 * H + 1) + τ + 3) + 1)) :
    A * S ≤ (C * (U * φ + 14 * V + τ + 17) + s + τ + 3) * P := by
  have hS2 : 1 ≤ S ^ 2 := Nat.pow_pos hS
  have h1 : ((List.range r).map fun j => U * f j + ℓ + 3).sum * S ^ 2 ≤ r * ((U * (ℓ * φ) + ℓ + 3) * P) := by
    have := sum_scaled (f := fun j => U * f j + ℓ + 3) (c := S ^ 2) (M := (U * (ℓ * φ) + ℓ + 3) * P) (List.range r) fun j _ => by
      calc (U * f j + ℓ + 3) * S ^ 2 = U * (f j * S ^ 2) + (ℓ + 3) * S ^ 2 := by ring
        _ ≤ U * (ℓ * (φ * P)) + (ℓ + 3) * P := Nat.add_le_add (Nat.mul_le_mul_left _ (hf j)) (Nat.mul_le_mul_left _ hP)
        _ = _ := by ring
    rwa [List.length_range] at this
  have h2 : (ℓ + 1 + 2 * V + (2 * V + 1) * (2 * H + 1) + τ + 3) * S ^ 2 ≤ (ℓ + 14 * V + τ + 10) * P := by
    have : (2 * H + 1) * S ^ 2 ≤ 6 * P := by nlinarith
    calc _ = (ℓ + 2 * V + τ + 4) * S ^ 2 + (2 * V + 1) * ((2 * H + 1) * S ^ 2) := by ring
      _ ≤ (ℓ + 2 * V + τ + 4) * P + (2 * V + 1) * (6 * P) := Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ this)
      _ = _ := by ring
  refine Nat.le_of_mul_le_mul_right ?_ hS
  calc A * S * S = A * S ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hA
    _ = (s + τ + 3) * S ^ 2 + r * (2 * S ^ 2) + ((List.range r).map fun j => U * f j + ℓ + 3).sum * S ^ 2 + r * ((ℓ + 1 + 2 * V + (2 * V + 1) * (2 * H + 1) + τ + 3) * S ^ 2) := by ring
    _ ≤ (s + τ + 3) * P + r * (2 * P) + r * ((U * (ℓ * φ) + ℓ + 3) * P) + r * ((ℓ + 14 * V + τ + 10) * P) := by gcongr
    _ = (s + τ + 3) * P + r * (U * (ℓ * φ) + 2 * ℓ + 14 * V + τ + 15) * P := by ring
    _ ≤ (s + τ + 3) * P + r * ((ℓ + 1) * (U * φ + 14 * V + τ + 17)) * P := by gcongr; nlinarith [Nat.zero_le (ℓ * V), Nat.zero_le (ℓ * τ), Nat.zero_le (U * φ)]
    _ = (s + τ + 3) * P + (r * (ℓ + 1)) * (U * φ + 14 * V + τ + 17) * P := by ring
    _ ≤ (s + τ + 3) * (P * S) + (C * S) * (U * φ + 14 * V + τ + 17) * P := by gcongr; exact Nat.le_mul_of_pos_right _ hS
    _ = _ := by ring

/-- The constant of (30) for one leg. -/
noncomputable def capC (B n K₀ K κ₀ : ℕ) : ℕ :=
  (2 * B + 17) * K₀ * (Pass.legGood.1.unit (2 ^ bits n) 0 * (3 * ((K + tableGood.1.unit (16 * n) 0 + κ₀ + 1) * (K + 1)) + 2 * K ^ 4) + 14 * vecGood.1.unit n 0 + tableGood.1.unit n 0 + 17) +
    2 * Little.Log.price.1.unit n 0 + tableGood.1.unit n 0 + 3

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B K K₀ κ : ℕ} {L : Layer A} {N : Num} {I : Place} {q : Plot} {now : ℕ}

/-- What both sides of a layer have in common. -/
theorem Layer.Good.side_facts (h : L.Good Z W p k κ₀ B κ I q (tms W I q) now) (hS : Site W I N q now) (two : Bool) : let F := L.side two
    F.J.D₀ = q.D ∧ (∀ u t, (F.J.own W u t).length = ((home I q).own W u t).length) ∧ (∀ t, F.J.loc W t = (home I q).loc W t) ∧ (F.n₁ + 1 - F.n₀).toNat = L.lay.ps.size := by
  have last : L.lay.last = (L.lay.ps.size : ℤ) - 1 := rfl
  have J2 : L.two.J = home I q := by rw [h.linked.two.1, hS.fix]; rfl
  have J1 : L.one.J = (home I q).turn W := by rw [h.linked.one.1, hS.fix]; rfl
  cases two
  · obtain ⟨-, ⟨n0, n1⟩, -⟩ := h.linked.one
    show L.one.J.D₀ = _ ∧ (∀ u t, (L.one.J.own W u t).length = _) ∧ (∀ t, L.one.J.loc W t = _) ∧ (L.one.n₁ + 1 - L.one.n₀).toNat = _
    rw [J1, n0, n1]
    exact ⟨rfl, fun u t => Place.own_turn W _ u t, fun t => loc_turn, by omega⟩
  · obtain ⟨-, ⟨n0, n1⟩, -⟩ := h.linked.two
    show L.two.J.D₀ = _ ∧ (∀ u t, (L.two.J.own W u t).length = _) ∧ (∀ t, L.two.J.loc W t = _) ∧ (L.two.n₁ + 1 - L.two.n₀).toNat = _
    rw [J2, n0, n1]
    exact ⟨rfl, fun _ _ => rfl, fun _ => rfl, by omega⟩

/-- **(30) for one leg at the date `t`.** -/
theorem Layer.Good.grab_side (h : L.Good Z W p k κ₀ B κ I q (tms W I q) now) (hS : Site W I N q now) (hW : W.Ok B) (hn : W.n = p.n) (H : Holds B p (p.num k.2) k κ₀ K A Z)
    (hN : N.S = p.S ∧ N.F = p.F) (h1 : 1 ≤ p.S) (hF : 1 ≤ p.F) (hG : 1 ≤ N.G ∧ 4 * N.G ≤ N.S) (hV : N.G + p.F ≤ 2 * N.V ∧ 1 ≤ N.V) (hJ : p.F ^ 3 * p.J k.2 ≤ N.G) (hr : L.lay.ps.size * N.V ≤ K₀ * N.S)
    {t : ℕ} (h0 : q.D ≤ t) (ht : t ≤ now) (two : Bool) : let F := L.side two; let R := F.grabT (bits W.n) t
    (∀ i x, F.n₀ ≤ i → i ≤ F.n₁ → (F.at_ i).2 ≤ x → x ≤ F.J.e → (R.val i x).val = F.kept W t F.J.b i x ∧ (R.val i x).cost ≤ grabC W.n κ₀) ∧ R.cost * N.S ≤ capC B W.n K₀ K κ₀ * q.p := by
  dsimp only
  obtain ⟨g, o⟩ := h.legs two
  obtain ⟨d0, own, loc, size⟩ := h.side_facts hS two
  have es := hS.dates.2.2
  obtain ⟨scr, hT⟩ := g.team hW hn H
  obtain ⟨m, wi, next, s1, s2⟩ := g.since (d0.trans_le h0) ht
  have big := two_bits W.n
  have lab := g.place.1.labels
  have hb : (L.side two).J.e - (L.side two).J.d < 2 ^ bits W.n ∧ bits W.n ≤ lg (2 ^ bits W.n) + 1 := by
    refine ⟨?_, ?_⟩
    · have : ((8 * W.n + 8 : ℕ) : ℤ) < ((2 ^ bits W.n : ℕ) : ℤ) := by exact_mod_cast big
      push_cast at this; omega
    · have : bits W.n ≤ Nat.log 2 (2 ^ bits W.n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact (this.trans (Nat.le_succ _)).trans (Nat.le_succ _)
  obtain ⟨v, c⟩ := g.grab (b := bits W.n) hW hT hb (fun i a b => (o.ways i a b).1) wi s1
  refine ⟨v, ?_⟩
  have l := hS.large.1
  have hP : 1 ≤ q.p := by omega
  have ev : ((L.side two).J.own W (tms W I q m) t).length ≤ q.per := by
    rw [own]; exact events_le (hS.dates.2.1.trans es) wi.since next (ht.trans es)
  have hH : (((L.side two).J.own W (tms W I q m) t).length + 1) * N.S ^ 2 ≤ 3 * q.p := (Nat.mul_le_mul_right _ (Nat.succ_le_succ ev)).trans (per_le hS)
  have o' : (L.side two).Own W N q.p (tms W I q) κ := by have := o; rwa [hS.fix] at this
  have sm : (L.side two).J.D₀ ≤ tms W I q m := by
    rw [← g.dates.1]; obtain ⟨_, l⟩ := g.log; exact l.mono.monotone (Nat.zero_le m)
  have hq : (L.side two).J.loc W now * N.S ≤ q.p := by rw [loc]; exact hS.quota
  have ld : ∀ s, (L.side two).J.D₀ ≤ s → s ≤ now → ∀ r ∈ (L.side two).net.roles, (L.side two).load Z W scr s r * N.S ^ 2 ≤ K ^ 3 * q.p := fun s a b r hr =>
    (L.side two).load_role g hW o' hT hN.1 h1 hF hG hJ hP hq a b hr
  have fan : q.fx.N.F = p.F := by rw [hS.fix]; exact hN.2
  have len := fun i => Pass.Nest.route_length (L.side two).net g.below.1 i
  have net := g.net hW wi.since
  rw [size] at c
  have cnt : ((L.side two).n₁ + 1 - (L.side two).n₀).toNat = L.lay.ps.size := size
  have fa : ∀ j : ℕ, j < L.lay.ps.size → (((L.side two).net.route ((L.side two).n₀ + j)).map ((L.side two).fare Z W scr K (K + tableGood.1.unit (16 * W.n) 0 + κ₀) ((L.side two).J.own W (tms W I q m) t).length (tms W I q m) t)).sum * N.S ^ 2 ≤
      ((L.side two).net.width + (L.side two).m * q.fx.N.F) * ((3 * ((K + tableGood.1.unit (16 * W.n) 0 + κ₀ + 1) * (K + 1)) + 2 * K ^ 4) * q.p) := fun j hj => by
    refine (sum_scaled _ fun r hr => ?_).trans (Nat.mul_le_mul_right _ (len _))
    have j1 : (L.side two).n₀ ≤ (L.side two).n₀ + (j : ℤ) := by omega
    have j2 : (L.side two).n₀ + (j : ℤ) ≤ (L.side two).n₁ := by omega
    have mem := ((net.whole ((L.side two).n₀ + j) j1 j2 r).1 hr).1
    have a1 := ld _ sm (wi.since.trans ht) r mem
    have a2 := ld _ (d0.trans_le h0) ht r mem
    unfold Flank.fare
    calc _ = (K + tableGood.1.unit (16 * W.n) 0 + κ₀ + 1) * (K + 1) * ((((L.side two).J.own W (tms W I q m) t).length + 1) * N.S ^ 2) + K * ((L.side two).load Z W scr (tms W I q m) r * N.S ^ 2 + (L.side two).load Z W scr t r * N.S ^ 2) := by ring
      _ ≤ (K + tableGood.1.unit (16 * W.n) 0 + κ₀ + 1) * (K + 1) * (3 * q.p) + K * (K ^ 3 * q.p + K ^ 3 * q.p) := by gcongr
      _ = _ := by ring
  have way := way_le (r := L.lay.ps.size) (ℓ := (L.side two).net.width + (L.side two).m * q.fx.N.F) (w := (L.side two).net.width) (m := (L.side two).m) (B := B) (F := p.F) (G := N.G) (by rw [fan]) o'.wide.1 g.sizes.1.2 hV.1 hV.2 hr
  -- the sum only sees names in range
  set f : ℕ → ℕ := fun j => if j < L.lay.ps.size then (((L.side two).net.route ((L.side two).n₀ + j)).map ((L.side two).fare Z W scr K (K + tableGood.1.unit (16 * W.n) 0 + κ₀) ((L.side two).J.own W (tms W I q m) t).length (tms W I q m) t)).sum else 0 with hf
  have c' := flank_cost (A := ((L.side two).grabT (bits W.n) t).cost) (s := ((L.side two).sinceT t).cost) (τ := tableGood.1.unit W.n 0) (V := vecGood.1.unit W.n 0) (U := Pass.legGood.1.unit (2 ^ bits W.n) 0) (f := f) (r := L.lay.ps.size)
    (by omega) l.le hH (fun j => by
      by_cases a : j < L.lay.ps.size
      · rw [hf]; beta_reduce; rw [if_pos a]; exact fa j a
      · rw [hf]; beta_reduce; rw [if_neg a, Nat.zero_mul]; exact Nat.zero_le _) way (by
      refine c.trans (le_of_eq ?_)
      congr 4
      exact List.map_congr_left fun j hj => by rw [hf]; beta_reduce; rw [if_pos (List.mem_range.1 hj)])
  refine c'.trans (Nat.mul_le_mul_right _ ?_)
  unfold capC
  omega

/-- **(30), the private capture of one layer**: both legs, extended. -/
theorem Layer.Good.grab (h : L.Good Z W p k κ₀ B κ I q (tms W I q) now) (hS : Site W I N q now) (hW : W.Ok B) {t C : ℕ}
    (hs : ∀ two : Bool, let F := L.side two; let R := F.grabT (bits W.n) t
      (∀ i x, F.n₀ ≤ i → i ≤ F.n₁ → (F.at_ i).2 ≤ x → x ≤ F.J.e → (R.val i x).val = F.kept W t F.J.b i x ∧ (R.val i x).cost ≤ grabC W.n κ₀) ∧ R.cost * N.S ≤ C * q.p) :
    let r := L.grabT q.fx t
    r.cost * N.S ≤ 2 * C * q.p ∧ r.val.1.Reads (L.shape q.dom false) (L.true_ W I q false t) (grabC W.n κ₀ + 1) ∧ r.val.2.Reads (L.shape q.dom true) (L.true_ W I q true t) (grabC W.n κ₀ + 1) := by
  intro r
  obtain ⟨v1, c1⟩ := hs false
  obtain ⟨v2, c2⟩ := hs true
  change ∀ i x, L.one.n₀ ≤ i → i ≤ L.one.n₁ → (L.one.at_ i).2 ≤ x → x ≤ L.one.J.e → ((L.one.grabT (bits W.n) t).val i x).val = L.one.kept W t L.one.J.b i x ∧ ((L.one.grabT (bits W.n) t).val i x).cost ≤ grabC W.n κ₀ at v1
  change ∀ i x, L.two.n₀ ≤ i → i ≤ L.two.n₁ → (L.two.at_ i).2 ≤ x → x ≤ L.two.J.e → ((L.two.grabT (bits W.n) t).val i x).val = L.two.kept W t L.two.J.b i x ∧ ((L.two.grabT (bits W.n) t).val i x).cost ≤ grabC W.n κ₀ at v2
  have eb : q.fx.b = bits W.n := by rw [hS.fix]
  have en : (q.fx.sd.n : ℤ) = W.n := by rw [hS.fix]; rfl
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := hS.box
  have ht : ∀ p, L.lay.ht p = (L.lay.pt p).2 := fun _ => rfl
  have rv : r.val = (extA (fun x p => (L.one.grabT (bits W.n) t).val (-p) (W.n - x)) L.lay.htT (slope q.fx), extC (L.two.grabT (bits W.n) t).val L.lay.htT (slope q.fx)) := by
    show (L.grabT q.fx t).val = _
    simp only [Layer.grabT, val_bind, val_pure, eb, en]
  have rc : r.cost = (L.one.grabT (bits W.n) t).cost + (L.two.grabT (bits W.n) t).cost := by
    show (L.grabT q.fx t).cost = _
    simp only [Layer.grabT, cost_bind, cost_pure, eb, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [rc, Nat.add_mul]
    calc _ ≤ C * q.p + C * q.p := Nat.add_le_add c1 c2
      _ = _ := by ring
  · obtain ⟨l1, ⟨l2, l3⟩, -, l4⟩ := h.linked.one
    have J : L.one.J = (home I q).turn W := by rw [l1, hS.fix]; rfl
    rw [rv]
    intro x r f
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := f
    have r0 : 0 ≤ r := f3
    have r1 : r ≤ L.lay.last := Int.lt_add_one_iff.1 f4
    have x0 : q.dom.r₁ ≤ x := f1
    rw [h.true_one hS hW r0 r1 x0]
    simp only [extA, val_bind, cost_bind, Little.Lay.htT, cost_tick, val_pure, cost_pure, ht]
    by_cases c : x ≤ (L.lay.pt r).2
    · have e : (L.one.at_ (-r)).2 = W.n - (L.lay.pt r).2 := by rw [l4 r r0 r1, hS.fix]; rfl
      obtain ⟨a, b⟩ := v1 (-r) (W.n - x) (by omega) (by omega) (by omega) (by rw [J]; show (W.n : ℤ) - x ≤ W.n - q.dom.r₁; omega)
      rw [if_pos c, if_pos c]
      exact ⟨a, by omega⟩
    · rw [if_neg c, if_neg c]
      exact ⟨rfl, by rw [cost_pure]; omega⟩
  · obtain ⟨l1, ⟨l2, l3⟩, -, l4⟩ := h.linked.two
    have J : L.two.J = home I q := by rw [l1, hS.fix]; rfl
    rw [rv]
    intro r j f
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := f
    have r0 : 0 ≤ r := f1
    have r1 : r ≤ L.lay.last := Int.lt_add_one_iff.1 f2
    have j1 : j ≤ q.dom.c₂ := Int.lt_add_one_iff.1 f4
    rw [h.true_two hS hW r0 r1 j1]
    simp only [extC, val_bind, cost_bind, Little.Lay.htT, cost_tick, val_pure, cost_pure, ht]
    by_cases c : (L.lay.pt r).2 ≤ j
    · obtain ⟨a, b⟩ := v2 r j (by omega) (by omega) (by rw [l4 r r0 r1]; exact c) (by rw [J]; exact j1)
      rw [if_pos c, if_pos c]
      exact ⟨a, by omega⟩
    · rw [if_neg c, if_neg c]
      exact ⟨rfl, by rw [cost_pure]; omega⟩

end RangeLIS.Curve.Ind.Tall
