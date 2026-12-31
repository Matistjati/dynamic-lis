import RangeLIS.Curve.GReads

/-!
# One group: all ordinary candidates of one depth (the field `other` of `Reads.Good`)

**Paper:** `lem:group-points`.

Each question of H (request, interval of sites) is cut into one question for every ordinary term with this exit; all questions to one term are answered together (`lowAtT_spec`), and the best answer is taken.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First Legs low sumL sumL_le sumL_const sumL_add sumL_mul sumL_congr sumL_map sumL_flatten le_mx InOrder ask_all)
open RangeLIS.Curve.Pass (Probe)
open DynLIS.CubeOuter (Price lg)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe} {C : Call σ τ} {t : ℕ} {Ds : List (CellS σ τ)}

/-- The value of `bestT`. -/
def BestIs (l : List (ℤ × ℤ)) : Option (ℤ × ℤ) → Prop
  | none => l = []
  | some a => a ∈ l ∧ ∀ b ∈ l, b.1 ≤ a.1 ∧ (b.1 = a.1 → a.2 ≤ b.2)

theorem bestT_spec : ∀ l : List (ℤ × ℤ), BestIs l (Call.bestT l).val ∧ (Call.bestT l).cost = l.length + 1
  | [] => ⟨rfl, rfl⟩
  | a :: l => by
    obtain ⟨h1, h2⟩ := bestT_spec l
    simp only [Call.bestT, val_bind, val_pure, cost_bind, cost_pure, cost_tick, h2, List.length_cons]
    refine ⟨?_, by omega⟩
    cases hr : (Call.bestT l).val with
    | none =>
      rw [hr] at h1
      have : l = [] := h1
      subst this
      exact ⟨List.mem_cons_self, fun b hb => by obtain rfl := List.mem_singleton.1 hb; exact ⟨le_rfl, fun _ => le_rfl⟩⟩
    | some b =>
      rw [hr] at h1
      obtain ⟨m, h⟩ := h1
      simp only [Option.elim]
      split_ifs with c
      · refine ⟨List.mem_cons_of_mem _ m, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by omega, fun e => by omega⟩
        · exact h x hx
      · refine ⟨List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨le_rfl, fun _ => le_rfl⟩
        · have := h x hx
          exact ⟨by omega, fun e => by have := this.2; omega⟩

/-- The questions of one request. -/
def Call.partsOf (C : Call σ τ) (q : ℤ × ℤ × ℤ) : List Call.Part :=
  ((C.S.getD q.1.toNat []).map fun x : ℕ × LowS τ => (⟨x.1, q.1, max q.2.1 x.2.box.r₁, min (min q.2.2 x.2.box.r₂) (C.req q.1).j, (C.req q.1).j⟩ : Call.Part)).filter fun x => decide (x.s ≤ x.t)

theorem partsT_spec (q : ℤ × ℤ × ℤ) : (C.partsT q).val = C.partsOf q ∧ (C.partsT q).cost = 2 * (C.S.getD q.1.toNat []).length + 2 := by
  constructor
  · simp only [Call.partsT, val_bind, val_mapL, val_filterL]; rfl
  · simp only [Call.partsT, cost_bind, val_mapL, cost_mapL, cost_filterL, List.length_map]; omega

/-- What is known of a part. -/
structure PartOk (G : Stand σ τ) (C : Call σ τ) (n : ℕ) (q : ℤ × ℤ × ℤ) (p : Call.Part) (Z : LowS τ) : Prop where
  at_ : C.O[p.v]? = some Z
  mem : Z ∈ G.lows
  num : p.i = q.1 ∧ p.j = (C.req q.1).j
  fits : C.FitsLow Z.box p ∧ p.t - p.s ≤ n
  sites : q.2.1 ≤ p.s ∧ p.s ≤ p.t ∧ p.t ≤ q.2.2 ∧ p.t ≤ p.j

theorem parts_ok (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {x : ℤ × ℤ × ℤ} (hx : (groupOf Φ G M V C).Slot x) :
    (∀ p ∈ C.partsOf x, ∃ Z, PartOk G C n x p Z) ∧ ((C.partsOf x).map Call.Part.v).Nodup ∧ (C.S.getD x.1.toNat []).length ≤ r ∧ (C.partsOf x).length ≤ r ∧
      ∀ y, x.2.1 ≤ y → y ≤ x.2.2 → (groupOf Φ G M V C).oth y (C.req x.1).j → ∃ p ∈ C.partsOf x, p.s ≤ y ∧ y ≤ p.t := by
  obtain ⟨⟨i0, i1⟩, ⟨d1, d2, d3⟩, l0, l1⟩ := hx
  have a := ask_at hL hc i0 i1
  obtain ⟨p1, p2⟩ := hc.part x.1 i0 a.2.2
  have jr := hB.exits hL _ (List.mem_map_of_mem a.1)
  have len : (C.S.getD x.1.toNat []).length ≤ r := by
    rw [← List.length_map (f := Prod.snd), p1.length_eq]; exact (hB.view.few _ jr.1 jr.2).2
  have small := hB.family.small
  have hE := hB.ends
  have ws := a.2.1.sites
  have cl := hB.family.clip _ _ a.2.1.name.1 le_rfl a.2.1.name.2
  change V.d ≤ x.2.1 at d1
  change x.2.2 ≤ V.e at d3
  refine ⟨fun p hp => ?_, ?_, len, (List.length_filter_le _ _).trans (by rw [List.length_map]; exact len), fun y y1 y2 ⟨y3, Z, hZ, z⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h1
    have h2 := of_decide_eq_true h2
    have hz' := List.mem_filter.1 (p1.mem_iff.1 (List.mem_map_of_mem hz))
    have ex := exit_iff.1 hz'.2
    dsimp only at h2
    refine ⟨z.2, p2 z hz, hz'.1, ⟨rfl, rfl⟩, ⟨⟨⟨i0, i1⟩, ex, ⟨?_, ?_⟩, ?_, h2, ?_, ?_⟩, ?_⟩, ?_, h2, ?_, ?_⟩ <;> dsimp only at * <;> first | omega | exact l0.trans (le_max_left _ _) | exact ((min_le_left _ _).trans (min_le_left _ _)).trans l1
  · have e : (C.partsOf x).map Call.Part.v = ((((C.S.getD x.1.toNat []).map fun z : ℕ × LowS τ => (⟨z.1, x.1, max x.2.1 z.2.box.r₁, min (min x.2.2 z.2.box.r₂) (C.req x.1).j, (C.req x.1).j⟩ : Call.Part)).filter fun z => decide (z.s ≤ z.t))).map Call.Part.v := rfl
    rw [e]
    refine List.Nodup.sublist (List.filter_sublist.map _) ?_
    rw [List.map_map]; exact hc.names x.1 i0 a.2.2
  · have : Z ∈ (C.S.getD x.1.toNat []).map Prod.snd := p1.mem_iff.2 (List.mem_filter.2 ⟨hZ, exit_iff.2 z.2⟩)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 this
    have z1 := z.1
    refine ⟨_, List.mem_filter.2 ⟨List.mem_map_of_mem hw, decide_eq_true ?_⟩, ?_, ?_⟩ <;> dsimp only <;> omega

/-- The parts of all questions, to one term in order. -/
theorem parts_order (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {qs : List (ℤ × ℤ × ℤ)} (hs : ∀ x ∈ qs, (groupOf Φ G M V C).Slot x) (ho : InOrder qs) :
    ((qs.map C.partsOf).flatten).Pairwise fun p p' => p.v = p'.v → p.t ≤ p'.s ∧ p.j ≤ p'.j := by
  refine List.pairwise_flatten.2 ⟨fun l hl => ?_, List.pairwise_map.2 ((List.Pairwise.and_mem.1 ho).imp fun {x y} ⟨hx, hy, o⟩ p hp p' hp' _ => ?_)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    exact (List.pairwise_map.1 (parts_ok hB hL hc (hs x hx)).2.1).imp fun ne e => absurd e ne
  · obtain ⟨Z, a⟩ := (parts_ok hB hL hc (hs x hx)).1 p hp
    obtain ⟨Z', a'⟩ := (parts_ok hB hL hc (hs y hy)).1 p' hp'
    refine ⟨a.sites.2.2.1.trans (o.2.trans a'.sites.1), ?_⟩
    rw [a.num.2, a'.num.2]
    exact (ask_mono hL hc (hs x hx).1.1 o.1 (ask_at (V := V) hL hc (hs y hy).1.1 (hs y hy).1.2).2.2).2

/-- What a part is answered. -/
def Answered (Φ : Family) (M : Mat) (C : Call σ τ) (p : Call.Part) (a : ℤ × ℤ) : Prop :=
  a.1 = (mx p.s p.t fun x => low Φ.l Φ.Λ Φ.f₁ (C.req p.i).i x + M x p.j) ∧ First p.s p.t (fun x => low Φ.l Φ.Λ Φ.f₁ (C.req p.i).i x + M x p.j) a.2

/-- The best answer of the parts is a right candidate. -/
theorem cand_of (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {x : ℤ × ℤ × ℤ} (hx : (groupOf Φ G M V C).Slot x) {l : List (ℤ × ℤ)} (h : List.Forall₂ (Answered Φ M C) (C.partsOf x) l) {o : Option (ℤ × ℤ)}
    (ho : BestIs l o) : (groupOf Φ G M V C).Cand x o := by
  obtain ⟨p1, -, -, -, p2⟩ := parts_ok hB hL hc hx
  have goal : ∀ y, y ≤ (C.req x.1).j → (groupOf Φ G M V C).goal x.1 y = low Φ.l Φ.Λ Φ.f₁ (C.req x.1).i y + M y (C.req x.1).j := fun y hy => by
    show _ + tail Φ.Λ M y (C.req x.1).j = _
    rw [tail_eq hy]; rfl
  cases o with
  | none =>
    have : l = [] := ho
    subst this
    have e : C.partsOf x = [] := List.forall₂_nil_right_iff.1 h
    intro y y1 y2 y3
    obtain ⟨p, hp, -⟩ := p2 y y1 y2 y3
    rw [e] at hp; cases hp
  | some a =>
    obtain ⟨a1, a2⟩ := ho
    obtain ⟨p, hp, v, f⟩ := forall_right h a a1
    obtain ⟨Z, ok⟩ := p1 p hp
    have s := ok.sites
    have m := f.1.1
    have top : low Φ.l Φ.Λ Φ.f₁ (C.req x.1).i a.2 + M a.2 (C.req x.1).j = a.1 := by
      rw [v, ← ok.num.2, ← ok.num.1]
      exact le_antisymm (le_mx (f := fun x => low Φ.l Φ.Λ Φ.f₁ (C.req p.i).i x + M x p.j) m.1 m.2) (High.mx_le s.2.1 fun y y1 y2 => f.1.2 y y1 y2)
    refine ⟨⟨by omega, by omega⟩, ?_, fun y y1 y2 y3 => ?_⟩
    · rw [goal a.2 (by have := ok.num.2; omega)]; exact top.symm
    · obtain ⟨p', hp', z1, z2⟩ := p2 y y1 y2 y3
      obtain ⟨Z', ok'⟩ := p1 p' hp'
      obtain ⟨m', hm'⟩ := List.getElem?_of_mem hp'
      obtain ⟨b, b1, b2, b3⟩ := forall_get h hm'
      have := a2 b (List.mem_of_getElem? b1)
      have le := le_mx (f := fun x => low Φ.l Φ.Λ Φ.f₁ (C.req p'.i).i x + M x p'.j) z1 z2
      rw [← b2] at le
      rw [goal y y3.1]
      rw [ok'.num.1, ok'.num.2] at le
      refine ⟨le.trans this.1, fun e => ?_⟩
      have e1 : b.1 = a.1 := le_antisymm this.1 (e ▸ le)
      refine (this.2 e1).trans (b3.2 y ⟨⟨z1, z2⟩, fun w w1 w2 => ?_⟩)
      dsimp only
      rw [show low Φ.l Φ.Λ Φ.f₁ (C.req p'.i).i y + M y p'.j = b.1 by rw [ok'.num.1, ok'.num.2, e, e1], b2]
      exact le_mx (f := fun x => low Φ.l Φ.Λ Φ.f₁ (C.req p'.i).i x + M x p'.j) w1 w2

/-! ### All questions of a depth -/

/-- The corrections that the parts see. -/
theorem moves_parts (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {qs : List (ℤ × ℤ × ℤ)} (hs : ∀ x ∈ qs, (groupOf Φ G M V C).Slot x) (ho : InOrder qs) :
    (sumL (qs.map C.partsOf).flatten fun p => (C.part p).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) ≤ r * (r * r) * (L.length + (L.map Φ.weight).sum) := by
  set g := groupOf Φ G M V C with hg
  have hb : g.b = L.length := by show ((C.J.size : ℕ) : ℤ) = _; rw [hc.size]
  rw [sumL_flatten, sumL_map]
  have one : (sumL qs fun x => sumL (C.partsOf x) fun p => (C.part p).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) ≤ (sumL qs fun x => vary (fun y => g.f x.1 y - g.fh x.1 y) x.2.1 x.2.2) * r := by
    rw [← sumL_mul]
    refine sumL_le fun x hx => ?_
    obtain ⟨p1, -, -, p2, -⟩ := parts_ok hB hL hc (hs x hx)
    calc _ ≤ sumL (C.partsOf x) fun _ => vary (fun y => g.f x.1 y - g.fh x.1 y) x.2.1 x.2.2 := sumL_le fun p hp => by
          obtain ⟨Z, a⟩ := p1 p hp
          unfold Item.move Call.part
          rw [a.num.1]
          exact vary_mono a.sites.1 a.sites.2.2.1
      _ = (C.partsOf x).length * vary (fun y => g.f x.1 y - g.fh x.1 y) x.2.1 x.2.2 := sumL_const
      _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ p2
  have two := moves_le (fun i y => g.f i y - g.fh i y) g.dl g.dh (fun x : ℤ × ℤ × ℤ => x.1) (fun x => x.2.1) (fun x => x.2.2) (b := L.length) (Q := qs) (ho.imp fun o _ => o.2) fun x hx => by
    obtain ⟨⟨i0, i1⟩, ⟨-, d2, -⟩, l0, l1⟩ := hs x hx
    exact ⟨⟨i0, hb ▸ i1⟩, l0, d2, l1⟩
  have three := (group_shared (V := V) (M := M) (Φ := Φ) hL hc).sum
  rw [sumL_map, sumL_add] at three
  have four : (sumL qs fun x => vary (fun y => g.f x.1 y - g.fh x.1 y) x.2.1 x.2.2) ≤ L.length + (L.map Φ.weight).sum := two.trans ((Nat.le_add_left _ _).trans three)
  refine one.trans ((Nat.mul_le_mul_right _ four).trans ?_)
  rw [Nat.mul_comm]
  refine Nat.mul_le_mul_right _ ?_
  rcases Nat.eq_zero_or_pos r with h | h
  · simp [h]
  · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h h)

/-- The sum of the costs of `otherT`. -/
theorem other_fit {Z g q f r F X x s pr : ℕ} (hX : X ≤ F) (hf : f ≤ r * q) (hs : s ≤ (2 * r + 3) * q + 1) (hx : x ≤ (X + f) * Z + (9 * g + 1) * f + 1) (hp : (Z + 9 * g + 20) * (r + 1) ≤ pr) :
    s + (x + 4 * f + 6 * q + 2) + (f + 2 * q + 1) ≤ pr * (1 + q + F) := by
  have a : (X + f) * Z ≤ (F + r * q) * Z := by gcongr
  have b : (9 * g + 1) * f ≤ (9 * g + 1) * (r * q) := by gcongr
  have c : (Z + 9 * g + 20) * (r + 1) * (1 + q + F) ≤ pr * (1 + q + F) := Nat.mul_le_mul_right _ hp
  have d : (F + r * q) * Z + (9 * g + 1) * (r * q) + ((2 * r + 3) * q) + 5 * (r * q) + 8 * q + 5 ≤ (Z + 9 * g + 20) * (r + 1) * (1 + q + F) := by
    ring_nf
    nlinarith [Nat.zero_le (Z * r * F), Nat.zero_le (Z * r), Nat.zero_le (Z * q), Nat.zero_le (g * r * F), Nat.zero_le (g * r), Nat.zero_le (g * q), Nat.zero_le (g * F), Nat.zero_le (r * F), Nat.zero_le (r * q)]
  omega

/-- **`other`** of `Reads.Good`. -/
theorem reads_other {u : ℕ} (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) [Inhabited σ] {pr : ℕ} (hp : needF u (lg n) C.d C.g r κ ≤ pr) {qs : List (ℤ × ℤ × ℤ)}
    (hs : ∀ x ∈ qs, (groupOf Φ G M V C).Slot x) (ho : InOrder qs) :
    List.Forall₂ (groupOf Φ G M V C).Cand qs (C.reads.other qs).val ∧ (C.reads.other qs).cost ≤ pr * (1 + qs.length + roomF r κ B (L.length + (L.map Φ.weight).sum)) := by
  set Z := pointF (lg n) C.d κ with hZ
  set W := qs.map C.partsOf with hW
  have ok : ∀ p ∈ W.flatten, ∃ x ∈ qs, ∃ Y, PartOk G C n x p Y := fun p hp => by
    obtain ⟨l, hl, hp⟩ := List.mem_flatten.1 hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    exact ⟨x, hx, (parts_ok hB hL hc (hs x hx)).1 p hp⟩
  have order := parts_order hB hL hc hs ho
  obtain ⟨b1, b2⟩ := byT_spec (key := Call.Part.v) (g := C.lowAtT) (R := Answered Φ M C) (B := fun c => (C.O[c]?).elim 0 fun Y => (G.w' Y.name + 1) * Z)
    (w := fun p => (1 + (C.part p).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) * Z) (L₀ := W.flatten) (fun v Q hQ hne hk => by
      obtain ⟨p, hx⟩ := List.exists_mem_of_ne_nil Q hne
      obtain ⟨x, -, Y, a⟩ := ok p (hQ.subset hx)
      have at_ := a.at_
      rw [hk p hx] at at_
      obtain ⟨r1, r2⟩ := lowAtT_spec (n := n) (w := G.w' Y.name) (m := G.age) (κ := κ) at_ (hB.view.ordinary Y a.mem) hc.right (by rw [hc.d]; exact hB.nums.axis.1) (ps := Q) (fun p' hp' => by
          obtain ⟨x', -, Y', a'⟩ := ok p' (hQ.subset hp')
          have := a'.at_
          rw [hk p' hp'] at this
          obtain rfl := Option.some.inj (at_.symm.trans this)
          exact a'.fits)
        ((List.Pairwise.and_mem.1 (order.sublist hQ)).imp fun {p p'} ⟨h1, h2, o⟩ => o (by rw [hk p h1, hk p' h2]))
      refine ⟨r1, r2.trans (le_of_eq ?_)⟩
      rw [at_, Option.elim, sumL_mul, sumL_add, sumL_const, ← hZ]
      ring) C.g 0 (C.O.size - 1) W.flatten (List.Sublist.refl _) (fun p hp => by
        obtain ⟨x, -, Y, a⟩ := ok p hp
        have := (Array.getElem?_eq_some_iff.1 a.at_).1
        exact ⟨Nat.zero_le _, by omega⟩) (by have := hc.wide.2.1; omega)
  obtain ⟨a1, a2, -⟩ := ask_all b1
  have pv : (traverseL C.partsT qs).val = W := by rw [val_traverseL]; exact List.map_congr_left fun x _ => (partsT_spec x).1
  have pc : (traverseL C.partsT qs).cost ≤ (2 * r + 3) * qs.length + 1 := cost_traverseL_le _ _ _ fun x hx => by
    rw [(partsT_spec x).2]; have := (parts_ok hB hL hc (hs x hx)).2.2.1; omega
  set A := High.ask (byT Call.Part.v C.lowAtT C.g 0 (C.O.size - 1)) W with hA
  have val : (C.reads.other qs).val = A.val.map fun l => (Call.bestT l).val := by
    show (C.otherT qs).val = _
    simp only [Call.otherT, val_bind, pv, val_traverseL]; rfl
  have lenF : sumL A.val List.length = W.flatten.length := by
    have : sumL A.val List.length = sumL W List.length := le_antisymm (forall_sum (f := List.length) (g := List.length) (fun a b h => (List.Forall₂.length_eq h).ge) a1) (forall_sum (f := List.length) (g := List.length) (R := fun a b => List.Forall₂ (Answered Φ M C) b a) (fun a b h => (List.Forall₂.length_eq h).le) (List.Forall₂.flip a1))
    rw [this, List.length_flatten]
  have cost : (C.reads.other qs).cost = (traverseL C.partsT qs).cost + A.cost + (W.flatten.length + 2 * qs.length + 1) := by
    show (C.otherT qs).cost = _
    have l : A.val.length = qs.length := by rw [← List.Forall₂.length_eq a1, hW, List.length_map]
    have : (traverseL Call.bestT A.val).cost = W.flatten.length + 2 * qs.length + 1 := by
      rw [cost_traverseL]
      have : (A.val.map fun l => (Call.bestT l).cost).sum = sumL A.val List.length + A.val.length := by
        calc _ = sumL A.val fun l => l.length + 1 := sumL_congr fun l _ => (bestT_spec l).2
          _ = _ := by rw [sumL_add, sumL_const, Nat.mul_one]
      rw [this, lenF, l]; ring
    simp only [Call.otherT, cost_bind, pv]
    change _ + (A.cost + (traverseL Call.bestT A.val).cost) = _
    rw [this]; ring
  constructor
  · rw [val, List.forall₂_map_right_iff]
    rw [hW, List.forall₂_map_left_iff] at a1
    exact (forall₂_mem a1).imp fun x l ⟨hx, h⟩ => cand_of hB hL hc (hs x hx) h (bestT_spec l).1
  · have l := room_loads hB hc (W := (L.map Φ.weight).sum)
    have s := icc_sum C.O fun Y => (G.w' Y.name + 1) * Z
    rw [sumL_mul, sumL_add, sumL_const, Array.length_toList, Nat.mul_one] at s
    rw [sumL_mul, sumL_add, sumL_const, Nat.mul_one] at b2
    have m := moves_parts hB hL hc hs ho
    rw [← hW] at m
    have f : W.flatten.length ≤ r * qs.length := by
      have : W.flatten.length = sumL qs fun x => (C.partsOf x).length := by rw [List.length_flatten, hW, List.map_map]; rfl
      rw [this]
      calc _ ≤ sumL qs fun _ => r := sumL_le fun x hx => (parts_ok hB hL hc (hs x hx)).2.2.2.1
        _ = _ := by rw [sumL_const, Nat.mul_comm]
    have hp' : (Z + 9 * C.g + 20) * (r + 1) ≤ pr := by
      refine le_trans (Nat.mul_le_mul_right _ ?_) hp
      omega
    have sl : sumL W List.length = W.flatten.length := by rw [List.length_flatten]
    have lW : W.length = qs.length := by rw [hW, List.length_map]
    have ea := Nat.add_mul ((sumL C.O.toList fun Y => G.w' Y.name) + C.O.size) (W.flatten.length + sumL W.flatten fun p => (C.part p).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) Z
    have b3 : (byT Call.Part.v C.lowAtT C.g 0 (C.O.size - 1) W.flatten).cost ≤ (((sumL C.O.toList fun Y => G.w' Y.name) + C.O.size + sumL W.flatten fun p => (C.part p).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) + W.flatten.length) * Z + (9 * C.g + 1) * W.flatten.length + 1 := by
      have e : ((sumL C.O.toList fun Y => G.w' Y.name) + C.O.size + sumL W.flatten fun p => (C.part p).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) + W.flatten.length = ((sumL C.O.toList fun Y => G.w' Y.name) + C.O.size) + (W.flatten.length + sumL W.flatten fun p => (C.part p).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) := by ring
      rw [e, ea]; omega
    have hX : (sumL C.O.toList fun Y => G.w' Y.name) + C.O.size + (sumL W.flatten fun p => (C.part p).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) ≤ roomF r κ B (L.length + (L.map Φ.weight).sum) := by omega
    rw [cost, a2, sl, lW]
    exact other_fit hX f pc b3 hp'

end RangeLIS.Curve.One
