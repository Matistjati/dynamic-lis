import RangeLIS.Curve.GMoves
import RangeLIS.Curve.HMasks

/-!
# One group: the reads of the layers are right (the fields `old` … `sites` of `Reads.Good`)

**Paper:** `lem:group-points`.

`roomF`: the allowance of one depth for all terms together; `needF`: what one unit may cost.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Splits VecGood Vec)
open RangeLIS.Curve.High (mx First Legs low sumL sumL_le sumL_const sumL_add sumL_mul sumL_congr Ask budget_of_masks vary_all corr_sum)
open RangeLIS.Curve.Pass (Probe)
open DynLIS.CubeOuter (Price lg)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe} {C : Call σ τ} {t : ℕ} {Ds : List (CellS σ τ)}

/-- The allowance of one depth, for all layers and ordinary terms together. -/
def roomF (r κ B H : ℕ) : ℕ := 8 * (r + 1) ^ 3 * (κ + 1) * (H + 1) + 4 * B

/-- What one unit may cost. -/
def needF (u l d g r κ : ℕ) : ℕ := (layerF u l d κ + pointF l d κ + κ + 9 * g + 20) * (r + 1)

/-- The allowances of all visited terms fit into the room of a depth. -/
theorem room_loads (hB : Base N V G Φ M n k r q miss κ B) (hc : Called N G Φ n r L C t Ds) {W : ℕ} :
    2 * (r * (r * r) * (L.length + W)) + 4 * ((sumL C.A.toList fun Y => G.w Y.lay.name) + (sumL C.O.toList fun Z => G.w' Z.name) + C.A.size + C.O.size) ≤ roomF r κ B (L.length + W) := by
  have a := loads_sum hB hc
  obtain ⟨s1, s2⟩ := hc.short
  have s3 : C.A.size + C.O.size ≤ (r + 1) ^ 3 * (L.length + W + 1) := by
    calc _ ≤ r * r * L.length + r * L.length := Nat.add_le_add s1 s2
      _ = (r * r + r) * L.length := by ring
      _ ≤ (r + 1) ^ 3 * (L.length + W + 1) := Nat.mul_le_mul (by nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le (r ^ 2)]) (by omega)
  have s4 : r * (r * r) * (L.length + W) ≤ (r + 1) ^ 3 * (L.length + W + 1) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (r ^ 2)]) (by omega)
  have s5 := Nat.mul_le_mul_left κ s3
  have e : roomF r κ B (L.length + W) = 8 * (κ * ((r + 1) ^ 3 * (L.length + W + 1))) + 8 * ((r + 1) ^ 3 * (L.length + W + 1)) + 4 * B := by unfold roomF; ring
  rw [e]; omega

/-- A question of H is a question to its layer. -/
theorem fits_of (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {qs : List (Ask ℕ)} (h : (groupOf Φ G M V C).Asks qs) {x : Ask ℕ} (hx : x ∈ qs) {Y : Seen σ τ} {D : CellS σ τ} (a : At Φ V G M C Ds x.c Y D) :
    C.Fits Y.box Y.lay.p₀ Y.lay.p₁ x := by
  obtain ⟨-, i0, i1, z0, z1, l0, x0, s, l1, x1, p0, p1, p2⟩ := h.2 x hx
  rw [a.box] at z0 z1 x0 x1 p0 p2
  rw [a.same]
  exact ⟨⟨i0, i1⟩, ⟨z0, z1⟩, ⟨l0, l1⟩, ⟨x0, s, x1⟩, p0, p1, p2⟩

/-- The questions to one layer are in turn. -/
theorem turns_of (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {qs Q : List (Ask ℕ)} (h : (groupOf Φ G M V C).Asks qs) (hQ : Q.Sublist qs) {c : ℕ} (hk : ∀ x ∈ Q, x.c = c) : Q.Pairwise C.InTurn := by
  refine (List.Pairwise.and_mem.1 (h.1.sublist hQ)).imp fun {x y} ⟨hx, hy, o⟩ => ?_
  obtain ⟨o1, o2, o3⟩ := o (by rw [hk x hx, hk y hy])
  have a := h.2 x (hQ.subset hx)
  have b := h.2 y (hQ.subset hy)
  exact ⟨(ask_mono hL hc a.2.1 o1 (ask_at (V := V) hL hc b.2.1 b.2.2.1).2.2).2, o2, o3⟩

/-- **The questions of a depth see each part of a correction once in each cell.** -/
theorem moves_layers (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {qs : List (Ask ℕ)} (h : (groupOf Φ G M V C).Asks qs) :
    C.load Φ.old (low Φ.l Φ.Λ Φ.f₁) qs ≤ r * (r * r) * (L.length + (L.map Φ.weight).sum) := by
  set g := groupOf Φ G M V C with hg
  refine le_trans ?_ (corr_sum (group_ok hB hL hc) (group_tree hB hc) (group_shared hL hc))
  have hb : g.b = L.length := by show ((C.J.size : ℕ) : ℤ) = _; rw [hc.size]
  unfold Call.load
  rw [High.sumL_names (c := Ask.c) (List.nodup_range (n := C.A.size)) fun x hx => (h.2 x hx).1]
  refine sumL_le fun c _ => ?_
  rw [← High.sumL_filter]
  have e : ∀ x ∈ qs.filter fun x => decide (x.c = c), x ∈ qs ∧ x.c = c := fun x hx => ⟨(List.mem_filter.1 hx).1, of_decide_eq_true (List.mem_filter.1 hx).2⟩
  have key := moves_le (fun i x => g.f i x - g.fh i x) (fun i => max (g.dl i) (g.box c).x0) (fun i => min (g.dh i) (g.box c).x1) Ask.i Ask.s0 Ask.s1 (b := L.length) (Q := qs.filter fun x => decide (x.c = c))
    ((List.Pairwise.and_mem.1 (h.1.sublist List.filter_sublist)).imp fun {x y} ⟨hx, hy, o⟩ _ => (o (by rw [(e x hx).2, (e y hy).2])).2.1) fun x hx => by
      obtain ⟨-, i0, i1, z0, z1, l0, x0, s, l1, x1, -⟩ := h.2 x (e x hx).1
      rw [(e x hx).2] at x0 x1
      exact ⟨⟨i0, hb ▸ i1⟩, max_le l0 x0, s, le_min l1 x1⟩
  refine le_trans (le_of_eq (sumL_congr fun x _ => rfl)) (key.trans (le_of_eq ?_))
  unfold High.Group.corr
  rw [High.sumL_map]

/-- The sum of the costs of one call of `byT`. -/
theorem price_fit {Z g q F X pr : ℕ} (h : X ≤ q + F) (hp : Z + 9 * g + 20 ≤ pr) : X * Z + (9 * g + 1) * q + 1 ≤ pr * (1 + q + F) := by
  calc _ ≤ (q + F) * Z + (9 * g + 1) * q + 1 := by gcongr
    _ ≤ (Z + 9 * g + 20) * (1 + q + F) := by ring_nf; nlinarith [Nat.zero_le (g * F), Nat.zero_le (q * F)]
    _ ≤ _ := Nat.mul_le_mul_right _ hp

theorem forall_sum {β : Type} {R : α → β → Prop} {f : β → ℕ} {g : α → ℕ} (h : ∀ a b, R a b → f b ≤ g a) : ∀ {L : List α} {A : List β}, List.Forall₂ R L A → sumL A f ≤ sumL L g
  | _, _, .nil => le_rfl
  | _, _, .cons a b => by rw [High.sumL_cons, High.sumL_cons]; exact Nat.add_le_add (h _ _ a) (forall_sum h b)

theorem range_sum (A : Array α) (f : α → ℕ) : (sumL (List.range A.size) fun c => (A[c]?).elim 0 f) = sumL A.toList f := by
  have key : ∀ l : List α, (sumL (List.range l.length) fun c => (l[c]?).elim 0 f) = sumL l f := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.length_cons, List.range_succ_eq_map, High.sumL_cons, High.sumL_cons, High.sumL_map]; exact congrArg _ ih
  have e : ∀ c : ℕ, A[c]? = A.toList[c]? := fun c => by simp
  rw [← key A.toList]
  simp only [e, Array.length_toList]

/-- The budget of the runs, from the masks. -/
theorem runs_budget (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {qs : List (Ask ℕ)} (h : (groupOf Φ G M V C).Asks qs) :
    (sumL qs fun x => vary ((groupOf Φ G M V C).Y x.c x.i x.s0 x.s1) x.lo x.hi) ≤ roomF r κ B (L.length + (L.map Φ.weight).sum) := by
  obtain ⟨kc, v, -, b1, -, b2⟩ := budget_of_masks (group_ok hB hL hc) (group_tree hB hc) (group_low hB hL hc) (group_way hB hL hc) (group_shared hL hc) (group_events hB hc)
  refine (vary_all (group_ok hB hL hc) b1 h).trans ?_
  have e : (sumL (groupOf Φ G M V C).vis fun c => 2 * v c + 4 * eventsOf G C c) = sumL (groupOf Φ G M V C).vis v * 2 + sumL (groupOf Φ G M V C).vis (eventsOf G C) * 4 := by
    simp only [Nat.mul_comm 2, Nat.mul_comm 4, sumL_add, sumL_mul]
  have ev : sumL (groupOf Φ G M V C).vis (eventsOf G C) ≤ sumL C.A.toList fun Y => G.w Y.lay.name := by
    refine (le_of_eq (range_sum C.A fun Y => min (G.w Y.lay.name) G.age)).trans (sumL_le fun Y _ => min_le_left _ _)
  have := room_loads hB hc (W := (L.map Φ.weight).sum)
  rw [e]; omega

/-- **`runs`** of `Reads.Good`: all boxes of one depth. -/
theorem reads_runs {P₁ : Price} (h₁ : VecGood Vec.Is P₁) (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) [Inhabited σ] {pr : ℕ} (hp : needF (P₁.unit n 0) (lg n) C.d C.g r κ ≤ pr) {qs : List (Ask ℕ)} (h : (groupOf Φ G M V C).Asks qs) :
    List.Forall₂ (fun x rs => Splits ((groupOf Φ G M V C).Y x.c x.i x.s0 x.s1) x.hi x.lo rs) qs (C.reads.runs qs).val ∧
      sumL (C.reads.runs qs).val List.length ≤ qs.length + roomF r κ B (L.length + (L.map Φ.weight).sum) ∧ (C.reads.runs qs).cost ≤ pr * (1 + qs.length + roomF r κ B (L.length + (L.map Φ.weight).sum)) := by
  set Z := layerF (P₁.unit n 0) (lg n) C.d κ with hZ
  obtain ⟨b1, b2⟩ := byT_spec (key := Ask.c) (g := C.runsAtT) (R := fun x rs => Runs ((groupOf Φ G M V C).Y x.c x.i x.s0 x.s1) x.lo x.hi rs) (B := fun c => (C.A[c]?).elim 0 fun Y => (G.w Y.lay.name + 1) * Z)
    (w := fun x => (1 + (C.item x).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) * Z) (L₀ := qs) (fun c Q hQ hne hk => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil Q hne
      have hv := (h.2 x (hQ.subset hx)).1
      rw [hk x hx] at hv
      obtain ⟨Y, D, a⟩ := vis_at hc hv
      have bx := cell_box hB a.mem
      obtain ⟨r1, r2⟩ := runsAtT_spec (n := n) (w := G.w Y.lay.name) (m := G.age) (κ := κ) h₁ a.at_ (a.same ▸ hB.view.good D a.mem Y.lay a.lay) hc.right ⟨by rw [hc.d]; exact hB.nums.axis.1, by rw [hc.d]; exact hB.nums.axis.2⟩
        (by rw [a.same]; exact bx.2.2.2) (hB.view.pivots D a.mem Y.lay a.lay) (qs := Q) (fun y hy => fits_of hL hc h (hQ.subset hy) (by rw [hk y hy]; exact a)) (turns_of hL hc h hQ hk)
      constructor
      · refine (forall₂_mem r1).imp fun y rs ⟨hy, hr⟩ => ?_
        have e : (groupOf Φ G M V C).leg y.c = G.leg Y.lay.name := by rw [hk y hy]; exact a.leg
        unfold High.Group.Y High.Group.B High.Group.R
        rw [e]; exact hr
      · refine r2.trans (le_of_eq ?_)
        rw [a.at_, Option.elim, sumL_mul, sumL_add, sumL_const, ← hZ]
        unfold Call.load; ring) C.g 0 (C.A.size - 1) qs (List.Sublist.refl _) (fun x hx => ⟨Nat.zero_le _, by have := List.mem_range.1 (h.2 x hx).1; omega⟩) (by have := hc.wide.1; omega)
  refine ⟨b1.imp fun _ _ h => h.1, ?_, ?_⟩
  · have a := forall_sum (f := List.length) (g := fun x : Ask ℕ => 1 + vary ((groupOf Φ G M V C).Y x.c x.i x.s0 x.s1) x.lo x.hi) (fun x rs hx => by
      by_cases e : x.lo ≤ x.hi
      · have := runs_length e hx; omega
      · have : rs = [] := by
          cases rs with
          | nil => rfl
          | cons p rs => exact absurd hx.1.1 (by omega)
        rw [this]; exact Nat.zero_le _) b1
    refine a.trans ?_
    rw [sumL_add, sumL_const, Nat.mul_one]
    exact Nat.add_le_add_left (runs_budget hB hL hc h) _
  · have m := moves_layers hB hL hc h
    have l := room_loads hB hc (W := (L.map Φ.weight).sum)
    have s := icc_sum C.A fun Y => (G.w Y.lay.name + 1) * Z
    rw [sumL_mul, sumL_add, sumL_const, Array.length_toList, Nat.mul_one] at s
    rw [sumL_mul, sumL_add, sumL_const, Nat.mul_one] at b2
    have m' : (sumL qs fun x => (C.item x).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) ≤ r * (r * r) * (L.length + (L.map Φ.weight).sum) := m
    have hp' : Z + 9 * C.g + 20 ≤ pr := by
      refine le_trans ?_ hp
      unfold needF
      rw [← hZ]
      exact (by omega : _ ≤ Z + pointF (lg n) C.d κ + κ + 9 * C.g + 20).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    refine (b2.trans ?_).trans (price_fit (q := qs.length) (X := ((sumL C.A.toList fun Y => G.w Y.lay.name) + C.A.size) + (qs.length + sumL qs fun x => (C.item x).move Φ.old (low Φ.l Φ.Λ Φ.f₁))) (by omega) hp')
    have ea := Nat.add_mul ((sumL C.A.toList fun Y => G.w Y.lay.name) + C.A.size) (qs.length + sumL qs fun x => (C.item x).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) Z
    rw [ea]
    omega

/-- **`sites`** of `Reads.Good`: the least sites at given pivots. -/
theorem reads_sites {u : ℕ} (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) [Inhabited σ] {pr : ℕ} (hp : needF u (lg n) C.d C.g r κ ≤ pr) {qs : List (Ask ℕ)} (h : (groupOf Φ G M V C).Asks qs)
    (he : ∀ x ∈ qs, x.lo = x.hi) :
    List.Forall₂ (fun x s => First x.s0 x.s1 (fun y => (groupOf Φ G M V C).f x.i y + ((groupOf Φ G M V C).leg x.c).A y x.lo) s) qs (C.reads.sites qs).val ∧
      (C.reads.sites qs).cost ≤ pr * (1 + qs.length + roomF r κ B (L.length + (L.map Φ.weight).sum)) := by
  set Z := pointF (lg n) C.d κ with hZ
  obtain ⟨b1, b2⟩ := byT_spec (key := Ask.c) (g := C.sitesAtT) (R := fun x s => First x.s0 x.s1 (fun y => (groupOf Φ G M V C).f x.i y + ((groupOf Φ G M V C).leg x.c).A y x.lo) s) (B := fun c => (C.A[c]?).elim 0 fun Y => (G.w Y.lay.name + 1) * Z)
    (w := fun x => (1 + (C.item x).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) * Z) (L₀ := qs) (fun c Q hQ hne hk => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil Q hne
      have hv := (h.2 x (hQ.subset hx)).1
      rw [hk x hx] at hv
      obtain ⟨Y, D, a⟩ := vis_at hc hv
      have bx := cell_box hB a.mem
      obtain ⟨r1, r2⟩ := sitesAtT_spec (n := n) (w := G.w Y.lay.name) (m := G.age) (κ := κ) a.at_ (a.same ▸ hB.view.good D a.mem Y.lay a.lay) hc.right (by rw [hc.d]; exact hB.nums.axis.1)
        (by rw [a.same]; exact bx.2.2.2) (hB.view.pivots D a.mem Y.lay a.lay) (qs := Q) (fun y hy => ⟨fits_of hL hc h (hQ.subset hy) (by rw [hk y hy]; exact a), he y (hQ.subset hy)⟩) (turns_of hL hc h hQ hk)
      constructor
      · refine (forall₂_mem r1).imp fun y s ⟨hy, hr⟩ => ?_
        have e : (groupOf Φ G M V C).leg y.c = G.leg Y.lay.name := by rw [hk y hy]; exact a.leg
        rw [e]; exact hr
      · refine r2.trans (le_of_eq ?_)
        rw [a.at_, Option.elim, sumL_mul, sumL_add, sumL_const, ← hZ]
        unfold Call.load; ring) C.g 0 (C.A.size - 1) qs (List.Sublist.refl _) (fun x hx => ⟨Nat.zero_le _, by have := List.mem_range.1 (h.2 x hx).1; omega⟩) (by have := hc.wide.1; omega)
  refine ⟨b1, ?_⟩
  have l := room_loads hB hc (W := (L.map Φ.weight).sum)
  have s := icc_sum C.A fun Y => (G.w Y.lay.name + 1) * Z
  rw [sumL_mul, sumL_add, sumL_const, Array.length_toList, Nat.mul_one] at s
  rw [sumL_mul, sumL_add, sumL_const, Nat.mul_one] at b2
  have m' : (sumL qs fun x => (C.item x).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) ≤ r * (r * r) * (L.length + (L.map Φ.weight).sum) := moves_layers hB hL hc h
  have hp' : Z + 9 * C.g + 20 ≤ pr := by
    refine le_trans ?_ hp
    unfold needF
    rw [← hZ]
    exact (by omega : _ ≤ layerF u (lg n) C.d κ + Z + κ + 9 * C.g + 20).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine (b2.trans ?_).trans (price_fit (q := qs.length) (X := ((sumL C.A.toList fun Y => G.w Y.lay.name) + C.A.size) + (qs.length + sumL qs fun x => (C.item x).move Φ.old (low Φ.l Φ.Λ Φ.f₁))) (by omega) hp')
  have ea := Nat.add_mul ((sumL C.A.toList fun Y => G.w Y.lay.name) + C.A.size) (qs.length + sumL qs fun x => (C.item x).move Φ.old (low Φ.l Φ.Λ Φ.f₁)) Z
  rw [ea]
  omega

end RangeLIS.Curve.One
