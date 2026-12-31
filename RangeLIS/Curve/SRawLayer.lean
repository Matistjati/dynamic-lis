import RangeLIS.Curve.SRawSweep

/-!
# S4, one raw factor: listed high cells

**Paper:** `lem:flags`, `lem:term-tests`.

`aloneT_spec`: one date, the places that meet the cell, with the four tests (7) for those that are contained at this date only.
`layerT_spec`: "For a fixed layer and date, filter out boxes not using it or with absent contacts.  The remaining (6) sublist is still ordered: rows are ordered, and first contacts at two ordered corners are ordered by H1."  `bothT_spec`: all layers of a cell.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

variable {ι : Type} {R : RawS ι} {f : Factor} {lay : ι → Layer} {κ q : ℕ} {φ P : UsualS → ℕ} {ψ e P' : HighS ι → ℕ}

/-! ### One date -/

theorem aloneT_spec (hR : R.Good f lay κ q φ P ψ e P') {h : HighS ι} (hh : h ∈ R.high) {L : List (Case (Notes ι))} (w : Whole L) (o : L.Pairwise Case.Before) (d : Bool) :
    ((aloneT L.toArray h d).val.length ≤ 4 + 8 * e h ∧ (aloneT L.toArray h d).val.length ≤ 4 * L.countP (fun x => within (x.box d) h.box) + 4) ∧
      (aloneT L.toArray h d).cost ≤ 8 * (Nat.log 2 (L.length + 1) + 2) + 15 * L.countP (fun x => within (x.box d) h.box) + 8 * P' h + 43 ∧
        ∀ (i : ℕ) (hi : i < L.length), i ∉ (aloneT L.toArray h d).val → meets (L[i].box d) h.box = true → within (L[i].box d) h.box = true ∧ (within (L[i].box !d) h.box = false → Lines f.gain (L[i].box d) h.box) := by
  obtain ⟨n1, n2⟩ := near_spec w o d h.box
  have n3 := near_len o d h.box
  have n4 := part_out o d h.box
  have n5 := (part_len L d h.box fun x => within (x.box d) h.box && !within (x.box !d) h.box).trans (List.countP_mono_left (q := fun x => within (x.box d) h.box) fun x _ h => (Bool.and_eq_true _ _ ▸ h).1)
  have IB := part_in w o d h.box (fun x => within (x.box d) h.box && !within (x.box !d) h.box) fun x h => (Bool.and_eq_true _ _ ▸ h).1
  simp only [aloneT, val_bind, cost_bind]
  generalize rangeT L.toArray d h.box = r at n1 n2 ⊢
  generalize segT L.toArray r.val.1 (r.val.2 - r.val.1) = S at n1 n2 ⊢
  simp only [val_filterL, cost_filterL, val_mapL, cost_mapL, val_appendL, cost_appendL, List.length_append, List.length_map, n1]
  obtain ⟨U, hU⟩ : ∃ U, U = (nearL L d h.box).filter fun x => within (x.2.box d) h.box && !within (x.2.box !d) h.box := ⟨_, rfl⟩
  rw [← hU] at n5 IB ⊢
  have T := fun x : Bool × Bool => lineT_spec hR hh IB x.1 x.2
  have g1 := gather_len (g := fun x : Bool × Bool => lineT h d U x.1 x.2) (Z := [(false, false), (false, true), (true, false), (true, true)]) (l := fun _ => 2 * e h) fun x _ => (T x).1.1
  have g2 := gather_len (g := fun x : Bool × Bool => lineT h d U x.1 x.2) (Z := [(false, false), (false, true), (true, false), (true, true)]) (l := fun _ => U.length) fun x _ => (T x).1.2
  have g3 := gather_cost (g := fun x : Bool × Bool => lineT h d U x.1 x.2) (Z := [(false, false), (false, true), (true, false), (true, true)]) (c := fun _ => 2 * P' h + 3 * U.length + 4) fun x _ => by have := (T x).1.2; have := (T x).2.1; omega
  have g4 := fun i => gather_mem (g := fun x : Bool × Bool => lineT h d U x.1 x.2) (Z := [(false, false), (false, true), (true, false), (true, true)]) (i := i)
  generalize gatherT (fun x : Bool × Bool => lineT h d U x.1 x.2) [(false, false), (false, true), (true, false), (true, true)] = G at g1 g2 g3 g4 ⊢
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at g1 g2 g3
  refine ⟨⟨by omega, by omega⟩, by omega, fun i hi hn hm => ?_⟩
  rw [List.mem_append, not_or] at hn
  have hmem := near_mem hi hm
  have inn : within (L[i].box d) h.box = true := by
    by_contra g
    exact hn.1 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hmem, by simpa using g⟩, rfl⟩)
  refine ⟨inn, fun out => lines_of fun a s => ?_⟩
  have hu : (i, L[i]) ∈ U := by rw [hU]; exact List.mem_filter.2 ⟨hmem, by simp [inn, out]⟩
  exact (T (a, s)).2.2 _ hu (g4 i hn.2 (a, s) (by cases a <;> cases s <;> simp))

/-! ### The contacts of one layer -/

variable [DecidableEq ι]

/-- What is known of a place: feasible corners, and four right notes. -/
structure Sound (R : RawS ι) (f : Factor) (lay : ι → Layer) (q : ℕ) (x : Case (Notes ι)) : Prop where
  ends : ∀ d, Ends f.F (x.box d)
  note : ∀ d e, NoteOk R f lay q d (if e then (x.box d).r₂ else (x.box d).r₁) (if e then (x.box d).c₂ else (x.box d).c₁) (x.note d e)

theorem lookT_spec (c : ι) : ∀ N : Notes ι, (lookT c N).val = List.lookup c N ∧ (lookT c N).cost ≤ N.length + 1
  | [] => by simp [lookT]
  | (k, s) :: N => by
    obtain ⟨a, b⟩ := lookT_spec c N
    by_cases h : k = c
    · subst h; simp [lookT, List.lookup_cons]
    · have h' : (c == k) = false := by simpa using Ne.symm h
      simp only [lookT, val_bind, cost_bind, cost_tick, if_neg h, List.lookup_cons, h', a, List.length_cons]
      exact ⟨trivial, by omega⟩

/-- A place with its four contacts in the layer `c`, if it has them. -/
def pick (c : ι) (x : ℕ × Case (Notes ι)) : Option (ℕ × Case (Notes ι) × StoredPair (StoredPair ℤ)) :=
  match List.lookup c (x.2.note false false), List.lookup c (x.2.note false true), List.lookup c (x.2.note true false), List.lookup c (x.2.note true true) with
  | some a, some b, some a', some b' => some (x.1, x.2, ⟨⟨a, b⟩, ⟨a', b'⟩⟩)
  | _, _, _, _ => none

theorem pick_some {c : ι} {x : ℕ × Case (Notes ι)} {y : ℕ × Case (Notes ι) × StoredPair (StoredPair ℤ)} : pick c x = some y ↔ (y.1 = x.1 ∧ y.2.1 = x.2) ∧ ∀ d e, List.lookup c (x.2.note d e) = some (y.2.2 d e) := by
  obtain ⟨i, x', s⟩ := y
  unfold pick
  constructor
  · intro h
    split at h
    · rename_i a b a' b' h1 h2 h3 h4
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨⟨rfl, rfl⟩, fun d e => ?_⟩
      cases d <;> cases e
      exacts [h1, h2, h3, h4]
    · cases h
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    rw [h false false, h false true, h true false, h true true]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    rfl

theorem pickT_spec (c : ι) {m : ℕ} : ∀ W : List (ℕ × Case (Notes ι)), (∀ x ∈ W, ∀ d e, (x.2.note d e).length ≤ m) → (pickT c W).val = W.filterMap (pick c) ∧ (pickT c W).cost ≤ W.length * (4 * m + 5) + 1
  | [], _ => by simp [pickT]
  | x :: W, h => by
    obtain ⟨a, b⟩ := pickT_spec c W fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have l1 := lookT_spec c (x.2.note false false); have l2 := lookT_spec c (x.2.note false true); have l3 := lookT_spec c (x.2.note true false); have l4 := lookT_spec c (x.2.note true true)
    have h1 := hx false false; have h2 := hx false true; have h3 := hx true false; have h4 := hx true true
    have e1 : (W.length + 1) * (4 * m + 5) = W.length * (4 * m + 5) + (4 * m + 5) := by ring
    rw [List.length_cons, e1, List.filterMap_cons]
    simp only [pickT, val_bind, cost_bind, cost_tick, l1.1, l2.1, l3.1, l4.1]
    rw [pick]
    cases List.lookup c (x.2.note false false) <;> cases List.lookup c (x.2.note false true) <;> cases List.lookup c (x.2.note true false) <;> cases List.lookup c (x.2.note true true) <;>
      simp only [val_pure, cost_pure, a, true_and] <;> omega

/-- "First contacts at two ordered corners are ordered by H1." -/
theorem contact_le (hR : R.Good f lay κ q φ P ψ e P') {h : HighS ι} (hh : h ∈ R.high) {l : LegS ι} (hl : l ∈ h.layers) {d : Bool} {x j x' j' s s' : ℤ} (hz : h.box.Has x j) (hz' : h.box.Has x' j') (hx : x ≤ x') (hj : j ≤ j')
    (hs : IsLeast {p | (lay l.name).Hits f d x j p} s) (hs' : IsLeast {p | (lay l.name).Hits f d x' j' p} s') : s ≤ s' := by
  have C := hR.cells h hh
  obtain ⟨γ, hγ, rfl⟩ := List.getElem_of_mem hl
  exact first_contacts (C.first ⟨γ, hγ⟩).fair (C.last ⟨γ, hγ⟩).fair (fun x p j => C.offer ⟨γ, hγ⟩ d x p j) hz hz' hx hj hs hs'.1

/-! ### One layer -/

/-- The places of a list are contained in the cell at both dates. -/
structure InBoth (R : RawS ι) (f : Factor) (lay : ι → Layer) (q : ℕ) (z : Box) (W : List (ℕ × Case (Notes ι))) : Prop where
  sound : ∀ x ∈ W, Sound R f lay q x.2
  inn : ∀ x ∈ W, ∀ d, within (x.2.box d) z = true
  ord : W.Pairwise fun x y => x.2.Before y.2

theorem layerT_spec (hR : R.Good f lay κ q φ P ψ e P') {h : HighS ι} (hh : h ∈ R.high) {l : LegS ι} (hl : l ∈ h.layers) {W : List (ℕ × Case (Notes ι))} (hW : InBoth R f lay q h.box W) :
    ((layerT W l).val.length ≤ 4 * ψ h ∧ (layerT W l).val.length ≤ 4 * W.length) ∧ (layerT W l).cost ≤ W.length * (4 * q + 4 * κ + 16) + 4 * κ + 4 * P' h + 12 ∧
      ∀ x ∈ W, x.1 ∉ (layerT W l).val → ∀ s : Bool → Bool → ℤ, (∀ d e, List.lookup l.name (x.2.note d e) = some (s d e)) → ∀ d, FlatOn (lay l.name).FA (lay l.name).first.gain ⟨(x.2.box d).r₁, (x.2.box d).r₂, s d false, s d true⟩ ∧
        FlatOn (lay l.name).FC (lay l.name).last.gain ⟨s d false, s d true, (x.2.box d).c₁, (x.2.box d).c₂⟩ := by
  obtain ⟨p1, p2⟩ := pickT_spec l.name (m := q) W fun x hx d e => ((hW.sound x hx).note d e).1
  obtain ⟨K, hK⟩ : ∃ K, K = W.filterMap (pick l.name) := ⟨_, rfl⟩
  rw [← hK] at p1
  have kl : K.length ≤ W.length := hK ▸ List.length_filterMap_le _ _
  -- the corners are in the cell
  have cor : ∀ x ∈ W, ∀ d e : Bool, h.box.Has (if e then (x.2.box d).r₂ else (x.2.box d).r₁) (if e then (x.2.box d).c₂ else (x.2.box d).c₁) := fun x hx d e => by
    have h1 := hW.inn x hx d; have h2 := ((hW.sound x hx).ends d).1
    simp only [within, decide_eq_true_eq] at h1
    cases e
    · exact ⟨⟨h1.1.1, h2.1.trans h1.1.2⟩, h1.2.1, h2.2.trans h1.2.2⟩
    · exact ⟨⟨h1.1.1.trans h2.1, h1.1.2⟩, h1.2.1.trans h2.2, h1.2.2⟩
  have con : ∀ x ∈ W, ∀ (d e : Bool) (s : ℤ), List.lookup l.name (x.2.note d e) = some s → IsLeast {p | (lay l.name).Hits f d (if e then (x.2.box d).r₂ else (x.2.box d).r₁) (if e then (x.2.box d).c₂ else (x.2.box d).c₁) p} s := fun x hx d e s hs =>
    (((hW.sound x hx).note d e).2 h hh (cor x hx d e)).1 l hl s hs
  have mem : ∀ y ∈ K, ∃ x ∈ W, (y.1 = x.1 ∧ y.2.1 = x.2) ∧ ∀ d e, List.lookup l.name (x.2.note d e) = some (y.2.2 d e) := fun y hy => by
    rw [hK] at hy
    obtain ⟨x, hx, hxy⟩ := List.mem_filterMap.1 hy
    exact ⟨x, hx, pick_some.1 hxy⟩
  -- the four lists are ordered, and inside the domains of the screens
  have inS : ∀ y ∈ K, ∀ d, (⟨(y.2.1.box d).r₁, (y.2.1.box d).r₂, y.2.2 d false, y.2.2 d true⟩ : Box).In (full h.box.r₁ h.box.r₂ l.p₀ l.p₁) ∧ (⟨y.2.2 d false, y.2.2 d true, (y.2.1.box d).c₁, (y.2.1.box d).c₂⟩ : Box).In (full l.p₀ l.p₁ h.box.c₁ h.box.c₂) := fun y hy d => by
    obtain ⟨x, hx, ⟨-, e2⟩, hs⟩ := mem y hy
    have h1 := hW.inn x hx d; have h2 := ((hW.sound x hx).ends d).1
    simp only [within, decide_eq_true_eq] at h1
    have c0 := con x hx d false _ (hs d false); have c1 := con x hx d true _ (hs d true)
    have v0 := hR.pivots h hh l hl _ _ c0.1.1.1; have v1 := hR.pivots h hh l hl _ _ c1.1.1.1
    have sle : y.2.2 d false ≤ y.2.2 d true := contact_le hR hh hl (cor x hx d false) (cor x hx d true) h2.1 h2.2 c0 c1
    rw [e2]
    refine ⟨⟨⟨h2.1, sle⟩, fun p j hp => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩, ⟨⟨sle, h2.2⟩, fun p j hp => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩⟩ <;> obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hp <;> dsimp only at g1 g2 g3 g4 <;> (try simp only [full]) <;> omega
  have ordK : K.Pairwise fun y y' => ∀ d, ((y.2.1.box d).r₂ ≤ (y'.2.1.box d).r₁ ∧ (y.2.1.box d).c₂ ≤ (y'.2.1.box d).c₁) ∧ y.2.2 d true ≤ y'.2.2 d false := by
    rw [hK, List.pairwise_filterMap]
    refine hW.ord.imp_of_mem fun {x x'} hx hx' hb y hy y' hy' d => ?_
    obtain ⟨⟨-, e2⟩, hs⟩ := pick_some.1 hy
    obtain ⟨⟨-, e2'⟩, hs'⟩ := pick_some.1 hy'
    rw [e2, e2']
    exact ⟨hb d, contact_le hR hh hl (cor x hx d true) (cor x' hx' d false) (hb d).1 (hb d).2 (con x hx d true _ (hs d true)) (con x' hx' d false _ (hs' d false))⟩
  obtain ⟨g1, g2⟩ := hR.legs h hh l hl
  have A := fun d => askT_spec g1 (fun x : Case (Notes ι) × StoredPair (StoredPair ℤ) => ⟨(x.1.box d).r₁, (x.1.box d).r₂, x.2 d false, x.2 d true⟩) (Y := K) (fun y hy => (inS y hy d).1) (ordK.imp fun h => ⟨(h d).1.1, (h d).2⟩)
  have C := fun d => askT_spec g2 (fun x : Case (Notes ι) × StoredPair (StoredPair ℤ) => ⟨x.2 d false, x.2 d true, (x.1.box d).c₁, (x.1.box d).c₂⟩) (Y := K) (fun y hy => (inS y hy d).2) (ordK.imp fun h => ⟨(h d).2, (h d).1.2⟩)
  have a0 := A false; have a1 := A true; have c0 := C false; have c1 := C true
  clear A C inS ordK
  simp only [layerT, val_bind, cost_bind, p1]
  generalize pickT l.name W = Kt at p2 ⊢
  generalize askT l.first (fun x : Case (Notes ι) × StoredPair (StoredPair ℤ) => ⟨(x.1.box false).r₁, (x.1.box false).r₂, x.2 false false, x.2 false true⟩) K = A0 at a0 ⊢
  generalize askT l.first (fun x : Case (Notes ι) × StoredPair (StoredPair ℤ) => ⟨(x.1.box true).r₁, (x.1.box true).r₂, x.2 true false, x.2 true true⟩) K = A1 at a1 ⊢
  generalize askT l.last (fun x : Case (Notes ι) × StoredPair (StoredPair ℤ) => ⟨x.2 false false, x.2 false true, (x.1.box false).c₁, (x.1.box false).c₂⟩) K = C0 at c0 ⊢
  generalize askT l.last (fun x : Case (Notes ι) × StoredPair (StoredPair ℤ) => ⟨x.2 true false, x.2 true true, (x.1.box true).c₁, (x.1.box true).c₂⟩) K = C1 at c1 ⊢
  obtain ⟨a01, a02, a03⟩ := a0; obtain ⟨a11, a12, a13⟩ := a1; obtain ⟨c01, c02, c03⟩ := c0; obtain ⟨c11, c12, c13⟩ := c1
  simp only [val_appendL, cost_appendL, List.length_append]
  refine ⟨⟨by omega, by omega⟩, ?_, fun x hx hn s hs d => ?_⟩
  · have e1 : (κ + 2) * (K.length + 1) ≤ (κ + 2) * (W.length + 1) := Nat.mul_le_mul_left _ (by omega)
    have e2 : (κ + 2) * (W.length + 1) = W.length * κ + 2 * W.length + κ + 2 := by ring
    have e3 : W.length * (4 * q + 4 * κ + 16) = W.length * (4 * q + 5) + 4 * (W.length * κ) + 11 * W.length := by ring
    omega
  · simp only [List.mem_append, not_or] at hn
    obtain ⟨h1, h2, h3, h4⟩ := hn
    have hy : (x.1, x.2, (StoredPair.of fun d => StoredPair.of (s d))) ∈ K := by rw [hK]; exact List.mem_filterMap.2 ⟨x, hx, pick_some.2 ⟨⟨rfl, rfl⟩, fun d e => by simpa only [StoredPair.of_at] using hs d e⟩⟩
    have flat : ∀ {F : ℤ → ℤ → Prop} {D : Mat} {b : Box}, (∃ c, ∀ p j, b.Has p j → onF F D p j = c) → FlatOn F D b := fun ⟨c, hc⟩ => ⟨c, fun p j hp hF => by have := hc p j hp; rwa [onF, if_pos hF] at this⟩
    cases d
    · exact ⟨flat (a03 _ hy h1), flat (c03 _ hy h3)⟩
    · exact ⟨flat (a13 _ hy h2), flat (c13 _ hy h4)⟩

end RangeLIS.Curve
