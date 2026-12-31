import RangeLIS.PaperText.FTimePass

/-!
# A new copy of a piece: value and steps of `makeT`

It is used at the birth of the route and when a piece is built again.  The inputs are the profiles of the active sources at the left cut, in the order of the sources, so the
conditions of Lemma "Small piece" hold by `lem:route-inputs` (`feeds_ok`).
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame Feeds)
open DynLIS.CubeOuter (lg)
open RouteData (meets)

variable {ρ γ τ ν : Type} {r : ℕ} {P : Finset Pt} {D : RouteData r} {L : ℤ × ℤ} {n κ : ℕ}

/-- The numbers of the sources, `0,…,r-1`. -/
abbrev nums (r : ℕ) : List (Fin r) := List.finRange r

/-- A slab that can be a piece: at most `S²` slots. -/
structure SlabOk (D : RouteData r) (n : ℕ) (L : ℤ × ℤ) : Prop where
  lt : L.1 < L.2
  few : L.2 - L.1 ≤ (D.S : ℤ) ^ 2
  size : L.2 - L.1 ≤ n

theorem frame_good (hP : OneEach P) (hD : D.Ok) (h0 : 0 ≤ D.xm) (h1 : D.xp ≤ n) (hL : SlabOk D n L) : (D.frame L).Good n (D.lst L P) := by
  have h := Piece.holds (pc := D.piece (fun _ => ∅) L) (χ := fun _ : Fin 0 => 0) (n := n) (K := 0) hP h0 h1
  exact ⟨⟨hL.lt.le, hL.size⟩, ⟨h0, hD.range, h1⟩, h.sorted, h.heights, h.inside⟩

theorem lst_len (hP : OneEach P) (hL : SlabOk D n L) : (D.lst L P).length ≤ D.S ^ 2 := by
  have h3 : (btw P (L.1, D.xm) (L.2, D.xp)).card ≤ (Ioc L.1 L.2).card := by
    refine card_le_card_of_injOn Prod.fst (fun c hc => ?_) fun c hc d hd h => ?_
    · have := (mem_btw.1 hc).2
      exact mem_coe.2 (mem_Ioc.2 ⟨this.1.1, this.2.1⟩)
    · exact hP c (mem_btw.1 hc).1 d (mem_btw.1 hd).1 (.inl h)
  rw [Int.card_Ioc] at h3
  have : (D.lst L P).length = (btw P (L.1, D.xm) (L.2, D.xp)).card := pl_length _
  rw [this]
  have := hL.few; have := hL.lt
  zify at h3 ⊢; omega

/-- **`lem:route-inputs` in the words of the library**: the profiles of sources that begin at the cut or before it are inputs of a new piece. -/
theorem feeds_ok (hP : OneEach P) (hD : D.Ok) {js : List (Fin r)} (hj : js.Pairwise (· < ·)) (hl : ∀ i ∈ js, (D.v i).1 ≤ L.1) :
    Feeds (D.frame L) (js.map fun i => ((D.v i).2, prof P (D.v i) L.1)) where
  range p hp := by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp; exact hD.inside i
  rise p hp t _ _ := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    change ((ch P (D.v i) (L.1, t) : ℕ) : ℤ) ≤ (ch P (D.v i) (L.1, t + 1) : ℕ)
    exact_mod_cast ch_mono_box (P := P) (u := D.v i) le_rfl (show ((L.1, t) : Pt) ≤ (L.1, t + 1) from ⟨le_rfl, by change t ≤ t + 1; omega⟩)
  pair := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {i i'} hi hi' h => ⟨hD.sources.heights _ _ h.le, fun s s' h1 h2 _ => ?_⟩) hj
    have k := ch_monge hP.slotInj (u := D.v i) (u' := D.v i') (v := (L.1, s)) (v' := (L.1, s'))
      (hD.sources.west _ _ h).le (hD.sources.heights _ _ h.le) le_rfl h2 ⟨hl i' hi', h1⟩
      ⟨hl i hi, (hD.sources.heights _ _ h.le).trans (h1.trans h2)⟩
    change ((ch P (D.v i) (L.1, s') : ℕ) : ℤ) + (ch P (D.v i') (L.1, s) : ℕ) ≤ (ch P (D.v i) (L.1, s) : ℕ) + (ch P (D.v i') (L.1, s') : ℕ)
    exact_mod_cast k

/-! ### Passes over the sources -/

section Passes
variable {R : Fin r → TLine ρ γ ν → Prop} {R' : Fin r → TLine ρ γ ν → Prop} {W : Fin r → ρ → Prop} {N : Fin r → ν → Prop} {act : Fin r → Bool} {c : Fin r → ℕ}
  {look : TLine ρ γ ν → Steps (Option ρ)} {put : TLine ρ γ ν → ρ → ν → Steps (TLine ρ γ ν)}

/-- What `look` has to do for the source `i`, in at most `c i` steps. -/
structure Looks (D : RouteData r) (R : Fin r → TLine ρ γ ν → Prop) (W : Fin r → ρ → Prop) (act : Fin r → Bool) (c : Fin r → ℕ)
    (look : TLine ρ γ ν → Steps (Option ρ)) : Prop where
  src : ∀ i l, R i l → l.src = D.v i
  time : ∀ i l, R i l → (look l).cost ≤ c i
  yes : ∀ i l, R i l → act i = true → ∃ w, (look l).val = some w ∧ W i w
  no : ∀ i l, R i l → act i = false → (look l).val = none

theorem gatherT_spec (h : Looks D R W act c look) : ∀ {is : List (Fin r)} {ls : List (TLine ρ γ ν)}, List.Forall₂ R is ls →
    List.Forall₂ (fun i (p : ℤ × ρ) => p.1 = (D.v i).2 ∧ W i p.2) (is.filter act) (gatherT look ls).val ∧ (gatherT look ls).cost ≤ 1 + (is.map fun i => c i + 1).sum
  | [], _, .nil => ⟨.nil, le_rfl⟩
  | i :: is, l :: ls, .cons h1 h2 => by
    obtain ⟨g1, g2⟩ := gatherT_spec h h2
    have t := h.time i l h1
    have co : (gatherT look (l :: ls)).cost ≤ 1 + (gatherT look ls).cost + (look l).cost := by
      simp only [gatherT, cost_bind, cost_tick]
      cases (look l).val <;> simp only [cost_pure] <;> omega
    refine ⟨?_, by rw [List.map_cons, List.sum_cons]; omega⟩
    cases ha : act i
    · rw [List.filter_cons_of_neg (by simp [ha])]
      have := h.no i l h1 ha
      simp only [gatherT, val_bind, this, val_pure]
      exact g1
    · rw [List.filter_cons_of_pos (by simp [ha])]
      obtain ⟨w, w1, w2⟩ := h.yes i l h1 ha
      simp only [gatherT, val_bind, w1, val_pure]
      exact .cons ⟨by rw [h.src i l h1], w2⟩ g1

theorem spreadT_spec (h : Looks D R W act c look) (hp : ∀ i l w y, R i l → act i = true → W i w → N i y → R' i (put l w y).val ∧ (put l w y).cost ≤ c i)
    (hk : ∀ i l, R i l → act i = false → R' i l) : ∀ {is : List (Fin r)} {ls : List (TLine ρ γ ν)} {ys : List ν}, List.Forall₂ R is ls →
    List.Forall₂ N (is.filter act) ys → List.Forall₂ R' is (spreadT look put ys ls).val ∧ (spreadT look put ys ls).cost ≤ 1 + (is.map fun i => 2 * c i + 1).sum
  | [], _, _, .nil, _ => by
    simp only [spreadT, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨.nil, by simp⟩
  | i :: is, l :: ls, ys, .cons h1 h2, hy => by
    have t := h.time i l h1
    rw [List.map_cons, List.sum_cons]
    cases ha : act i
    · rw [List.filter_cons_of_neg (by simp [ha])] at hy
      obtain ⟨g1, g2⟩ := spreadT_spec h hp hk h2 hy
      have := h.no i l h1 ha
      simp only [spreadT, val_bind, cost_bind, this, val_pure, cost_pure, cost_tick]
      exact ⟨.cons (hk i l h1 ha) g1, by omega⟩
    · rw [List.filter_cons_of_pos (by simp [ha])] at hy
      cases hy with
      | cons y1 y2 =>
        obtain ⟨g1, g2⟩ := spreadT_spec h hp hk h2 y2
        obtain ⟨w, w1, w2⟩ := h.yes i l h1 ha
        obtain ⟨p1, p2⟩ := hp i l w _ h1 ha w2 y1
        simp only [spreadT, val_bind, cost_bind, w1, val_pure, cost_pure, cost_tick]
        exact ⟨.cons p1 g1, by omega⟩

end Passes

/-! ### The new copy -/

variable {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop}

/-- A version that was just built for the points `P`, with the points in a search tree. -/
structure Fresh (D : RouteData r) (V : KitInv ρ γ τ ν) (n : ℕ) (P : Finset Pt) (L : ℤ × ℤ) (p : TPiece γ) : Prop where
  slab : p.a = L.1 ∧ p.b = L.2
  geo : V.geo p.ver (D.frame L) (D.lst L P) 0
  base : V.base p.ver = D.lst L P
  age : p.age = 0
  pts : p.pts.Is n L.1 L.2 (D.lst L P) (D.lst L P).length

theorem makeT_spec (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hP : OneEach P) (hD : D.Ok) (h0 : 0 ≤ D.xm) (h1 : D.xp ≤ n) (hL : SlabOk D n L)
    (hc : cov (D.frame L) (D.lst L P) (D.lst L P)) {R : Fin r → TLine ρ γ ν → Prop} {R' : γ → Fin r → TLine ρ γ ν → Prop} {act : Fin r → Bool} {c : Fin r → ℕ}
    {look : TLine ρ γ ν → Steps (Option ρ)} {put : γ → TLine ρ γ ν → ρ → ν → Steps (TLine ρ γ ν)}
    (h : Looks D R (fun i w => V.vec w (D.v i).2 D.xp (prof P (D.v i) L.1)) act c look) (ha : ∀ i, act i = true → (D.v i).1 ≤ L.1)
    (hp : ∀ g i l w y, R i l → act i = true → V.vec w (D.v i).2 D.xp (prof P (D.v i) L.1) → V.name g (D.lst L P) y (D.v i).2 (prof P (D.v i) L.1) →
      R' g i (put g l w y).val ∧ (put g l w y).cost ≤ c i)
    (hk : ∀ g i l, R i l → act i = false → R' g i l) {ls : List (TLine ρ γ ν)} (H : List.Forall₂ R (nums r) ls) :
    let q := makeT K D.xm D.xp L look put (D.lst L P) ls
    Fresh D V n P L q.val.1 ∧ List.Forall₂ (R' q.val.1.ver) (nums r) q.val.2 ∧
      q.cost ≤ 2 * κ * (D.lst L P).length + κ * D.S + κ + 2 + 3 * ((nums r).map fun i => c i + 1).sum := by
  intro q
  have hF := frame_good hP hD h0 h1 hL
  have hZ := lst_len hP hL
  obtain ⟨a1, a2⟩ := gatherT_spec h H
  have pw : ((nums r).filter act).Pairwise (· < ·) := (List.pairwise_lt_finRange r).filter _
  have few : (gatherT look ls).val.length ≤ D.S := by
    rw [← a1.length_eq]
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_finRange]; exact hD.few
  have ins : List.Forall₂ (fun (i : ℤ × ρ) (p : ℤ × (ℤ → ℤ)) => i.1 = p.1 ∧ V.vec i.2 p.1 (D.frame L).b p.2) (gatherT look ls).val
      (((nums r).filter act).map fun i => ((D.v i).2, prof P (D.v i) L.1)) := by
    rw [List.forall₂_map_right_iff]
    refine List.Forall₂.flip ?_
    exact a1.imp fun i p h => ⟨h.1, by rw [show D.frame L = ⟨L.1, L.2, D.xm, D.xp⟩ from rfl]; exact h.2⟩
  obtain ⟨⟨b1, b2, b3⟩, b4⟩ := G.build hF (hZ.trans (by omega)) few hc
    (feeds_ok hP hD pw fun i hi => ha i (by simpa using (List.mem_filter.1 hi).2)) ins
  replace b3 := List.forall₂_map_right_iff.1 b3
  obtain ⟨c1, c2⟩ := spreadT_spec (put := put (K.build (D.frame L) (gatherT look ls).val (D.lst L P)).val.1)
    (R' := R' (K.build (D.frame L) (gatherT look ls).val (D.lst L P)).val.1)
    (N := fun i y => V.name (K.build (D.frame L) (gatherT look ls).val (D.lst L P)).val.1 (D.lst L P) y (D.v i).2 (prof P (D.v i) L.1))
    h (fun i l w y => hp _ i l w y) (fun i l => hk _ i l) H b3.flip
  obtain ⟨s1, s2⟩ := BelowHalf.Route.Shelf.fill_spec (n := n) hL.lt.le hL.size hF.sorted fun z hz => (hF.inside z hz).1
  refine ⟨⟨⟨rfl, rfl⟩, b1, b2, rfl, s1⟩, c1, ?_⟩
  have e : q.cost = (gatherT look ls).cost + ((K.build (D.frame L) (gatherT look ls).val (D.lst L P)).cost +
      ((Shelf.fill L.1 L.2 (D.lst L P)).cost + (spreadT look (put (K.build (D.frame L) (gatherT look ls).val (D.lst L P)).val.1)
        (K.build (D.frame L) (gatherT look ls).val (D.lst L P)).val.2 ls).cost)) := by
    simp only [q, makeT, cost_bind, cost_pure, RouteData.frame]; omega
  rw [e]
  have s3 : (Shelf.fill L.1 L.2 (D.lst L P)).cost ≤ κ * ((D.lst L P).length + 1) := s2.trans (Nat.mul_le_mul_right _ (by omega))
  have sum : ((nums r).map fun i => 2 * c i + 1).sum ≤ 2 * ((nums r).map fun i => c i + 1).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun i _ => by omega
  nlinarith

end RangeLIS.PaperText.Below
