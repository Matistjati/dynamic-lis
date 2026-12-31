import RangeLIS.PaperText.FTimeTwice

/-!
# The parts of a route from the library: the small piece, the stores, the static scores

`kitT`: the small piece of `lem:piece` (`pieceOps innerK`, the program of `lem_piece_time`) with lazy stores (`twinVecs`).  `kitT_good`: it has the contract.
`staticT_good`: the static scores of the birth (`FTimeTwice.lean`), for every route: a point may share a slot or a height with a source.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame Start)
open RangeLIS.BelowHalf.Piece (PieceInv pieceOps innerK pieceGood)
open DynLIS.CubeOuter (lg Price)

variable {r Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {D : RouteData r} {n κ : ℕ} {Ps : List (ℤ × ℤ)}

/-- The small piece and the stores, for pieces of size `S` and the list `ws` of the random numbers. -/
def kitL (n S : ℕ) (ws : List ℕ) := BelowHalf.Route.OfPiece.kit (pieceOps innerK) twinVecs n S ws
/-- `kitL` for the random numbers `χ` of the text.  A notation, not a program: it writes the input `χ` as the list that the program gets. -/
scoped notation:max "kitT " n:max S:max χ:max => kitL n S (List.ofFn χ)

/-- The price of an operation. -/
def kitPrice (Pr : Price) (n Q : ℕ) : ℕ := 8 * (Pr.unit n (rootPrice.1.unit n 0) * (Q + 1) ^ 2 + rootPrice.1.unit n 0 + 1) + (2 * lg n + 3)

/-- The invariant of the library. -/
def invT {ι γ τ ν : Type} (V : PieceInv ι γ τ ν) (n S : ℕ) (χ : Fin Q → ℕ) := BelowHalf.Route.OfPiece.inv V twinVecs (Twin.Is n) n S (List.ofFn χ) (rootPrice.1.unit n 0)

/-- What the library asks for a piece: its certificates hold. -/
def covT (n S : ℕ) (χ : Fin Q → ℕ) (F : Frame) (Z₀ Z : List Pt) : Prop := BelowHalf.Piece.Covered (BelowHalf.Route.spotOf n S (List.ofFn χ) F 0) Z₀ Z

theorem kitT_good {Pr : Price} {V : PieceInv _ _ _ _} (h : BelowHalf.Piece.PieceGood (pieceOps innerK) V Pr) {S : ℕ} (hS : 1 ≤ S) (hn : S ≤ n) (χ : Fin Q → ℕ) :
    (kitT n S χ).Good (invT V n S χ) (covT n S χ) n S (kitPrice Pr n Q) := by
  have := BelowHalf.Route.pieceKit _ V Pr twinVecs Twin.Is h n S (rootPrice.1.unit n 0) (List.ofFn χ) (twin_good n) hS hn
  rw [List.length_ofFn] at this
  exact this.mono (Nat.le_add_right _ _)

/-- "All high rectangles of the piece are good" is what is asked for. -/
theorem covers (hD : D.Ok) (hp : ∀ L ∈ Ps, D.isPiece L) (χ : Fin Q → ℕ) : Covers D χ Ps (covT n D.S χ) := by
  intro birth P L hL h1 h2 hg
  obtain ⟨i, hi⟩ := hp L hL
  have a := RouteData.pathOk_ge (hD.paths i) L hi
  have hv : (D.piece birth L).Valid := by
    refine ⟨a.2.1.le, hD.range, hD.size, h1, ?_⟩
    have := lst_len (n := (L.2 - L.1).toNat) h1 (show SlabOk D _ L from ⟨a.2.1, a.2.2.1, by omega⟩)
    have e : (D.lst L (birth L)).length = (btw (birth L) (L.1, D.xm) (L.2, D.xp)).card := pl_length _
    change (btw (birth L) (L.1, D.xm) (L.2, D.xp)).card ≤ 2 * D.S ^ 2
    omega
  have := Piece.covered (n := n) (K := 0) hv h1 h2 hg
  unfold covT
  exact this

/-! ### The static scores -/

/-- All slots are from `0` to `n`, and the sources have different heights ("listed by increasing heights"). -/
structure InSlots (D : RouteData r) (P : Finset Pt) (n : ℕ) : Prop where
  points : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n
  sources : ∀ i, 0 ≤ (D.v i).1
  last : D.X ≤ n
  heights : ∀ i i', i < i' → (D.v i).2 < (D.v i').2

/-- **`lem:static-scores` for the birth of a route**: the program `staticT` gives every profile `t ↦ ch(v,(x,t))` of every source `v`, for the present points.  Built in `Õ(m+r)` steps.  Points and sources may share slots and
heights. -/
theorem staticT_good {ι γ τ ν : Type} (V : PieceInv ι γ τ ν) (S : ℕ) (χ : Fin Q → ℕ) (hD : D.Ok) (hP : OneEach P) (h0 : 0 ≤ D.xm) (h1 : D.xp ≤ n) (hs : InSlots D P n)
    (hκ : rootPrice.1.unit n 0 + 2 ≤ κ) : Static (staticT n) D (invT V n S χ) P κ := by
  set ps := (nums r).map D.v with hps
  have mem : ∀ {c}, c ∈ ps ↔ ∃ i, D.v i = c := fun {c} => by rw [hps, List.mem_map]; exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, List.mem_finRange i, h⟩⟩
  set P' := P.filter fun c => D.xm < c.2 ∧ c.2 ≤ D.xp with hP'
  have hZ : D.points P = pl P' := rfl
  have srt := points_sorted (D := D) hP
  have hP2 : OneEach P' := fun c hc d hd h => hP c (mem_filter.1 hc).1 d (mem_filter.1 hd).1 h
  have hI : SlotInj (P'.image twoP) := fun c hc d hd h => by
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
    obtain ⟨d, hd', rfl⟩ := mem_image.1 hd
    change 2 * c.1 = 2 * d.1 at h
    rw [hP2 c hc' d hd' (.inl (by omega))]
  have hZs : WaveLIS.Sorted ((D.points P).map twoP) := by
    unfold WaveLIS.Sorted at srt ⊢
    rw [List.pairwise_map]
    exact srt.imp fun h => by change 2 * _ < 2 * _; omega
  have eZ : (D.points P).map twoP = pl (P'.image twoP) := sorted_ext hZs (pl_sorted hI) fun c => by
    rw [List.mem_map, mem_pl, mem_image]
    simp only [hZ, mem_pl]
  have hZnd : (((D.points P).map twoP).map Prod.snd).Nodup := by
    rw [List.map_map]
    refine (sorted_nodup srt).map_on fun c hc d hd e => ?_
    rw [hZ, mem_pl] at hc hd
    change 2 * c.2 = 2 * d.2 at e
    exact hP2 c hc d hd (.inr (by omega))
  have anti : DynLIS.CubeBlock.Antichain (ps.map twoV) := by
    rw [hps, List.map_map]
    unfold DynLIS.CubeBlock.Antichain
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange r).imp fun {i j} h => by
      have a := hD.sources.west _ _ h; have b := hs.heights _ _ h
      change 2 * (D.v j).1 + 1 < 2 * (D.v i).1 + 1 ∧ 2 * (D.v i).2 + 1 < 2 * (D.v j).2 + 1
      omega
  have rng : ∀ z ∈ (D.points P).map twoP ++ ps.map twoV, 0 ≤ z.1 ∧ z.1 ≤ (2 * n + 1 : ℕ) ∧ 0 ≤ z.2 ∧ z.2 ≤ (2 * n + 1 : ℕ) := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
      rw [hZ, mem_pl] at hc
      obtain ⟨a, b, c'⟩ := mem_filter.1 hc
      have := hs.points c a
      change 0 ≤ 2 * c.1 ∧ 2 * c.1 ≤ _ ∧ 0 ≤ 2 * c.2 ∧ 2 * c.2 ≤ _
      push_cast; omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      obtain ⟨i, rfl⟩ := mem.1 hp
      have := hD.inside i
      have := back_le (back_of_path (hD.paths i))
      have := hs.last
      have := hs.sources i
      change 0 ≤ 2 * (D.v i).1 + 1 ∧ 2 * (D.v i).1 + 1 ≤ _ ∧ 0 ≤ 2 * (D.v i).2 + 1 ∧ 2 * (D.v i).2 + 1 ≤ _
      push_cast; omega
  have ap : ∀ z ∈ (D.points P).map twoP, ∀ p ∈ ps.map twoV, z.1 ≠ p.1 ∧ z.2 ≠ p.2 := by
    intro z hz p hp
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hp
    change 2 * c.1 ≠ 2 * u.1 + 1 ∧ 2 * c.2 ≠ 2 * u.2 + 1
    omega
  obtain ⟨s1, s2⟩ := DynLIS.CubeBlock.snapGood.2 (2 * n + 1) (ps.map twoV) ((D.points P).map twoP) hZs hZnd anti rng ap
  have pl' : ps.length = r := by rw [hps, List.length_map, List.length_finRange]
  have pr := (rootPrice.2 n).2
  have eb : ((staticT n).build ps (D.points P)).val = (DynLIS.CubeBlock.snapOps.build (2 * n + 1) (ps.map twoV) ((D.points P).map twoP)).val := by
    simp only [staticT, val_bind, val_mapL]
  constructor
  · have : ((staticT n).build ps (D.points P)).cost = (ps.length + 1) + (((D.points P).length + 1) + (DynLIS.CubeBlock.snapOps.build (2 * n + 1) (ps.map twoV) ((D.points P).map twoP)).cost) := by
      simp only [staticT, cost_bind, cost_mapL, val_mapL]
    rw [this, pl']
    rw [List.length_map, List.length_map, pl'] at s1
    have e1 := s1.trans (Nat.mul_le_mul_right ((D.points P).length + r + 1) (show DynLIS.CubeBlock.snapGood.1.unit (2 * n + 1) 0 ≤ rootPrice.1.unit n 0 from (Nat.le_add_right _ _).trans pr))
    have e2 := Nat.mul_le_mul_right (r + (D.points P).length + 1) hκ
    have c : r + (D.points P).length + 1 = (D.points P).length + r + 1 := by omega
    rw [c] at e2 ⊢
    rw [Nat.add_mul] at e2
    omega
  · intro i x x1 x2
    have hi : (ps.map twoV)[(i : ℕ)]? = some (twoV (D.v i)) := by rw [hps]; simp
    have hin := hD.inside i
    have hl := hs.last
    rw [eb]
    set o := (DynLIS.CubeBlock.snapOps.build (2 * n + 1) (ps.map twoV) ((D.points P).map twoP)).val with ho
    have hC : (Twin.cold ⟨o, i, x, (BelowHalf.Store.Vec.start (D.v i).2 D.xp).val⟩).Reads (Twin.price n) (D.v i).2 D.xp (prof P (D.v i) x) := by
      have key : ∀ t, (D.v i).2 ≤ t → t ≤ D.xp → (DynLIS.CubeBlock.snapOps.read o i (2 * x + 1, 2 * t + 1)).val = prof P (D.v i) x t ∧ (DynLIS.CubeBlock.snapOps.read o i (2 * x + 1, 2 * t + 1)).cost ≤ Twin.price n := by
        intro t t1 t2
        obtain ⟨r1, r2⟩ := s2 i (twoV (D.v i)) (2 * x + 1, 2 * t + 1) hi ⟨by change 2 * (D.v i).1 + 1 ≤ 2 * x + 1; omega, by change 2 * (D.v i).2 + 1 ≤ 2 * t + 1; omega⟩
          (by push_cast; change 2 * x + 1 ≤ _; omega) (by push_cast; change 2 * t + 1 ≤ _; omega)
        refine ⟨r1.trans ?_, r2⟩
        rw [eZ, ← ch_eq_score hI, show ((2 * x + 1, 2 * t + 1) : Pt) = twoV (x, t) from rfl, ch_two]
        have k : btw P' (D.v i) (x, t) = btw P (D.v i) (x, t) := by
          ext c
          rw [mem_btw, mem_btw, hP', mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hin.1.trans_lt h.2.1.2, (h.2.2.2 : c.2 ≤ t).trans t2⟩, h.2⟩⟩
        unfold prof ch
        rw [k]
      exact ⟨fun t t1 t2 => (key t t1 t2).1, fun t t1 t2 => (key t t1 t2).2, fun _ _ _ _ _ => Nat.zero_le _⟩
    obtain ⟨⟨s1, s2⟩, -⟩ := BelowHalf.Store.vecGood.2 n _ (D.v i).2 D.xp _ _ hin.2 (by omega) hC
    refine ⟨⟨⟨hin.2, by omega⟩, _, _, hC, s1 False, fun _ _ _ => rfl⟩, ?_⟩
    have : ((staticT n).root D.xp o i (D.v i) x).cost = (BelowHalf.Store.Vec.start (D.v i).2 D.xp).cost := by simp [staticT]
    rw [this]
    exact (s2.trans (Nat.le_add_left _ _)).trans (pr.trans (by omega))

end RangeLIS.PaperText.Below
