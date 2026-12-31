module

public import RangeLIS.BelowHalf.PieceAInv
public import RangeLIS.BelowHalf.CertTicket

/-!
# Part 7, the geometry of a small piece: a pair without a name

`raw` finds the term of the pair. A short term reads its index. In a high term every mark of every layer offers the way through it: no offer is too large (`through_le`), and by the
certificate (`Cert.pos`) some layer attains the score. **`rawGood`**.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σs σl : Type} {q : Spot} {Z : List Point} {K : Inner σs σl} {G : TermGeo σs σl} {t : Term} {κ k : ℕ} {i j : ℤ}

/-! ### One layer -/

/-- What one mark offers. -/
def way (K : Inner σs σl) (q : Spot) (G : TermGeo σs σl) (i j : ℤ) (k : ℕ) (ps : Array Point) (p : ℕ) : Steps (Option ℤ) := do
  let y := (ps.getD p (0, 0)).2
  if i ≤ y ∧ y ≤ j then
    let u ← G.eyeA K q k i p
    let v ← G.eyeB K q k p j
    return some (u + v)
  else return none

theorem way_does {ps : Array Point} (hr : Rim q t ps) (hij : t.Has i j) (hA : MatReads (G.eyeA K q k) κ (q.matA Z t ps)) (hB : MatReads (G.eyeB K q k) κ (q.matB Z t ps))
    {p : ℕ} (hp : p < ps.size) : (way K q G i j k ps p).cost ≤ 2 * κ ∧
      (way K q G i j k ps p).val = if i ≤ (mark ps p).2 ∧ (mark ps p).2 ≤ j then some (through Z q.x₀ q.x₁ (mark ps p) i j) else none := by
  have e : (ps.getD p (0, 0)) = mark ps p := by simp [mark]
  have h0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  have h1 : (p : ℤ) ≤ (ps.size : ℤ) - 1 := by omega
  have b := hr.inside p h0 h1
  unfold way
  rw [e]
  by_cases c : i ≤ (mark ps p).2 ∧ (mark ps p).2 ≤ j
  · obtain ⟨a1, a2⟩ := hA i p ⟨⟨⟨hij.1, hij.2.1⟩, h0, h1⟩, b.1.1.le, c.1⟩
    obtain ⟨b1, b2⟩ := hB p j ⟨⟨⟨h0, h1⟩, hij.2.2.1, hij.2.2.2.1⟩, b.1.2, c.2⟩
    simp only [c, and_self, if_true, val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨by omega, ?_⟩
    rw [a1, b1]; rfl
  · simp only [c, if_false, val_pure, cost_pure]
    exact ⟨Nat.zero_le _, trivial⟩

theorem scan_does (hZ : Sorted Z) {L : LayerSt} (hr : Rim q t L.ps) (hij : t.Has i j) (hA : MatReads (G.eyeA K q k) κ (q.matA Z t L.ps))
    (hB : MatReads (G.eyeB K q k) κ (q.matB Z t L.ps)) : (scan K q G i j k (some L)).cost ≤ L.ps.size * (2 * κ + 2) + 2 ∧
      (∀ v, (scan K q G i j k (some L)).val = some v → v ≤ strip Z q.x₀ q.x₁ i j) ∧
      (Attains Z q.x₀ q.x₁ L.ps.toList i j → (scan K q G i j k (some L)).val = some (strip Z q.x₀ q.x₁ i j)) := by
  have one := fun p (hp : p < L.ps.size) => way_does (Z := Z) hr hij hA hB hp
  have e : scan K q G i j k (some L) = (eachFrom (way K q G i j k L.ps) 0 L.ps.size >>= top) := rfl
  have c := eachFrom_cost (c := 2 * κ) (way K q G i j k L.ps) L.ps.size 0 fun p _ h => (one p (by omega)).1
  have below : ∀ v, some v ∈ (List.range' 0 L.ps.size).map (fun p => (way K q G i j k L.ps p).val) → v ≤ strip Z q.x₀ q.x₁ i j := fun v hv => by
    obtain ⟨p, hp, h⟩ := List.mem_map.1 hv
    have hp : p < L.ps.size := by simpa using List.mem_range'_1.1 hp
    rw [(one p hp).2] at h
    split_ifs at h with c
    have b := (hr.inside p (Int.natCast_nonneg p) (by omega)).1
    rw [← Option.some.inj h]
    exact through_le hZ b.1.le b.2 c.1 c.2
  rw [e]
  simp only [val_bind, cost_bind, eachFrom_val, (top_spec _).1, List.length_map, List.length_range']
  refine ⟨?_, fun v hv => ?_, fun ⟨m, hm, m1, m2, m3⟩ => ?_⟩
  · have : L.ps.size * (2 * κ + 2) = L.ps.size * (2 * κ + 1) + L.ps.size := by ring
    omega
  · have s := (top_spec ((List.range' 0 L.ps.size).map fun p => (way K q G i j k L.ps p).val)).2
    rw [hv] at s
    exact below v s.1
  · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨p1, p2⟩ := mark_of hp
    refine top_eq (List.mem_map.2 ⟨p, List.mem_range'_1.2 ⟨Nat.zero_le _, by omega⟩, ?_⟩) below
    rw [(one p p1).2, p2, if_pos ⟨m1, m2⟩, m3]

/-! ### All layers -/

theorem scans_do (hZ : Sorted Z) {Ls : Array (Option LayerSt)} {Ms : List (List Point)} {r : ℕ} (hs : Ls.size = Ms.length)
    (hl : ∀ k, match Ls.getD k none with | none => Ms.getD k [] = [] | some L => L.ps.toList = Ms.getD k [])
    (hr : ∀ k L, Ls.getD k none = some L → Rim q t L.ps ∧ L.ps.size ≤ r) (hij : t.Has i j)
    (hE : ∀ k L, Ls.getD k none = some L → MatReads (G.eyeA K q k) κ (q.matA Z t L.ps) ∧ MatReads (G.eyeB K q k) κ (q.matB Z t L.ps)) (hc : Cert Z q.x₀ q.x₁ t Ms) :
    let l := eachFrom (fun k => scan K q G i j k (Ls.getD k none)) 0 Ls.size
    (top l.val).val = some (strip Z q.x₀ q.x₁ i j) ∧ l.cost + (top l.val).cost ≤ Ls.size * (r * (2 * κ + 2) + 4) + 2 := by
  have one : ∀ k, (scan K q G i j k (Ls.getD k none)).cost ≤ r * (2 * κ + 2) + 2 ∧
      ∀ v, (scan K q G i j k (Ls.getD k none)).val = some v → v ≤ strip Z q.x₀ q.x₁ i j := fun k => by
    cases e : Ls.getD k none with
    | none => exact ⟨by simp only [scan, cost_bind, cost_tick, cost_pure]; omega, fun v h => by simp [scan] at h⟩
    | some L =>
      obtain ⟨a, b, -⟩ := scan_does hZ (hr k L e).1 hij (hE k L e).1 (hE k L e).2
      exact ⟨a.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hr k L e).2) _), b⟩
  have c := eachFrom_cost (c := r * (2 * κ + 2) + 2) (fun k => scan K q G i j k (Ls.getD k none)) Ls.size 0 fun k _ _ => (one k).1
  simp only [eachFrom_val, (top_spec _).1, List.length_map, List.length_range']
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM, at'⟩ := hc.pos hij
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hM
    obtain ⟨k1, k2⟩ := List.getElem?_eq_some_iff.1 hk
    have eM : Ms.getD k [] = M := by simp [List.getD, hk]
    refine top_eq (List.mem_map.2 ⟨k, List.mem_range'_1.2 ⟨Nat.zero_le _, by omega⟩, ?_⟩) fun v hv => ?_
    · have l := hl k
      cases e : Ls.getD k none with
      | none =>
        rw [e] at l
        obtain ⟨p, hp, -⟩ := at'
        rw [← eM, l] at hp; cases hp
      | some L =>
        rw [e] at l
        exact (scan_does hZ (hr k L e).1 hij (hE k L e).1 (hE k L e).2).2.2 (by rw [l, eM]; exact at')
    · obtain ⟨k, -, h⟩ := List.mem_map.1 hv
      exact (one k).2 v h
  · have : Ls.size * (r * (2 * κ + 2) + 4) = Ls.size * (r * (2 * κ + 2) + 2 + 1) + Ls.size := by ring
    omega

/-! ### The operation -/

theorem raw_price {d r c X U : ℕ} (h : c + X + 6 ≤ U) : X + (d * (r * c + 4) + 2) ≤ U * (d + 1) ^ 2 * (r + 1) := by
  have a : (c + X + 6) * ((d + 1) * (r + 1)) ≤ U * (d + 1) ^ 2 * (r + 1) := by
    calc _ ≤ U * ((d + 1) ^ 2 * (r + 1)) := Nat.mul_le_mul h (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
      _ = _ := by ring
  have e : (c + X + 6) * ((d + 1) * (r + 1)) = X + (d * (r * c + 4) + 2) + (d * c + r * c + c + 2 * d + 6 * (d * r) + 6 * r + 4 + X * (d * r) + X * d + X * r) := by ring
  omega

/-- The steps to find the term of a pair. -/
def hitC (n : ℕ) : ℕ := 2 * ((400 * (lg n + 1)) ^ 2 * lg n) + 4 * lg n + 3

theorem hitC_le {B n : ℕ} (hB : B ≤ 400) : 2 * (perNode B n + 1) * lg n + 3 ≤ hitC n := by
  unfold perNode hitC
  have : (B * (lg n + 1)) ^ 2 * lg n ≤ (400 * (lg n + 1)) ^ 2 * lg n := by gcongr
  have e : 2 * ((B * (lg n + 1)) ^ 2 + 1 + 1) * lg n = 2 * ((B * (lg n + 1)) ^ 2 * lg n) + 4 * lg n := by ring
  omega

/-- **A pair without a name.** -/
def rawGood (PL PS : Price) : {P : Price // ∀ {σs σl : Type} (K : Inner σs σl) (V : Keep σs σl), Imported K V PL PS → RawGood K V P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => 2 * (PL.unit n 0 + PS.unit n 0 + 60 * lg n) + 2 + (2 * ((400 * (lg n + 1)) ^ 2 * lg n) + 4 * lg n + 3 + 90 * lg n + (PL.unit n 0 + PS.unit n 0 + 60 * lg n)) + 6 := by
    cheap
  refine ⟨P, ?_⟩
  intro σs σl K V H A κ s g Z age hA hs hi hc i j h1 h2 h3
  have hq := hA.spot
  have hP := hP A.q.n 0
  beta_reduce at hP
  have sh := hi.shows H hA (κ' := PL.unit A.q.n 0 + PS.unit A.q.n 0 + 60 * lg A.q.n) le_rfl hs
  generalize PL.unit A.q.n 0 + PS.unit A.q.n 0 + 60 * lg A.q.n = c at hP sh
  have fit : A.q.b - A.q.a < 2 ^ lg A.q.n := by
    have := DynLIS.CubeBlock.K3.lt_two_pow_lg A.q.n
    have := hq.heights
    have : ((A.q.n : ℕ) : ℤ) < ((2 ^ lg A.q.n : ℕ) : ℤ) := by exact_mod_cast (by omega : A.q.n < 2 ^ lg A.q.n)
    push_cast at this; omega
  obtain ⟨e, he, has, f1, f2⟩ := findS_spec (part_is hq hA.holds) h1 h2 h3 fit
  have f2 := f2.trans (hitC_le hq.bins.2)
  have he' : e ∈ s.p.entries := by rw [hs.part]; exact he
  have st := seat_of hq hA.holds he
  obtain ⟨B, G, b1, b2, b3, b4, -⟩ := hi.at' he'
  obtain ⟨-, B', e1, hk, fx⟩ := hs.births e he'
  obtain rfl : B = B' := Option.some.inj (b1.symm.trans e1)
  obtain ⟨-, G', e2, ey⟩ := sh e he'
  obtain rfl : G = G' := Option.some.inj (b2.symm.trans e2)
  have ey := ey B b1
  have rim := rims_of hA.holds st fx
  rw [← hs.part] at f1 f2
  unfold raw
  simp only [val_bind, cost_bind, f1, b1, b2]
  have find : (findS i j s.p).cost + ((geoAt s g e.id).cost + (s.birth.get e.id).cost) ≤ hitC A.q.n + 90 * lg A.q.n := by omega
  have hP : 2 * c + 2 + (hitC A.q.n + 90 * lg A.q.n + c) + 6 ≤ P.unit A.q.n 0 := hP
  match B, ey, hk, fx, rim with
  | (.short T, G₀), ey, hk, fx, rim =>
    obtain ⟨r1, r2⟩ := ey i j ⟨⟨⟨has.1, has.2.1⟩, has.2.2.1, has.2.2.2.1⟩, hq.cols.1, h2⟩
    have := raw_price (d := A.q.ws.length) (r := A.Z₀.length / A.q.T) hP
    refine ⟨r1, (?_ : _ ≤ P.unit A.q.n 0 * (A.q.ws.length + 1) ^ 2 * (A.Z₀.length / A.q.T + 1))⟩
    change (findS i j s.p).cost + ((geoAt s g e.id).cost + ((s.birth.get e.id).cost + (G.eyeS K A.q i j).cost)) ≤ _
    omega
  | (.high Ls, G₀), ey, hk, fx, rim =>
    obtain ⟨size, fx⟩ := fx
    have kind := hk.2 ⟨Ls, rfl⟩
    have marks : ∀ k L, Ls.getD k none = some L → L.ps.toList ∈ A.layers e := fun k L eL => by
      have f := fx k
      rw [eL] at f
      by_cases hk' : k < (A.layers e).length
      · rw [f.1, List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
      · have := f.1
        rw [List.getD_eq_default _ _ (not_lt.1 hk')] at this
        have z := f.2.size.1
        rw [← Array.length_toList, this] at z; cases z
    have wid : ∀ k L, Ls.getD k none = some L → L.ps.size ≤ A.Z₀.length / A.q.T := fun k L eL => by
      have w := rim_width hq hA.holds st kind (marks k L eL)
      rw [Array.length_toList] at w
      refine (Nat.le_div_iff_mul_le hq.scale.1).2 (w.trans ?_)
      rw [st.pts]; exact List.length_filter_le _ _
    obtain ⟨r1, r2⟩ := scans_do (G := G) hi.holds.sorted size (fun k => by
        have f := fx k
        cases eL : Ls.getD k none with
        | none => rw [eL] at f; exact f
        | some L => rw [eL] at f; exact f.1) (fun k L eL => ⟨rim Ls rfl k L eL, wid k L eL⟩) has ey (hc e he kind)
    have dl : Ls.size = A.q.ws.length := by rw [size, Setup.layers, (layersS_spec (by rw [st.pts]; exact sorted_band hA.holds.sorted _ _) A.q.ws).2, List.length_map]
    have := raw_price (d := A.q.ws.length) (r := A.Z₀.length / A.q.T) hP
    rw [dl] at r2 r1
    simp only [val_bind, cost_bind, val_pure, cost_pure, dl]
    rw [r1]
    refine ⟨rfl, (?_ : _ ≤ P.unit A.q.n 0 * (A.q.ws.length + 1) ^ 2 * (A.Z₀.length / A.q.T + 1))⟩
    omega

end RangeLIS.BelowHalf.Piece
