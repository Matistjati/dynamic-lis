import RangeLIS.PaperText.NSel
import RangeLIS.CubeBlock.Legs

/-! # The build of the legs of a layer (Section 8 of paper 1, "The build of a copy": "for the first and the second legs: staircases, matrices of the strips, static scores, selectors")

"The build takes `Õ(m_ν+1)` time for each strip, besides the turns of the staircases, and `Õ(m_W+r)` for the static scores and the staircases" (lem:layer). `buildT` is the build of the library
with one array of the sources for all strips, and with one more cell in the array of the pieces (`piecesT`), so that no cell outside of it is read (`MInside.lean`). So `buildT_ok` has the bound of the text, `Õ(m + r + 1 + H/T)`: `H/T` bounds the number of the strips, and `H ≤ m`.
The proof follows `CubeBlock/LegsBuild.lean`. -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Layer

open RangeLIS RangeLIS.Steps WaveLIS DynLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K8 DynLIS.CubeBlock.K3
open DirectLIS (Grid)

variable {γ τ σ δ : Type} (A : Parts γ τ σ δ) (E : Env γ) (mk : Array Point → ℤ → ℤ → Eyes → Cells → Steps σ)

/-- **The side ranks and the points of each strip**: cell `a` gets the points of strip `a` (counted from 0), for `a = 0 … h/T`, and the cell `h/T+1` stays empty: the staircase above the last strip is made from it. This is
`piecesS` of the library with one more cell (`piecesT_same`); the array there has only the cells `0 … h/T`, and its build reads the cell behind them, too. -/
def piecesT (n T : ℕ) (Z : List Point) : Steps (ℕ × Array (List Ranked)) := do
  let one ← A.snap.build n [(0, 0)] Z
  let l ← traverseL (fun z => do
    let r ← A.snap.read one 0 (z.1 - 1, z.2 - 1)
    return (r.toNat, z)) Z
  let h ← topS l
  let B ← replicateL (h / T + 2) []
  let B ← toArrayL B
  let B ← fillS T l B
  return (h / T, B)

/-- `c` strips, from strip `a` on (counted from 0); `lo` is the staircase below it, `src` the array of the sources. -/
def stagesT (T : ℕ) (B : Array (List Ranked)) (src : Array Point) : ℕ → ℕ → Cut → Steps (List (Stage τ σ δ))
  | 0, _, _ => do
    tick
    return []
  | c + 1, a, lo => do
    tick
    let hi ← layerS T B (a + 1)
    let Z ← mapL Prod.snd (B.getD a [])
    let t ← A.strip.build E.n E.X E.Y (cutS E.X E.Y lo) (cutS E.X E.Y hi) Z
    let log ← A.dom.empty (E.n + 1)
    let s ← mk src E.X E.Y (eyes A E lo hi t.1 log) t.2
    let r ← stagesT T B src c (a + 1) hi
    return ⟨lo, hi, t.1, s, log⟩ :: r

/-- **The build.** The side ranks are static scores with the single source `(0,0)` (`piecesT`); the staircases are stored by the points that define them. -/
def buildT (n T : ℕ) (X Y : ℤ) (_ : ℤ → Steps ℤ) (src Z : List Point) : Steps (Leg γ τ σ δ) := do
  tick
  let c ← cornersS src 0 []
  let lo ← toArrayL c
  let arr ← toArrayL src
  let B ← piecesT A n T Z
  let snap ← A.snap.build n src Z
  let live ← A.dom.empty (n + 1)
  let live ← liveS A Z live
  let E : Env γ := ⟨n, X, Y, src, snap⟩
  let hi ← layerS T B.2 1
  let Z ← mapL Prod.snd (B.2.getD 0 [])
  let t ← A.strip.build n X Y (cutS X Y lo) (cutS X Y hi) Z
  let rest ← stagesT A E mk T B.2 arr B.1 1 hi
  let log ← A.dom.empty (n + 1)
  return ⟨E, live, hi, t.1, rest, log⟩

variable {A E mk} {K : Kit A} {Z : Grid} {T : ℕ} {B : Array (List Ranked)} {PM : Price}

variable (A) in
/-- `piecesT` and `piecesS` have the same number and the same cells; the array has the cells `0 … h/T+1`; the empty cell costs two steps. -/
theorem piecesT_same (n T : ℕ) (Z : List Point) : (piecesT A n T Z).val.1 = (piecesS A n T Z).val.1 ∧ (∀ a, (piecesT A n T Z).val.2.getD a [] = (piecesS A n T Z).val.2.getD a []) ∧
    (piecesT A n T Z).val.2.size = (piecesT A n T Z).val.1 + 2 ∧ (piecesT A n T Z).cost = (piecesS A n T Z).cost + 2 := by
  simp only [piecesT, piecesS, val_bind, val_pure, cost_bind, cost_pure, val_replicateL, cost_replicateL, val_toArrayL, cost_toArrayL, List.length_replicate]
  generalize traverseL _ Z = l
  have small : ∀ r ∈ l.val, r.1 / T ≤ (topS l.val).val / T := fun r hr => Nat.div_le_div_right ((topS_ok l.val).1 r hr)
  have fl := fun (k : ℕ) (hk : (topS l.val).val / T < k) => fillS_ok T (List.replicate k ([] : List Ranked)).toArray l.val fun r hr => by
    simp only [List.size_toArray, List.length_replicate]; exact (small r hr).trans_lt hk
  have nil : ∀ k a, (List.replicate k ([] : List Ranked)).toArray.getD a [] = [] := fun k a => by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate]; split_ifs <;> rfl
  obtain ⟨s2, v2, c2⟩ := fl ((topS l.val).val / T + 2) (by omega)
  obtain ⟨_, v1, c1⟩ := fl ((topS l.val).val / T + 1) (by omega)
  refine ⟨trivial, fun a => by rw [v1, v2, nil, nil], by rw [s2]; simp, by rw [c1, c2]; omega⟩

/-- The work of the build, per point, source and strip. -/
def stageC (K : Kit A) (PM : Price) (n : ℕ) : ℕ := K.pT.unit n (rc n) + K.pD.unit (n + 1) 0 + 2 * PM.unit n (K.ec n) + 3 * K.pN.unit n 0 + 40

/-- One stage: its strip, its log and its selector. -/
theorem stageT_ok (hmk : MakeGood mk K.iS PM) (e : EnvOk K E Z) (hT : 1 ≤ T) (hZ : InGrid E.X E.Y Z) (past : ∀ z ∈ Z, Past (low E.X E.Y E.src) z) (a : ℕ) {lo hi : Cut}
    (h1 : Reads (cutAt E.X E.Y T Z a) (cutS E.X E.Y lo) (rc E.n)) (h2 : Reads (cutAt E.X E.Y T Z (a + 1)) (cutS E.X E.Y hi) (rc E.n)) :
    let t := A.strip.build E.n E.X E.Y (cutS E.X E.Y lo) (cutS E.X E.Y hi) (piece T Z a)
    let l := A.dom.empty (E.n + 1)
    let s := mk E.src.toArray E.X E.Y (eyes A E lo hi t.val.1 l.val) t.val.2
    StageOk K E Z (cutAt E.X E.Y T Z a) (cutAt E.X E.Y T Z (a + 1)) (between (cutAt E.X E.Y T Z a) (cutAt E.X E.Y T Z (a + 1)) Z) T (fun _ => Z)
        ⟨lo, hi, t.val.1, s.val, l.val⟩ ∧
      t.cost + l.cost + s.cost + 20 * ((piece T Z a).length + 1) ≤ stageC K PM E.n * ((piece T Z a).length + 1) := by
  intro t l s
  have w := walls_at e hT hZ past a
  obtain ⟨t1, t2, t3⟩ := (K.strip E.n (rc E.n) E.X E.Y _ _ e.hX e.hY e.hn w.cutP w.cutQ w.under).1 _ _ (piece T Z a) h1 h2 w.old.1 w.old.2
  have d := (K.dom (E.n + 1)).1
  have fr : ∀ i < E.src.length, (shelf E Z (cutAt E.X E.Y T Z a) (cutAt E.X E.Y T Z (a + 1)) (piece T Z a) (piece T Z a) fun _ _ => 0).From i Z :=
    fun i _ => ⟨hZ, between_cuts K.rankS hZ e.hX e.hY hT a, fun p hp x _ _ => by
      have hp : E.src[i]? = some p := hp
      change base E.src Z i _ + 0 = _
      rw [base, hp]; exact add_zero _⟩
  have b := hmk E.n (K.ec E.n) _ _ (good e w fr) (see e w h1 h2 t1 d.1) t.val.2 ⟨Z, fr⟩ rfl t2
  have c : t.val.2.length ≤ 2 * (piece T Z a).length := cells_length K.unitS w.old.1 w.cutP w.cutQ w.under t2
  rw [between_cuts K.rankS hZ e.hX e.hY hT a]
  refine ⟨⟨h1, h2, t1, ⟨_, _, w, d.1, b.1, fr⟩, piece_height K.heightS hZ hT a⟩, ?_⟩
  have c1 : s.cost ≤ PM.unit E.n (K.ec E.n) * (2 * (piece T Z a).length + 1) := b.2.trans (Nat.mul_le_mul_left _ (by omega))
  have c2 : t.cost ≤ K.pT.unit E.n (rc E.n) * ((piece T Z a).length + 1) := t3
  have c3 : l.cost ≤ K.pD.unit (E.n + 1) 0 := d.2
  unfold stageC
  generalize PM.unit E.n (K.ec E.n) = u at *
  generalize K.pT.unit E.n (rc E.n) = v at *
  generalize K.pD.unit (E.n + 1) 0 = x at *
  generalize (piece T Z a).length = m at *
  nlinarith [Nat.zero_le (u * m), Nat.zero_le (x * m), Nat.zero_le (K.pN.unit E.n 0 * (m + 1))]

theorem stagesT_ok (hmk : MakeGood mk K.iS PM) (e : EnvOk K E Z) (hT : 1 ≤ T) (hZ : InGrid E.X E.Y Z) (past : ∀ z ∈ Z, Past (low E.X E.Y E.src) z) (hB : Pieces T Z B) :
    ∀ (c a : ℕ) (lo : Cut), (∀ z ∈ Z, lv Z z / T < a + c) → Reads (cutAt E.X E.Y T Z a) (cutS E.X E.Y lo) (rc E.n) →
      Chain K E Z Z T (cutAt E.X E.Y T Z a) (stagesT A E mk T B E.src.toArray c a lo).val ∧ (stagesT A E mk T B E.src.toArray c a lo).val.length = c ∧
        (stagesT A E mk T B E.src.toArray c a lo).cost ≤ stageC K PM E.n * ((rest T Z a).length + c) + 3 * (rest T Z (a + 1)).length + 1 := by
  intro c
  induction c with
  | zero =>
    intro a lo top _
    refine ⟨?_, rfl, by simp [stagesT]⟩
    change above E.X E.Y (layer T Z a) = _
    rw [layer_nil hT fun z hz => by simpa using top z hz]
  | succ c ih =>
    intro a lo top h1
    have hn : E.X ≤ E.n := by have := e.hn; have := e.hY; omega
    have h2 := layer_reads hT hZ hB e.hX hn (a + 1)
    have s := stageT_ok hmk e hT hZ past a h1 h2
    have r := ih (a + 1) _ (fun z hz => by have := top z hz; omega) h2
    have ly := (layerS_ok hT hB (a + 1)).2
    simp only [stagesT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_mapL, cost_mapL, hB.pts, hB.len, List.length_cons]
    refine ⟨⟨_, s.1, r.1⟩, by rw [r.2.1], ?_⟩
    have c1 := s.2
    have c2 := r.2.2
    have sp := rest_split T Z a
    have sp' := rest_split T Z (a + 1)
    rw [sp, show (piece T Z a).length + (rest T Z (a + 1)).length + (c + 1) = ((piece T Z a).length + 1) + ((rest T Z (a + 1)).length + c) by ring,
      Nat.mul_add]
    omega

theorem buildT_ok (hmk : MakeGood mk K.iS PM) {n H : ℕ} {X Y : ℤ} {V : ℤ → ℤ} {src : List Point} (v : ℤ → Steps ℤ) (hT : 1 ≤ T) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n)
    (hV : IsCut X Y V) (ha : Antichain src) (hs : src.length ≤ n)
    (ho : ∀ p ∈ src, vertex V (p.2 - p.1) = p ∧ 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y) (hZ : InGrid X Y Z)
    (hp : ∀ z ∈ Z, Past V z ∧ ∀ p ∈ src, z.1 ≠ p.1 ∧ z.2 ≠ p.2) (hH : lis (Z.map Prod.snd) ≤ H) :
    LegOk K Z Z T (buildT A mk n T X Y v src Z).val ∧
      ((buildT A mk n T X Y v src Z).val.env.n = n ∧ (buildT A mk n T X Y v src Z).val.env.X = X ∧ (buildT A mk n T X Y v src Z).val.env.Y = Y ∧
        (buildT A mk n T X Y v src Z).val.env.src = src) ∧ (buildT A mk n T X Y v src Z).val.rest.length ≤ H / T ∧
      (buildT A mk n T X Y v src Z).cost ≤ 4 * stageC K PM n * (Z.length + src.length + 1 + H / T) := by
  have sn := K.snap n src Z hZ.sorted hZ.keys ha (fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · have := hZ.box z hz; omega
    · have := ho z hz; omega) fun z hz p hq => (hp z hz).2 p hq
  have pc : Pieces T Z (piecesT A n T Z).val.2 ∧ (piecesT A n T Z).val.1 ≤ H / T ∧ (∀ z ∈ Z, lv Z z / T ≤ (piecesT A n T Z).val.1) ∧
      (piecesT A n T Z).cost ≤ (3 * K.pN.unit n 0 + 12) * (Z.length + 1 + H / T) := by
    have p := piecesS_ok (A := A) (K := K) (T := T) hZ hn hX hY hH
    obtain ⟨q1, q2, -, q4⟩ := piecesT_same A n T Z
    refine ⟨fun a => (q2 a).trans (p.1 a), q1 ▸ p.2.1, q1 ▸ p.2.2.1, ?_⟩
    rw [q4, show 3 * K.pN.unit n 0 + 12 = 3 * K.pN.unit n 0 + 10 + 2 by ring, Nat.add_mul]
    have := p.2.2.2; omega
  have cc := cornersS_val src 0 []
  have cl := cornersS_cost src 0 []
  have hlo : (cornersS src 0 []).val.toArray.toList = (corners src 0).reverse := by rw [cc, List.append_nil]
  set E : Env γ := ⟨n, X, Y, src, (A.snap.build n src Z).val⟩ with hE
  have e : EnvOk K E Z := ⟨hX, hY, hn, ha, hs, fun p hp => (ho p hp).2, fun p hp => low_src ho hV ha hp, sn.2⟩
  have past : ∀ z ∈ Z, Past (low X Y src) z := fun z hz => low_past ho hV (hZ.box z hz) (hp z hz).1
  have h1 := low_reads (X := X) (Y := Y) ho ha hs hlo
  have h2 := layer_reads (T := T) hT hZ pc.1 hX (show X ≤ n by omega) 1
  have hL := low_cut hX hY src
  have c1 := cut_ok (T := T) K.rankS hZ hX hY 1
  have un : Under X Y (low X Y src) (cutAt X Y T Z 1) := cut_under hZ hT hL 1 fun z hz _ => past z hz
  have b0 := between_low K.rankS hZ hX hY hT past
  have st := (K.strip n (rc n) X Y _ _ hX hY hn hL c1.1 un).1 _ _ (piece T Z 0) h1 h2 (inGrid_sub hZ (piece_sub T Z 0)) (by
    rw [← b0, between_between])
  have rs := stagesT_ok hmk (T := T) (B := (piecesT A n T Z).val.2) e hT hZ past pc.1 (piecesT A n T Z).val.1 1 _
    (fun z hz => by have := pc.2.2.1 z hz; omega) h2
  have dm := (K.dom (n + 1)).1
  have lv := live_ok (K := K) Z _ _ dm.1 fun z hz => by have := hZ.box z hz; unfold Fit; omega
  simp only [zero_add] at lv
  simp only [buildT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_mapL, cost_mapL, val_toArrayL, cost_toArrayL, pc.1.pts, pc.1.len]
  refine ⟨⟨e, hZ, past, lv.1, ⟨_, c1.1, un, h2, by rw [b0]; exact st.1, by rw [b0]; exact piece_height K.heightS hZ hT 0, rs.1⟩,
    ⟨_, dm.1, fun i p w hq _ _ => ?_⟩⟩, ⟨trivial, trivial, trivial, trivial⟩, by rw [rs.2.1]; exact pc.2.1, ?_⟩
  · have hq : src[i]? = some p := hq
    change base src Z i _ + 0 = _
    rw [base, hq]; exact add_zero _
  · have len : (cornersS src 0 []).val.length = src.length + 1 := by rw [cc, List.append_nil, List.length_reverse, corners_length]
    rw [cl, len]
    have k1 := pc.2.2.2
    have k2 := sn.1
    have k3 := dm.2
    have k4 := lv.2
    have k5 := (layerS_ok hT pc.1 1).2
    have k6 := st.2.2
    have k7 := rs.2.2
    simp only [hE] at k7
    have k8 := pc.2.1
    have s0 := (piece_sub T Z 0).length_le
    have s1 := (piece_sub T Z 1).length_le
    have s2 : (rest T Z 1).length ≤ Z.length := List.length_filter_le _ _
    have s3 : (rest T Z (1 + 1)).length ≤ Z.length := List.length_filter_le _ _
    have k7' : stageC K PM n * ((rest T Z 1).length + (piecesT A n T Z).val.1) ≤ stageC K PM n * (Z.length + H / T) := by gcongr
    have k6' := k6.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right s0 1))
    refine le_trans (b := 1 + (src.length + 1 + (src.length + 1 + 1) + (src.length + 1)) + (3 * K.pN.unit n 0 + 12) * (Z.length + 1 + H / T) +
      K.pN.unit n 0 * (Z.length + src.length + 1) + 2 * K.pD.unit (n + 1) 0 + ((K.pD.unit (n + 1) 0 + 1) * Z.length + 1) + 3 * (Z.length + 1) +
      (Z.length + 1) + K.pT.unit n (rc n) * (Z.length + 1) + (stageC K PM n * (Z.length + H / T) + 3 * Z.length + 1)) ?_ ?_
    · omega
    · have eB : stageC K PM n = K.pT.unit n (rc n) + K.pD.unit (n + 1) 0 + 2 * PM.unit n (K.ec n) + 3 * K.pN.unit n 0 + 40 := rfl
      generalize stageC K PM n = B at *
      generalize PM.unit n (K.ec n) = u at *
      generalize K.pT.unit n (rc n) = v at *
      generalize K.pD.unit (n + 1) 0 = x at *
      generalize K.pN.unit n 0 = y at *
      generalize H / T = q at *
      generalize Z.length = m at *
      generalize src.length = k at *
      obtain ⟨W, hW⟩ : ∃ W, W = m + k + 1 + q := ⟨_, rfl⟩
      rw [← hW]
      have a1 : (3 * y + 12) * (m + 1 + q) ≤ 3 * (y * W) + 12 * W := (Nat.mul_le_mul_left _ (show _ ≤ W by omega)).trans_eq (by ring)
      have a2 : y * (m + k + 1) ≤ y * W := Nat.mul_le_mul_left _ (by omega)
      have a3 : (x + 1) * m ≤ x * W + W := (Nat.mul_le_mul_left _ (show _ ≤ W by omega)).trans_eq (by ring)
      have a4 : v * (m + 1) ≤ v * W := Nat.mul_le_mul_left _ (by omega)
      have a5 : B * (m + q) ≤ B * W := Nat.mul_le_mul_left _ (by omega)
      have a6 : x ≤ x * W := Nat.le_mul_of_pos_right _ (by omega)
      have a7 : B * W = v * W + x * W + 2 * (u * W) + 3 * (y * W) + 40 * W := by rw [eB]; ring
      rw [mul_assoc]
      omega

end RangeLIS.PaperText.Cube.Layer
