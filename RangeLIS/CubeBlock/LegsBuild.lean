module

public import RangeLIS.CubeBlock.LegsRank

/-!
# The build

`stage_ok`: one stage, for piece `a ≥ 1` with the cuts below and above it. `stages_ok`: all of them; a piece is read a constant number of times,
so the sum over the pieces is the number of the points (`rest_split`). `live_ok`: the store of the present points. `build_ok`: the whole build
gives `LegOk` for the height `T`, with at most `H / T` later stages.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

variable {γ τ σ δ : Type} {A : Parts γ τ σ δ} {K : Kit A} {E : Env γ} {Z : Grid} {T : ℕ} {B : Array (List Ranked)}

/-- The work of the build, per point and per source and strip. -/
def Kit.bc (K : Kit A) (n : ℕ) : ℕ := K.pT.unit n (rc n) + K.pD.unit (n + 1) 0 + 2 * K.pS.unit n (K.ec n) + 3 * K.pN.unit n 0 + 40

theorem piece_sub (T : ℕ) (Z : Grid) (a : ℕ) : List.Sublist (piece T Z a) Z := List.filter_sublist

theorem layer_reads {X Y : ℤ} (hT : 1 ≤ T) (hZ : InGrid X Y Z) (hB : Pieces T Z B) {n : ℕ} (hX : 0 ≤ X) (hn : X ≤ n) (a : ℕ) :
    Reads (cutAt X Y T Z a) (cutS X Y (layerS T B a).val) (rc n) := by
  have l := (layerS_ok hT hB a).1
  unfold cutAt
  rw [← l]
  refine cutS_reads _ (l ▸ layer_fall hZ.sorted _) ?_
  have w := length_le_width hZ
  have s := (List.filter_sublist (l := Z) (p := fun z => decide (rank Z z = a * T + 1))).length_le
  have : (layerS T B a).val.size = (layer T Z a).length := by rw [← l, Array.length_toList]
  rw [this]; unfold layer; omega

theorem walls_at (e : EnvOk K E Z) (hT : 1 ≤ T) (hZ : InGrid E.X E.Y Z) (past : ∀ z ∈ Z, Past (low E.X E.Y E.src) z) (a : ℕ) :
    Walls E (cutAt E.X E.Y T Z a) (cutAt E.X E.Y T Z (a + 1)) (piece T Z a) := by
  have c := fun a => cut_ok (T := T) K.rankS hZ e.hX e.hY a
  refine ⟨(c a).1, (c (a + 1)).1, cut_under hZ hT (c a).1 (a + 1) fun z hz l => ?_, cut_under hZ hT (low_cut e.hX e.hY _) a fun z hz _ => past z hz,
    K2.tight_mono (c a).2 fun w hw => ?_, inGrid_sub hZ (piece_sub T Z a), ?_⟩
  · exact (cut_past K.rankS hZ e.hX e.hY hT a hz).2 (by omega)
  · obtain ⟨m, r⟩ := List.mem_filter.1 hw
    refine List.mem_filter.2 ⟨m, ?_⟩
    rw [decide_eq_true_eq, rank_lv] at r
    rw [decide_eq_true_eq, show lv Z w = a * T by omega, Nat.mul_div_cancel _ (by omega)]
  · rw [← between_cuts K.rankS hZ e.hX e.hY hT a, between_between]

/-- One stage: its strip, its log and its selector. -/
theorem stage_ok (e : EnvOk K E Z) (hT : 1 ≤ T) (hZ : InGrid E.X E.Y Z) (past : ∀ z ∈ Z, Past (low E.X E.Y E.src) z) (a : ℕ) {lo hi : Cut}
    (h1 : Reads (cutAt E.X E.Y T Z a) (cutS E.X E.Y lo) (rc E.n)) (h2 : Reads (cutAt E.X E.Y T Z (a + 1)) (cutS E.X E.Y hi) (rc E.n)) :
    let t := A.strip.build E.n E.X E.Y (cutS E.X E.Y lo) (cutS E.X E.Y hi) (piece T Z a)
    let l := A.dom.empty (E.n + 1)
    let s := A.sel.build E.n E.X E.Y (eyes A E lo hi t.val.1 l.val) E.src t.val.2
    StageOk K E Z (cutAt E.X E.Y T Z a) (cutAt E.X E.Y T Z (a + 1)) (between (cutAt E.X E.Y T Z a) (cutAt E.X E.Y T Z (a + 1)) Z) T (fun _ => Z)
        ⟨lo, hi, t.val.1, s.val, l.val⟩ ∧
      t.cost + l.cost + s.cost + 20 * ((piece T Z a).length + 1) ≤ K.bc E.n * ((piece T Z a).length + E.src.length + 1) := by
  intro t l s
  have w := walls_at e hT hZ past a
  obtain ⟨t1, t2, t3⟩ := (K.strip E.n (rc E.n) E.X E.Y _ _ e.hX e.hY e.hn w.cutP w.cutQ w.under).1 _ _ (piece T Z a) h1 h2 w.old.1 w.old.2
  have d := (K.dom (E.n + 1)).1
  have fr : ∀ i < E.src.length, (shelf E Z (cutAt E.X E.Y T Z a) (cutAt E.X E.Y T Z (a + 1)) (piece T Z a) (piece T Z a) fun _ _ => 0).From i Z :=
    fun i _ => ⟨hZ, between_cuts K.rankS hZ e.hX e.hY hT a, fun p hp x _ _ => by
      have hp : E.src[i]? = some p := hp
      change base E.src Z i _ + 0 = _
      rw [base, hp]; exact add_zero _⟩
  have b := (K.sel E.n (K.ec E.n) _ _ (good e w fr) (see e w h1 h2 t1 d.1)).1 t.val.2 ⟨Z, fr⟩ rfl t2
  have c : t.val.2.length ≤ 2 * (piece T Z a).length := cells_length K.unitS w.old.1 w.cutP w.cutQ w.under t2
  rw [between_cuts K.rankS hZ e.hX e.hY hT a]
  refine ⟨⟨h1, h2, t1, ⟨_, _, w, d.1, b.1, fr⟩, piece_height K.heightS hZ hT a⟩, ?_⟩
  have c1 : s.cost ≤ K.pS.unit E.n (K.ec E.n) * (2 * (piece T Z a).length + E.src.length + 1) := b.2.trans (Nat.mul_le_mul_left _ (by
    change t.val.2.length + E.src.length + 1 ≤ _; omega))
  have c2 : t.cost ≤ K.pT.unit E.n (rc E.n) * ((piece T Z a).length + 1) := t3
  have c3 : l.cost ≤ K.pD.unit (E.n + 1) 0 := d.2
  unfold Kit.bc
  generalize K.pS.unit E.n (K.ec E.n) = u at *
  generalize K.pT.unit E.n (rc E.n) = v at *
  generalize K.pD.unit (E.n + 1) 0 = x at *
  generalize (piece T Z a).length = m at *
  generalize E.src.length = k at *
  nlinarith [Nat.zero_le (u * m), Nat.zero_le (u * k), Nat.zero_le (v * k), Nat.zero_le (x * m), Nat.zero_le (x * k),
    Nat.zero_le (K.pN.unit E.n 0 * (m + k + 1))]

/-- The points of the pieces from `a` on. -/
def rest (T : ℕ) (Z : Grid) (a : ℕ) : Grid := Z.filter fun z => decide (a ≤ lv Z z / T)

theorem filter_split (l : Grid) (f : Point → ℕ) (a : ℕ) : (l.filter fun z => decide (a ≤ f z)).length =
    (l.filter fun z => decide (f z = a)).length + (l.filter fun z => decide (a + 1 ≤ f z)).length := by
  simp only [← List.countP_eq_length_filter]
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    split_ifs <;> omega

theorem rest_split (T : ℕ) (Z : Grid) (a : ℕ) : (rest T Z a).length = (piece T Z a).length + (rest T Z (a + 1)).length :=
  filter_split Z (fun z => lv Z z / T) a

theorem stages_ok (e : EnvOk K E Z) (hT : 1 ≤ T) (hZ : InGrid E.X E.Y Z) (past : ∀ z ∈ Z, Past (low E.X E.Y E.src) z) (hB : Pieces T Z B) :
    ∀ (c a : ℕ) (lo : Cut), (∀ z ∈ Z, lv Z z / T < a + c) → Reads (cutAt E.X E.Y T Z a) (cutS E.X E.Y lo) (rc E.n) →
      Chain K E Z Z T (cutAt E.X E.Y T Z a) (stagesS A E T B c a lo).val ∧ (stagesS A E T B c a lo).val.length = c ∧
        (stagesS A E T B c a lo).cost ≤ K.bc E.n * ((rest T Z a).length + c * (E.src.length + 1)) + 3 * (rest T Z (a + 1)).length + 1 := by
  intro c
  induction c with
  | zero =>
    intro a lo top _
    refine ⟨?_, rfl, by simp [stagesS]⟩
    change above E.X E.Y (layer T Z a) = _
    rw [layer_nil hT fun z hz => by simpa using top z hz]
  | succ c ih =>
    intro a lo top h1
    have hn : E.X ≤ E.n := by have := e.hn; have := e.hY; omega
    have h2 := layer_reads hT hZ hB e.hX hn (a + 1)
    have s := stage_ok e hT hZ past a h1 h2
    have r := ih (a + 1) _ (fun z hz => by have := top z hz; omega) h2
    have ly := (layerS_ok hT hB (a + 1)).2
    simp only [stagesS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_mapL, cost_mapL, hB.pts, hB.len, List.length_cons]
    refine ⟨⟨_, s.1, r.1⟩, by rw [r.2.1], ?_⟩
    have c1 := s.2
    have c2 := r.2.2
    have sp := rest_split T Z a
    have sp' := rest_split T Z (a + 1)
    rw [Nat.succ_mul, sp, show (piece T Z a).length + (rest T Z (a + 1)).length + (c * (E.src.length + 1) + (E.src.length + 1)) =
      ((piece T Z a).length + E.src.length + 1) + ((rest T Z (a + 1)).length + c * (E.src.length + 1)) by ring, Nat.mul_add]
    omega

/-! ### The rest of the build -/

theorem count_cons (z : Point) (l : Grid) (s t : ℤ) : count (z :: l) s t = (if z.1 < s ∧ z.2 < t then 1 else 0) + count l s t := by
  unfold count; rw [List.map_cons, List.sum_cons]

theorem live_ok {n : ℕ} : ∀ (l : List Point) (d : δ) (F : ℤ → ℤ → ℤ), K.iD n d F → (∀ z ∈ l, Fit n z.1 ∧ Fit n z.2) →
    K.iD n (liveS A l d).val (fun s t => F s t + count l s t) ∧ (liveS A l d).cost ≤ (K.pD.unit n 0 + 1) * l.length + 1 := by
  intro l
  induction l with
  | nil => intro d F h _; simpa [liveS, count] using h
  | cons z l ih =>
    intro d F h fit
    have f := fit z (by simp)
    have a := ((K.dom n).2 d F h).1 z.1 z.2 1 f.1 f.2
    have r := ih _ _ a.1 fun w hw => fit w (by simp [hw])
    simp only [liveS, val_bind, cost_bind, cost_tick, List.length_cons]
    refine ⟨?_, by have := a.2; have := r.2; rw [Nat.mul_succ]; omega⟩
    convert r.1 using 3
    rw [count_cons, add_assoc]

theorem build_ok {n H : ℕ} {X Y : ℤ} {V : ℤ → ℤ} {src : List Point} (v : ℤ → Steps ℤ) (hT : 1 ≤ T) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n)
    (hV : IsCut X Y V) (ha : Antichain src) (hs : src.length ≤ n)
    (ho : ∀ p ∈ src, vertex V (p.2 - p.1) = p ∧ 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y) (hZ : InGrid X Y Z)
    (hp : ∀ z ∈ Z, Past V z ∧ ∀ p ∈ src, z.1 ≠ p.1 ∧ z.2 ≠ p.2) (hH : lis (Z.map Prod.snd) ≤ H) :
    LegOk K Z Z T (buildS A n T X Y v src Z).val ∧
      ((buildS A n T X Y v src Z).val.env.n = n ∧ (buildS A n T X Y v src Z).val.env.X = X ∧ (buildS A n T X Y v src Z).val.env.Y = Y ∧
        (buildS A n T X Y v src Z).val.env.src = src) ∧ (buildS A n T X Y v src Z).val.rest.length ≤ H / T ∧
      (buildS A n T X Y v src Z).cost ≤ 4 * K.bc n * (Z.length + (src.length + 1) * (1 + H / T)) := by
  have sn := K.snap n src Z hZ.sorted hZ.keys ha (fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · have := hZ.box z hz; omega
    · have := ho z hz; omega) fun z hz p hq => (hp z hz).2 p hq
  have pc := piecesS_ok (A := A) (K := K) (T := T) hZ hn hX hY hH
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
  have rs := stages_ok (T := T) (B := (piecesS A n T Z).val.2) e hT hZ past pc.1 (piecesS A n T Z).val.1 1 _
    (fun z hz => by have := pc.2.2.1 z hz; omega) h2
  have dm := (K.dom (n + 1)).1
  have lv := live_ok (K := K) Z _ _ dm.1 fun z hz => by have := hZ.box z hz; unfold Fit; omega
  simp only [zero_add] at lv
  simp only [buildS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_mapL, cost_mapL, val_toArrayL, cost_toArrayL, pc.1.pts, pc.1.len]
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
    have k7' : K.bc n * ((rest T Z 1).length + (piecesS A n T Z).val.1 * (src.length + 1)) ≤ K.bc n * (Z.length + H / T * (src.length + 1)) := by
      gcongr
    have k6' := k6.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right s0 1))
    refine le_trans (b := 1 + (src.length + 1 + (src.length + 1 + 1)) + (3 * K.pN.unit n 0 + 10) * (Z.length + 1 + H / T) +
      K.pN.unit n 0 * (Z.length + src.length + 1) + 2 * K.pD.unit (n + 1) 0 + ((K.pD.unit (n + 1) 0 + 1) * Z.length + 1) + 3 * (Z.length + 1) +
      (Z.length + 1) + K.pT.unit n (rc n) * (Z.length + 1) + (K.bc n * (Z.length + H / T * (src.length + 1)) + 3 * Z.length + 1)) ?_ ?_
    · omega
    · have eB : K.bc n = K.pT.unit n (rc n) + K.pD.unit (n + 1) 0 + 2 * K.pS.unit n (K.ec n) + 3 * K.pN.unit n 0 + 40 := rfl
      generalize K.bc n = B at *
      generalize K.pS.unit n (K.ec n) = u at *
      generalize K.pT.unit n (rc n) = v at *
      generalize K.pD.unit (n + 1) 0 = x at *
      generalize K.pN.unit n 0 = y at *
      generalize H / T = q at *
      generalize Z.length = m at *
      generalize src.length = k at *
      obtain ⟨W, hW⟩ : ∃ W, W = m + (k + 1) * (1 + q) := ⟨_, rfl⟩
      have eW : W = m + k + 1 + q * (k + 1) := by rw [hW]; ring
      have q0 : q ≤ q * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
      rw [← hW]
      have a1 : (3 * y + 10) * (m + 1 + q) ≤ 3 * (y * W) + 10 * W := (Nat.mul_le_mul_left _ (show _ ≤ W by omega)).trans_eq (by ring)
      have a2 : y * (m + k + 1) ≤ y * W := Nat.mul_le_mul_left _ (by omega)
      have a3 : (x + 1) * m ≤ x * W + W := (Nat.mul_le_mul_left _ (show _ ≤ W by omega)).trans_eq (by ring)
      have a4 : v * (m + 1) ≤ v * W := Nat.mul_le_mul_left _ (by omega)
      have a5 : B * (m + q * (k + 1)) ≤ B * W := Nat.mul_le_mul_left _ (by omega)
      have a6 : x ≤ x * W := Nat.le_mul_of_pos_right _ (by omega)
      have a7 : B * W = v * W + x * W + 2 * (u * W) + 3 * (y * W) + 40 * W := by rw [eB]; ring
      rw [mul_assoc]
      omega

end DynLIS.CubeBlock.K8
