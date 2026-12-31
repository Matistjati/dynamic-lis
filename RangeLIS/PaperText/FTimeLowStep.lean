import RangeLIS.PaperText.FTimeSave

/-!
# An event in the span of a low rectangle: value and steps

"So an event in the span of a low rectangle takes `Õ(S)` time on average."  The account (`credit`) has a part for the ages of the pieces of each route, and one for the events since the last date of
`Save`.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame)
open DynLIS.CubeOuter (lg)
open RouteData (meets)

variable {ρ γ τ ν : Type} {n κ W Q r : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {V : KitInv ρ γ τ ν} {K : Kit ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop} {vs : ℤ × ℤ → γ} {e : Ev} {es : List Ev}

theorem wave_at_outside {w : Wave} {t : ℤ} (h : ¬ (w.lo ≤ t ∧ t ≤ w.hi)) : w.at t = 0 := ite_eq_right h

/-- An event with a height outside of the range of a route: every version stays right. -/
theorem still {D : RouteData r} (hD : D.Ok) (G : K.Good V cov n D.S κ) (he : e.Ok P) (hr : ¬ D.inRange e) {B : ℤ × ℤ → Finset Pt} {A : ℤ × ℤ → ℕ} {Ps : List (ℤ × ℤ)}
    (hPs : ∀ L, D.isPiece L → L ∈ Ps) {ps : List (TPiece γ)} {ls : List (TLine ρ γ ν)} (h1 : List.Forall₂ (PieceSim D V n P B A vs) Ps ps)
    (h2 : List.Forall₂ (LineSim D V P vs (backs D)) (nums r) ls) :
    List.Forall₂ (PieceSim D V n (e.app P) B A vs) Ps ps ∧ List.Forall₂ (LineSim D V (e.app P) vs (backs D)) (nums r) ls := by
  have ln : ∀ L, D.lst L (e.app P) = D.lst L P := fun L => RouteData.lst_off he fun k => hr k.2
  refine ⟨h1.imp fun L p h => ⟨h.slab, h.ver, by rw [ln]; exact h.geo, h.base, h.age, by rw [ln]; exact h.pts⟩, h2.imp fun i l h => ?_⟩
  have pr : ∀ a s, (D.v i).2 ≤ s → s ≤ D.xp → prof P (D.v i) a s = prof (e.app P) (D.v i) a s := fun a s s1 s2 => by
    unfold prof
    rw [ch_event he fun k => hr ⟨(hD.inside i).1.trans_lt k.1.2, (k.2.2 : e.c.2 ≤ s).trans s2⟩]
  refine ⟨h.num, h.src, both_imp h.cells fun L c hL hc' => ⟨hc'.slab, hc'.ver, G.vec_congr hc'.inp (pr _), ?_⟩, G.vec_congr h.out (pr _)⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hPs L ⟨i, List.mem_reverse.1 hL⟩)
  rw [ln]
  exact G.name_congr ((List.forall₂_iff_get.1 h1).2 k hk (h1.length_eq ▸ hk)).geo hc'.name (pr _)

variable {D : LowData} {st : LowSt}

/-- The program state `L` belongs to the state `st` of the procedures. -/
structure LowSim (D : LowData) (χ : Fin Q → ℕ) (V : KitInv ρ γ τ ν) (n : ℕ) (st : LowSt) (L : TLow ρ γ τ ν) : Prop where
  inv : ∃ Ps, D.Inv χ st Ps
  bwd : RouteSim D.bwd V n D.pathB st.b L.bwd
  low : ∃ P₀ vs₀ vs, List.Forall₂ (PieceSim D.fwd V n st.P st.f.birth st.f.age vs) D.pathF L.fwd.pieces ∧ List.Forall₂ (LineSim D.fwd V st.P vs (backs D.fwd)) (nums 1) L.fwd.lines ∧
    Saves D V P₀ vs₀ L.saved.toList ∧ LogSim D V P₀ vs₀ L.log st.P vs
  first : ∃ s, L.saved.toList[0]? = some (D.x₁, s)
  size : L.saved.size ≤ n
  count : L.count = st.log.length ∧ L.log.length = st.log.length

/-- What each event since the last date of `Save` puts aside for the next one: "`Õ(HR/G)` for each of the `G` events before it". -/
def share' (κ n g W G : ℕ) : ℕ := savePrice κ n g W / G + 1

/-- The account. -/
def credit (D : LowData) (κ n W : ℕ) (st : LowSt) : ℕ :=
  foreRate κ D.S D.pathF.length * ages D.pathF st.f.age + 9 * κ * D.S * ages D.pathB st.b.age + share' κ n D.pathF.length W D.G * st.log.length

/-- The amortised price of an event in the span. -/
def lowPrice (D : LowData) (κ n W : ℕ) : ℕ := 40 * κ * (D.S + D.pathF.length + 1) + 40 * κ * (D.S + 2 * D.pathB.length) + share' κ n D.pathF.length W D.G

/-- The change of `q` that is written into the log. -/
theorem noteT_spec (hD : D.Ok) (bP : st.b.P = turn D.X D.n st.P) {ws : List Wave} (h0 : ¬ D.bwd.inRange (e.turn D.X D.n) → ws = [])
    (h1 : D.bwd.inRange (e.turn D.X D.n) → List.Forall₂ (fun i w => ∀ j, (D.bwd.v i).2 ≤ j → j ≤ D.bwd.xp →
      prof ((e.turn D.X D.n).app st.b.P) (D.bwd.v i) D.bwd.X j = prof st.b.P (D.bwd.v i) D.bwd.X j + w.at j) (nums 1) ws) {s : ℤ} (s1 : D.x₁ ≤ s) :
    qf (e.app st.P) D.X D.μ s = qf st.P D.X D.μ s + (noteT D ws).at s := by
  have hr : D.bwd.inRange (e.turn D.X D.n) ↔ D.x₁ < e.c.2 ∧ e.c.2 ≤ D.μ := by
    change D.n - D.μ < D.n + 1 - e.c.2 ∧ D.n + 1 - e.c.2 ≤ D.n - D.x₁ ↔ _
    omega
  by_cases h : D.bwd.inRange (e.turn D.X D.n)
  · have := h1 h
    rw [show nums 1 = [0] from rfl] at this
    obtain ⟨w, ws', hw, -, rfl⟩ := List.forall₂_cons_left_iff.1 this
    by_cases c : s ≤ D.μ
    · have k := hw (D.n - s) (by change D.n - D.μ ≤ _; omega) (by change _ ≤ D.n - D.x₁; omega)
      rw [bP, ← turn_app] at k
      change ((ch (turn D.X D.n (e.app st.P)) (turnV D.X D.n (D.X, D.μ)) (D.X, D.n - s) : ℕ) : ℤ) = (ch (turn D.X D.n st.P) (turnV D.X D.n (D.X, D.μ)) (D.X, D.n - s) : ℕ) + _ at k
      rw [LowData.turned, LowData.turned] at k
      unfold qf
      rw [ite_eq_left c, ite_eq_left c, k]
      congr 1
      unfold Wave.at noteT
      simp only
      split_ifs <;> first | rfl | (exfalso; omega)
    · unfold qf
      rw [ite_eq_right c, ite_eq_right c, wave_at_outside]
      · rfl
      · unfold noteT; simp only; omega
  · rw [h0 h]
    have : (noteT D []).at s = 0 := wave_at_none (show ¬ Wave.none.lo ≤ Wave.none.hi by decide) s
    rw [this, add_zero]
    rw [hr] at h
    exact (same_event h).qf s1 le_rfl

/-- **An event.** -/
theorem eventL_spec (H : LowPlan D n) (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hcF : Covers D.fwd χ D.pathF cov) (hcB : Covers D.bwd χ D.pathB cov)
    {L : TLow ρ γ τ ν} (hL : LowSim D χ V n st L) (he : e.Ok st.P) (hs : 0 < e.c.1 ∧ e.c.1 ≤ D.X) (good : D.AllGood χ st (e :: es)) (hW : tr (e.app st.P) 0 D.X D.x₁ D.μ ≤ W) :
    let q := eventL K D L e
    LowSim D χ V n (D.step χ st e) q.val ∧ q.cost + credit D κ n W (D.step χ st e) ≤ credit D κ n W st + if D.fwd.inRange e then lowPrice D κ n W else 0 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := good
  have g6 := LowData.allGood_head g5
  have hD := H.ok
  obtain ⟨⟨Ps, I⟩, hb, ⟨P₀, vs₀, vs, f1, f2, f3, f4⟩, hfirst, hsize, hcount⟩ := hL
  have I' := LowData.step_inv hD I he g1 g2 g3 g4 g6.1
  have he' : (e.turn D.X D.n).Ok st.b.P := by rw [I.bP]; exact turn_ok he
  have hX' : (e.turn D.X D.n).c.1 ≤ D.bwd.X := by change D.X + 1 - e.c.1 ≤ D.X; omega
  have sb : (D.step χ st e).b = D.bwd.step χ st.b (e.turn D.X D.n) := by unfold LowData.step; simp only; split_ifs <;> rfl
  have g2' : D.bwd.GoodAt χ (D.bwd.step χ st.b (e.turn D.X D.n)) ((e.turn D.X D.n).app st.b.P) := by
    have := g6.2; rw [sb, RouteData.step_P] at this; exact this
  have E := eventT_spec H.bwd G hκ hcB I.bInv he' hX' g4 g2' hb
  have one' := Ev.one_app I.one he
  by_cases hr : D.fwd.inRange e
  swap
  · -- outside of the span
    have hrb : ¬ D.bwd.inRange (e.turn D.X D.n) := fun k => hr (by
      have k' : D.n - D.μ < D.n + 1 - e.c.2 ∧ D.n + 1 - e.c.2 ≤ D.n - D.x₁ := k
      have := hD.ends
      change D.x₁ < e.c.2 ∧ e.c.2 ≤ D.z₂; omega)
    have sf : D.fwd.step χ st.f e = { st.f with P := e.app st.f.P } := ite_eq_right hr
    have sb' : D.bwd.step χ st.b (e.turn D.X D.n) = { st.b with P := (e.turn D.X D.n).app st.b.P } := ite_eq_right hrb
    have ss : D.step χ st e = ⟨e.app st.P, D.fwd.step χ st.f e, D.bwd.step χ st.b (e.turn D.X D.n), st.saved, st.log⟩ := ite_eq_right hr
    intro q
    have hq : q = pure L := ite_eq_right hr
    have eb : eventT K D.bwd.S D.bwd.xm D.bwd.xp L.bwd (e.turn D.X D.n).c (e.turn D.X D.n).ins = pure (L.bwd, [], []) := ite_eq_right hrb
    rw [eb] at E
    obtain ⟨p1, p2⟩ := still (LowData.fwd_ok hD) G he hr (fun L ⟨i, h⟩ => h) f1 f2
    rw [hq, ite_eq_right hr]
    refine ⟨⟨I', by rw [ss]; exact E.1, ⟨P₀, vs₀, vs, by rw [ss, sf]; exact p1, by rw [ss]; exact p2, f3, ?_⟩, hfirst, hsize, by rw [ss]; exact hcount⟩, ?_⟩
    · rw [ss]
      exact .skip f4 (fun L => RouteData.lst_off he fun k => hr k.2) fun s s1 => (same_event hr).qf s1 hD.ends
    · rw [ss, sf, sb']; simp [credit]
  -- in the span
  obtain ⟨E1, E2, -, E4⟩ := E
  obtain ⟨a1, a2, a3, a4⟩ := ticketsT_spec G hκ H.fwd.ok H.fwd.low H.fwd.high I.one he hr (B := st.f.birth) (A := st.f.age) (Ls := D.pathF) (fun L hL => ⟨H.fwd.slab hL, I.fInv.young L, fun _ =>
    hcF st.f.birth _ L hL (I.fInv.births L) one' (g3 hr 0 L hL)⟩) f1
  have hMs : ∀ i, ∀ L ∈ D.fwd.path i, Moved D.fwd V st.P e vs (nextV K e vs) (tickV K e vs) L ∧ (meets e L → L ∈ D.pathF.filter fun L => meets e L) := fun i L hL =>
    ⟨a3 L hL, fun m => List.mem_filter.2 ⟨hL, by simpa using m⟩⟩
  obtain ⟨b1, -, b3⟩ := passesT_spec G H.fwd.ok I.one he hs.2 hMs f2
  rw [← a2] at b1 b3
  set b := eventT K D.S (D.n - D.μ) (D.n - D.x₁) L.bwd (turnPt D.X D.n e.c) e.ins with hbb
  change RouteSim D.bwd V n D.pathB _ b.val.1 at E1
  change b.cost + _ ≤ _ at E4
  set t := ticketsT K e.c e.ins L.fwd.pieces with ht
  set l := passesT K e.c.1 t.val.2 L.fwd.lines with hl
  have dq : ∀ s, D.x₁ ≤ s → s ≤ D.z₂ → qf (e.app st.P) D.X D.μ s = qf st.P D.X D.μ s + (noteT D b.val.2.1).at s := fun s s1 _ =>
    noteT_spec hD I.bP (fun h => by
      have : b = pure (L.bwd, [], []) := ite_eq_right h
      exact congrArg (fun q => q.val.2.1) this) E2 s1
  -- no piece is built again
  obtain ⟨nb, -⟩ := LowData.no_rebuild (χ := χ) hD I e
  have na : (D.fwd.step χ st.f e).age = older e st.f.age := by
    have hgap := hD.gap
    unfold RouteData.step
    rw [ite_eq_left hr]
    funext M
    have h1 := I.young M
    have h2 := I.short
    simp only [older]
    split_ifs with c1 c2
    · exfalso; change st.f.age M + 1 = D.S at c2; omega
    · rfl
    · rfl
  have few1 : (D.pathF.filter fun L => meets e L).length ≤ 1 := H.fwd.few e.c.1
  have ag : ages D.pathF (older e st.f.age) ≤ ages D.pathF st.f.age + 1 := by
    have : ∀ Ps : List (ℤ × ℤ), ages Ps (older e st.f.age) = ages Ps st.f.age + (Ps.filter fun L => meets e L).length := by
      intro Ps
      induction Ps with
      | nil => rfl
      | cons M Ps ih =>
        unfold ages at ih ⊢
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
        by_cases m : meets e M
        · rw [List.filter_cons_of_pos (by simpa using m), List.length_cons, show older e st.f.age M = st.f.age M + 1 from ite_eq_left m]; omega
        · rw [List.filter_cons_of_neg (by simpa using m), show older e st.f.age M = st.f.age M from ite_eq_right m]; omega
    rw [this]; omega
  have hlog : LogSim D V P₀ vs₀ (⟨noteT D b.val.2.1, e.c.1, t.val.2⟩ :: L.log) (e.app st.P) (nextV K e vs) := by
    rw [a2]
    exact .add f4 he hs (fun L hL => hMs 0 L (List.mem_reverse.1 hL)) (List.length_filter_le _ _) dq
  set st1 : LowSt := ⟨e.app st.P, D.fwd.step χ st.f e, D.bwd.step χ st.b (e.turn D.X D.n), st.saved, st.log ++ [(D.qChange χ st e, e.sgn, e.ticket st.P)]⟩ with hst1
  set L1 : TLow ρ γ τ ν := ⟨⟨t.val.1, l.val.1⟩, b.val.1, L.saved, ⟨noteT D b.val.2.1, e.c.1, t.val.2⟩ :: L.log, L.count + 1⟩ with hL1
  have ss : D.step χ st e = if st.log.length + 1 = D.G then D.save χ st1 else st1 := ite_eq_left hr
  have p1 : List.Forall₂ (PieceSim D.fwd V n st1.P st1.f.birth st1.f.age (nextV K e vs)) D.pathF L1.fwd.pieces := by
    change List.Forall₂ (PieceSim D.fwd V n (e.app st.P) (D.fwd.step χ st.f e).birth (D.fwd.step χ st.f e).age (nextV K e vs)) D.pathF t.val.1
    rw [nb, na]; exact a1
  -- the steps without `Save`
  have hS : 1 ≤ D.S := H.fwd.ok.size
  have cost1 : 1 * (b.cost + (t.cost + l.cost)) + foreRate κ D.S D.pathF.length * ages D.pathF st1.f.age + 9 * κ * D.S * ages D.pathB st1.b.age + share' κ n D.pathF.length W D.G ≤
      foreRate κ D.S D.pathF.length * ages D.pathF st.f.age + 9 * κ * D.S * ages D.pathB st.b.age + lowPrice D κ n W := by
    change 1 * (b.cost + (t.cost + l.cost)) + foreRate κ D.S D.pathF.length * ages D.pathF (D.fwd.step χ st.f e).age + 9 * κ * D.S * ages D.pathB (D.bwd.step χ st.b (e.turn D.X D.n)).age + _ ≤ _
    rw [na]
    have r1 : reach D.fwd e.c.1 0 ≤ D.pathF.length := by
      unfold reach; split_ifs
      · exact List.length_filter_le _ _
      · exact Nat.zero_le _
    have r2 := pairs_one D.bwd (e.turn D.X D.n).c.1
    change D.bwd.pairs _ ≤ D.pathB.length at r2
    unfold eventPrice at E4
    change b.cost + 9 * κ * D.S * _ ≤ 9 * κ * D.S * _ + 20 * κ * (1 + 1) * (D.S + D.pathB.length + _) at E4
    rw [show nums 1 = [0] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at b3
    change t.cost ≤ _ + 2 * κ * D.S * _ at a4
    have q1 : foreRate κ D.S D.pathF.length * ages D.pathF (older e st.f.age) ≤ foreRate κ D.S D.pathF.length * ages D.pathF st.f.age + foreRate κ D.S D.pathF.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ag
    have q2 : 2 * κ * D.S * (D.pathF.filter fun L => meets e L).length ≤ 2 * κ * D.S := (Nat.mul_le_mul_left _ few1).trans (Nat.mul_one _).le
    have q3 : (2 * κ + 1) * reach D.fwd e.c.1 0 ≤ (2 * κ + 1) * D.pathF.length := Nat.mul_le_mul_left _ r1
    have q4 : 20 * κ * (1 + 1) * (D.S + D.pathB.length + D.bwd.pairs (e.turn D.X D.n).c.1) ≤ 40 * κ * (D.S + 2 * D.pathB.length) := by
      rw [show 20 * κ * (1 + 1) = 40 * κ by ring]; exact Nat.mul_le_mul_left _ (by omega)
    have q5 : foreRate κ D.S D.pathF.length + (D.pathF.length + 1 + 2 * κ * D.S) + (1 + ((2 * κ + 1) * D.pathF.length + (1 + 2 + κ))) ≤ 40 * κ * (D.S + D.pathF.length + 1) := by
      unfold foreRate
      nlinarith [Nat.mul_le_mul_right D.pathF.length (show 3 ≤ κ by omega)]
    unfold lowPrice
    omega
  intro q
  by_cases hsv : st.log.length + 1 = D.G
  · -- a date of `Save`
    rw [ite_eq_left hsv] at ss
    have hq : q = b >>= fun b => ticketsT K e.c e.ins L.fwd.pieces >>= fun t => passesT K e.c.1 t.2 L.fwd.lines >>= fun l =>
        if L.count + 1 = D.G then saveT K D ⟨⟨t.1, l.1⟩, b.1, L.saved, ⟨noteT D b.2.1, e.c.1, t.2⟩ :: L.log, L.count + 1⟩ else return ⟨⟨t.1, l.1⟩, b.1, L.saved, ⟨noteT D b.2.1, e.c.1, t.2⟩ :: L.log, L.count + 1⟩ :=
      ite_eq_left hr
    have hcn : L.count + 1 = D.G := by rw [hcount.1]; exact hsv
    have ev : q.val = (saveT K D L1).val := by rw [hq]; simp only [val_bind, ← ht, ← hl, ite_eq_left hcn, ← hL1]
    have ec : q.cost = b.cost + (t.cost + (l.cost + (saveT K D L1).cost)) := by rw [hq]; simp only [cost_bind, ← ht, ← hl, ite_eq_left hcn, ← hL1]
    have bP1 : st1.b.P = turn D.X D.n st1.P := by
      change (D.bwd.step χ st.b (e.turn D.X D.n)).P = turn D.X D.n (e.app st.P)
      rw [RouteData.step_P, I.bP, turn_app]
    obtain ⟨s1, s2⟩ := saveT_spec (st := st1) (L := L1) (W := W) H G hκ hcF one' bP1 (fun L => by
      change (D.fwd.step χ st.f e).age L ≤ D.S
      rw [na]
      have : st.f.age L < D.S := I.fInv.young L
      unfold older; split_ifs <;> omega) (by have := g6.1; rw [ss] at this; exact this) hW E1 p1 b1
    obtain ⟨vs₁, w1, w2, w3⟩ := s1.now
    rw [ite_eq_left hr, ev, ec]
    have sl : (D.step χ st e).log = [] := by rw [ss]; rfl
    refine ⟨⟨I', by rw [ss]; exact s1.bwd, ⟨e.app st.P, vs₁, vs₁, by rw [ss]; exact w1, by rw [ss]; exact w2, w3, by rw [s1.log, LowData.step_P]; exact .nil⟩, s1.first, s1.size,
      by rw [sl, s1.count, s1.log]; exact ⟨rfl, rfl⟩⟩, ?_⟩
    have paid : savePrice κ n D.pathF.length W ≤ share' κ n D.pathF.length W D.G * st.log.length + share' κ n D.pathF.length W D.G := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, hsv]
      unfold share'
      exact (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by have := hD.gap; omega)).le
    unfold credit
    rw [sl, ss]
    change _ + (foreRate κ D.S D.pathF.length * ages D.pathF (D.renew st1).age + 9 * κ * D.S * ages D.pathB st1.b.age + _ * 0) ≤ _
    omega
  · rw [ite_eq_right hsv] at ss
    have hcn : ¬ L.count + 1 = D.G := by rw [hcount.1]; exact hsv
    have hq : q = b >>= fun b => ticketsT K e.c e.ins L.fwd.pieces >>= fun t => passesT K e.c.1 t.2 L.fwd.lines >>= fun l =>
        if L.count + 1 = D.G then saveT K D ⟨⟨t.1, l.1⟩, b.1, L.saved, ⟨noteT D b.2.1, e.c.1, t.2⟩ :: L.log, L.count + 1⟩ else return ⟨⟨t.1, l.1⟩, b.1, L.saved, ⟨noteT D b.2.1, e.c.1, t.2⟩ :: L.log, L.count + 1⟩ :=
      ite_eq_left hr
    have ev : q.val = L1 := by rw [hq]; simp only [val_bind, ← ht, ← hl, ite_eq_right hcn, val_pure, ← hL1]
    have ec : q.cost = b.cost + (t.cost + l.cost) := by rw [hq]; simp only [cost_bind, ← ht, ← hl, ite_eq_right hcn, cost_pure, add_zero]
    have sl : st1.log.length = st.log.length + 1 := by rw [hst1]; simp
    rw [ite_eq_left hr, ev, ec, ss]
    refine ⟨⟨by rw [← ss]; exact I', E1, ⟨P₀, vs₀, nextV K e vs, p1, b1, f3, hlog⟩, hfirst, hsize, by rw [sl]; exact ⟨by rw [hL1]; simp only [hcount.1], by rw [hL1]; simp only [List.length_cons, hcount.2]⟩⟩, ?_⟩
    unfold credit
    rw [sl, Nat.mul_succ]
    omega

end RangeLIS.PaperText.Below
