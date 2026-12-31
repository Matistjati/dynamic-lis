import RangeLIS.Curve.BHighBirth
import RangeLIS.Curve.BHighEvent
import RangeLIS.Curve.BOrdGood
import RangeLIS.Curve.SProgLists

/-!
# B4, a high cell: its state after each event, the birth and one event

**Paper:** `lem:small`, `lem:small-lists`.

**`HighIs`**: the log follows the events on the span (`Track`); the layers are those of the birth; each version belongs to the points of its date; and each version is one event (`StepIs`).
**`high_build`**: true at the birth, `≲ 1 + m`; `high_event`: stays true, `≲ S`; `HighIs.rest`: a date without an event on the span.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf (Term band sorted_band mem_band strip layersS layersS_spec layersS_cost)
open RangeLIS.BelowHalf.Piece (Turns Keep winOf Rim mem_layers)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS PE PF PR : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

/-- The event that makes the version number `i + 1`: it happens between the dates `cur` and `cur + 1`, and the points of the span did not change since the version `i`. -/
structure MoveIs (q : Site) (t : Term) (lays : List Lay) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ d d' : ℕ) (v : List (LayVer σl)) (κ cur : ℕ) (a : Bool × Point) : Prop where
  date : d' = cur + 1 ∧ s₀ ≤ cur
  act : act cur = some a ∧ t.Sees a.2.2
  same : band (Z cur) t.l t.w = band (Z d) t.l t.w
  step : List.Forall₂ (fun l v => StepIs q t l (Z cur) (Z (cur + 1)) a.1 a.2 v κ) lays v

/-- **A high cell until the date `now`.** -/
structure HighIs (K : Kit σs σl) (V : Keep σs σl) (q : Site) (c : High σl) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now k κ : ℕ) (date : ℕ → ℕ) (ver : ℕ → List (LayVer σl)) : Prop where
  track : Track q.n c.log (evT c.t act) s₀ now date ver
  lays : ∀ l ∈ c.lays, LayIs q c.t (Z s₀) k l κ
  count : c.lays.length = q.ws.length
  /-- the layers that were drawn, an empty one replaced by a copy -/
  draws : c.lays.map (fun l => l.ps.toList) = (fullT (layersS q.M q.ws (band (Z s₀) c.t.l c.t.w)).val.2).val
  state : ∀ i ≤ c.log.size, List.Forall₂ (fun l v => VerIs K V q c.t k l (Z (date i)) i v) c.lays (ver i)
  move : ∀ i < c.log.size, ∃ cur a, MoveIs q c.t c.lays Z act s₀ (date i) (date (i + 1)) (ver (i + 1)) κ cur a

theorem HighIs.rest {c : High σl} {k κ : ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} (h : HighIs K V q c Z act s₀ now k κ date ver) (h0 : evT c.t act now = 0) : HighIs K V q c Z act s₀ (now + 1) k κ date ver :=
  ⟨h.track.keep h0, h.lays, h.count, h.draws, h.state, h.move⟩

/-- The span has the points of the version. -/
theorem HighIs.quiet {c : High σl} {k κ : ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} {last : ℕ} (h : HighIs K V q c Z act s₀ now k κ date ver) (hs : Story q Z act s₀ last) (hl : now ≤ last) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) :
    band (Z s) c.t.l c.t.w = band (Z (date (evs (evT c.t act) s₀ s))) c.t.l c.t.w := by
  obtain ⟨a, b, c, -⟩ := h.track.quiet h1 h2
  exact hs.quiet a b (h2.trans hl) c

/-- All prices of a high cell. -/
def highPrice (PL PE PF PR : Price) : {P : Price // ∀ n, 40 * lg n + 20 + (Log.price₂.1).unit n 0 + 2 * (birthPrice PL PE PF).1.unit n 0 ≤ P.unit n 0 ∧ 2 * (Log.price₂.1).unit n 0 + 16 * (stepPrice PL PE PR).1.unit n 0 + 2 ≤ P.unit n 0 ∧
    (birthPrice PL PE PF).1.unit n 0 + (stepPrice PL PE PR).1.unit n 0 ≤ P.unit n 0} := by
  obtain ⟨Q, hQ⟩ : Cheap fun n _ => (40 * lg n + 20 + (Log.price₂.1).unit n 0 + 2 * (birthPrice PL PE PF).1.unit n 0) + (2 * (Log.price₂.1).unit n 0 + 16 * (stepPrice PL PE PR).1.unit n 0 + 2) := by cheap
  exact ⟨Q, fun n => by have := hQ n 0; beta_reduce at this; exact ⟨by omega, by omega, by omega⟩⟩

theorem Fixed.Good.mono' {F : Fixed} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {A C : BelowHalf.Meet.Mat} {κ κ' n : ℕ} (h : F.Good ht x₀ x₁ z₀ z₁ A C κ n) (hκ : κ ≤ κ') : F.Good ht x₀ x₁ z₀ z₁ A C κ' n :=
  ⟨h.axis, h.depth, fun x a b => let ⟨p, q, r⟩ := h.lo x a b; ⟨p, q, r.trans hκ⟩, fun j a b => let ⟨p, q, r⟩ := h.hi j a b; ⟨p, q, r.trans hκ⟩,
    fun x j l r a b c d e f g => let ⟨p, q⟩ := h.ask x j l r a b c d e f g; ⟨p, q.trans hκ⟩⟩

theorem LayIs.mono {t : Term} {Z₀ : List Point} {k : ℕ} {l : Lay} {κ κ' : ℕ} (h : LayIs q t Z₀ k l κ) (hκ : κ ≤ κ') : LayIs q t Z₀ k l κ' :=
  { h with fix := ⟨h.fix.1, Fixed.Good.mono' h.fix.2 hκ⟩ }

theorem StepIs.mono {t : Term} {l : Lay} {Y Y' : List Point} {up : Bool} {z : Point} {v : LayVer σl} {κ κ' : ℕ} (h : StepIs q t l Y Y' up z v κ) (hκ : κ ≤ κ') : StepIs q t l Y Y' up z v κ' :=
  let ⟨⟨I, a1, a2⟩, J, b1, b2⟩ := h.index
  { h with index := ⟨⟨I, a1, fun B hB => ⟨(a2 B hB).1, (a2 B hB).2.trans hκ⟩⟩, J, b1, fun B hB => ⟨(b2 B hB).1, (b2 B hB).2.trans hκ⟩⟩ }

/-! ### The birth -/

/-- With one layer that is not empty, all layers of `fullT` are nonempty and among the given ones. -/
theorem full_spec {Ps : List (List Point)} (h : ∃ P ∈ Ps, P ≠ []) : (fullT Ps).val.length = Ps.length ∧ (∀ P ∈ (fullT Ps).val, P ∈ Ps ∧ P ≠ []) ∧ (fullT Ps).cost = 2 * (Ps.length + 1) := by
  obtain ⟨P₀, h1, h2⟩ := h
  have e : (fullT Ps).val = Ps.map fun P => if P.isEmpty then (Ps.filter fun P => !P.isEmpty).headD [] else P := rfl
  have hd : (Ps.filter fun P => !P.isEmpty).headD [] ∈ Ps ∧ (Ps.filter fun P => !P.isEmpty).headD [] ≠ [] := by
    have m : P₀ ∈ Ps.filter fun P => !P.isEmpty := List.mem_filter.2 ⟨h1, by simpa using h2⟩
    cases c : Ps.filter fun P => !P.isEmpty with
    | nil => rw [c] at m; exact absurd m List.not_mem_nil
    | cons Q Qs =>
      have := List.mem_filter.1 (c ▸ List.mem_cons_self : Q ∈ Ps.filter fun P => !P.isEmpty)
      exact ⟨this.1, by simpa using this.2⟩
  refine ⟨by rw [e, List.length_map], fun P hP => ?_, by simp only [fullT, cost_bind, cost_filterL, cost_mapL]; omega⟩
  rw [e] at hP
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
  split_ifs with c
  · exact hd
  · exact ⟨hQ, by simpa using c⟩

/-- Some drawn layer is not empty: a pair of the term has a contact. -/
theorem some_layer (hG : Given q Z act s₀ now) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) (hk : e.term.kind = .high) : ∃ P ∈ (layersS q.M q.ws e.pts).val.2, P ≠ [] := by
  have T := term_in hG he
  have hY := hG.story.holds le_rfl hG.story.span
  have d := hG.dense e he hk s₀ le_rfl hG.story.span e.term.l e.term.v ⟨le_rfl, T.site.1, le_rfl, T.site.2.1, T.site.2.2.1⟩
  by_contra hn
  push_neg at hn
  have len : (layersS q.M q.ws e.pts).val.2.length = q.ws.length := by rw [(layersS_spec (by rw [T.pts]; exact sorted_band hY.sorted _ _) q.ws).2, List.length_map]
  have all : Nat.card {γ : Fin (layersS q.M q.ws e.pts).val.2.length // ¬ Contact q (Z s₀) ((layersS q.M q.ws e.pts).val.2.get γ) e.term.l e.term.v} = (layersS q.M q.ws e.pts).val.2.length := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun γ hc => ?_), Nat.card_fin]
    obtain ⟨v, hv, -⟩ := hc
    rw [hn _ (List.get_mem _ γ)] at hv
    exact absurd hv List.not_mem_nil
  dsimp only at d
  rw [all, len] at d
  have := hG.site.sample; have := hG.site.words.1
  nlinarith

/-- **The birth of a high cell**, `≲ 1 + m`. -/
theorem high_build (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hF : FixedGood PF) (PR : Price) (hG : Given q Z act s₀ now) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) (hk : e.term.kind = .high) : let r := highBuildT K q s₀ e
    r.val.t = e.term ∧ (∃ k date ver, HighIs K V q r.val Z act s₀ s₀ k ((highPrice PL PE PF PR).1.unit q.n 0) date ver) ∧ r.cost ≤ q.unit (highPrice PL PE PF PR).1 1 * (e.pts.length + 1) := by
  have hq := hG.site
  have T := term_in hG he
  have hY := hG.story.holds le_rfl hG.story.span
  have hS : Sorted e.pts := by rw [T.pts]; exact sorted_band hY.sorted _ _
  have hn : e.pts.length ≤ q.n := by rw [T.pts]; exact (List.length_filter_le _ _).trans hY.size
  have hw : e.term.l ≤ e.term.w := T.site.1.trans T.site.2.2.2
  obtain ⟨p1, -, p3⟩ := (highPrice PL PE PF PR).2 q.n
  set H := DynLIS.lis (e.pts.map Prod.snd) with hH
  obtain ⟨l1, l2⟩ := layersS_spec (B := q.M) hS q.ws
  have hH2 : q.S ≤ 2 * H := by
    have h1 := (T.high hk).1
    have h2 := lis_strip hY hw T.labels.1 T.labels.2
    rw [← T.pts, ← hH] at h2
    have h3 := hq.scale_le
    rw [← h2] at h1
    have h1' : q.M * q.quota ≤ H := by exact_mod_cast h1
    omega
  have Hm : H ≤ e.pts.length := (DynLIS.lis_le_length _).trans (by rw [List.length_map])
  have cl := BelowHalf.Piece.climb_spec (H := H) (S := 800 * q.S) H 0 (by
    have := (Nat.lt_two_pow_self (n := H)).le
    rw [Nat.zero_add]; exact this.trans (Nat.le_mul_of_pos_left _ (by have := hq.bins; omega)))
  rw [pow_zero, Nat.mul_one] at cl
  obtain ⟨-, c2, c3, c4⟩ := cl
  obtain ⟨f1, f2, f3⟩ := full_spec (some_layer hG he hk)
  have fin : (layersS q.M q.ws e.pts).val.2.length = q.ws.length := by rw [l2, List.length_map]
  set k := (BelowHalf.Piece.climb H H (800 * q.S) 0).val with hkd
  have kH : k ≤ H := by
    rcases c3 with c3 | c3
    · omega
    · have := (Nat.lt_two_pow_self (n := k - 1)).le
      have : 2 ^ (k - 1) ≤ 800 * q.S * 2 ^ (k - 1) := Nat.le_mul_of_pos_left _ (by have := hq.bins; omega)
      omega
  have one : ∀ P ∈ (fullT (layersS q.M q.ws e.pts).val.2).val, let R := layBuildT K q e k P
      LayIs q e.term (Z s₀) k R.val.1 ((birthPrice PL PE PF).1.unit q.n 0) ∧ VerIs K V q e.term k R.val.1 (Z s₀) 0 R.val.2 ∧ R.cost ≤ (birthPrice PL PE PF).1.unit q.n 0 * ((q.M + 1) * (e.pts.length + 1)) := fun P hP => by
    obtain ⟨m1, m2⟩ := f2 P hP
    obtain ⟨r, hr⟩ := mem_layers hS m1
    exact lay_build hK hE hF hq hY T hH2 m2 hr ⟨c2, c3⟩
  obtain ⟨t1, t2⟩ := each_spec (layBuildT K q e k) (fullT (layersS q.M q.ws e.pts).val.2).val fun P hP => (one P hP).2.2
  set Ps := (fullT (layersS q.M q.ws e.pts).val.2).val with hPs
  set R := traverseL (layBuildT K q e k) Ps with hR
  have ab : List.Forall₂ (fun l v => VerIs K V q e.term k l (Z s₀) 0 v) (R.val.map Prod.fst) (R.val.map Prod.snd) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun x hx => ?_
    rw [t1] at hx
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
    exact (one P hP).2.1
  obtain ⟨L1, L2, L3⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).1 s₀ (R.val.map Prod.snd) (fun i => s₀ + i) (fun _ => R.val.map Prod.snd) (fun a b h => Nat.add_lt_add_left h _) rfl rfl
  have def_ : highBuildT K q s₀ e = (do
      let r ← layersS q.M q.ws e.pts
      let k ← BelowHalf.Piece.climb r.1 r.1 (800 * q.S) 0
      let Ps ← fullT r.2
      let l ← traverseL (layBuildT K q e k) Ps
      let a ← mapL Prod.fst l
      let b ← mapL Prod.snd l
      let L ← Log.start q.n s₀ b
      let A ← toArrayL a
      return ⟨e.term, A, L⟩) := rfl
  have v : (highBuildT K q s₀ e).val = ⟨e.term, (R.val.map Prod.fst).toArray, (Log.start q.n s₀ (R.val.map Prod.snd)).val⟩ := by
    rw [def_]; simp only [val_bind, val_pure, l1, val_mapL, val_toArrayL]; rfl
  have w : (highBuildT K q s₀ e).cost = (layersS q.M q.ws e.pts).cost + ((BelowHalf.Piece.climb H H (800 * q.S) 0).cost + ((fullT (layersS q.M q.ws e.pts).val.2).cost + (R.cost + (R.val.length + 1 + (R.val.length + 1 + ((Log.start q.n s₀ (R.val.map Prod.snd)).cost + (R.val.length + 1 + 0))))))) := by
    rw [def_]; simp only [cost_bind, cost_pure, l1, cost_mapL, val_mapL, cost_toArrayL, List.length_map]; rfl
  have Rl : R.val.length = q.ws.length := by rw [t1, List.length_map, f1, fin]
  intro r
  change r.val = _ at v; change r.cost = _ at w
  refine ⟨by rw [v], ⟨k, fun i => s₀ + i, fun _ => R.val.map Prod.snd, ?_⟩, ?_⟩
  · rw [v]
    refine ⟨Track.start L1 rfl L2, fun l hl => ?_, by change (R.val.map Prod.fst).length = _; rw [List.length_map, Rl], ?_, fun i hi => ?_, fun i hi => absurd hi (by change ¬ i < Log.size _; rw [L2]; omega)⟩
    · change l ∈ R.val.map Prod.fst at hl
      rw [t1, List.map_map] at hl
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hl
      exact (one P hP).1.mono (by omega)
    · change (R.val.map Prod.fst).map _ = (fullT (layersS q.M q.ws (band (Z s₀) e.term.l e.term.w)).val.2).val
      rw [← T.pts, t1, List.map_map, List.map_map]
      exact (List.map_congr_left fun P _ => rfl).trans (List.map_id _)
    · change i ≤ Log.size _ at hi
      obtain rfl : i = 0 := by rw [L2] at hi; omega
      exact ab
  · rw [w, c4, f3, Rl]
    have lc := layersS_cost (B := q.M) hn q.ws
    rw [f1, fin] at t2
    rw [fin]
    have M1 := hq.bins.1
    generalize hm : e.pts.length + 1 = m at *
    generalize hb : (birthPrice PL PE PF).1.unit q.n 0 = b at *
    generalize hg : (Log.price₂.1).unit q.n 0 = g at *
    have x1 : m ≤ (q.M * (q.ws.length + 1)) * m := Nat.le_mul_of_pos_left _ (by positivity)
    have x2 : q.ws.length + 1 ≤ (q.M * (q.ws.length + 1)) * m := by
      calc _ ≤ q.M * (q.ws.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    have x3 : (q.ws.length) * m ≤ (q.M * (q.ws.length + 1)) * m := Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    have x4 : (b * ((q.M + 1) * m) + 1) * (q.ws.length + 1) ≤ 2 * (b * (q.M * (q.ws.length + 1) * m)) + (q.ws.length + 1) := by
      have : b * ((q.M + 1) * m) ≤ b * (2 * q.M * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      calc _ ≤ (b * (2 * q.M * m) + 1) * (q.ws.length + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    generalize hA : (q.M * (q.ws.length + 1)) * m = A at *
    have x5 : (40 * lg q.n + 5 * q.ws.length) * m ≤ 40 * lg q.n * A + 5 * A := by
      calc _ = 40 * lg q.n * m + 5 * (q.ws.length * m) := by ring
        _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ x1) (Nat.mul_le_mul_left _ x3)
    have x6 : g ≤ g * A := Nat.le_mul_of_pos_right _ (by omega)
    have x7 := Nat.mul_le_mul_right A p1
    have x8 : (40 * lg q.n + 20 + g + 2 * b) * A = 40 * lg q.n * A + 20 * A + g * A + 2 * (b * A) := by ring
    have x9 : q.unit (highPrice PL PE PF PR).1 1 * m = (highPrice PL PE PF PR).1.unit q.n 0 * A := by unfold Site.unit; rw [pow_one, ← hA]; ring
    rw [x9]
    omega

end RangeLIS.Curve.Little
