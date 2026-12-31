import RangeLIS.Curve.BKitDefs
import RangeLIS.Curve.BTriEvent
import RangeLIS.Curve.CContracts

/-!
# B4: what one state says of a high cell stays true later

**Paper:** `lem:small`, `lem:small-lists`.

**`Track.same`**: in a later state of the same log every date of a version until `now` is the same, and there is no new one until `now`.
**`cell_same`**: a high cell keeps its corners and its layers (`lays`): ranges, numbers, pivots, the solver of the birth, and the copy for an empty draw, which is chosen at the birth.
**`full_at`**, **`HighIs.layer_of`**: the copy rule by index: a draw that is not empty is the layer with its own number, an empty one is replaced by the first draw that is not empty.
**`same_high`**: so `SameHigh` of the composition holds for the kit of one cell, for any two states of its life (`Frame.same`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open DynLIS.CubeOuter (Price)
open RangeLIS.BelowHalf.Piece (Keep)
open Ind (HighKit)
open Ind.Comp (SameHigh adoptAt)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Parts} {q : Site} {Z : ℕ → List WaveLIS.Point} {act : ℕ → Act} {s₀ now now' : ℕ}

/-- **The dates of the versions are fixed.** -/
theorem Track.same {α : Type} {n : ℕ} {L L' : Log α} {ev : ℕ → ℕ} {date date' : ℕ → ℕ} {ver ver' : ℕ → α} (h : Track n L ev s₀ now date ver) (h' : Track n L' ev s₀ now' date' ver') (hn : now ≤ now') :
    L.size ≤ L'.size ∧ (∀ i ≤ L.size, date' i = date i) ∧ ∀ i ≤ L'.size, date' i ≤ now → i ≤ L.size := by
  have le : L.size ≤ L'.size := by rw [h.size, h'.size]; exact evs_mono ev h.le hn
  have lo : ∀ i ≤ L.size, s₀ ≤ date i := fun i _ => h.zero ▸ h.is.mono.monotone (Nat.zero_le _)
  have lo' : ∀ i ≤ L'.size, s₀ ≤ date' i := fun i _ => h'.zero ▸ h'.is.mono.monotone (Nat.zero_le _)
  refine ⟨le, fun i hi => ?_, fun i hi hd => ?_⟩
  · have a : date' i ≤ date i := (h'.when i (hi.trans le) _ (lo i hi) ((h.past i hi).trans hn)).2 (h.date_eq hi).ge
    exact le_antisymm a ((h.when i hi _ (lo' i (hi.trans le)) (a.trans (h.past i hi))).2 (h'.date_eq (hi.trans le)).ge)
  · rw [h.size, ← h'.date_eq hi]
    exact evs_mono ev (lo' i hi) hd

/-- **The adoption dates that the composition reads**: the versions, then numbers after `E`. -/
theorem adopt_date {c : High σl} {ev : ℕ → ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} (h : Track q.n c.log ev s₀ now date ver) {E : ℕ} (hE : now ≤ E) (γ : ℕ) (l : Lay) (i : ℕ) :
    adoptAt (c.stand K q γ l) E i = if i ≤ c.log.size then date i else E + (i - c.log.size) := by
  obtain ⟨-, g, -, f, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 c.log date ver h.is
  have e : (c.log.find E).val = c.log.size := by
    rw [(f E (h.zero ▸ h.le.trans hE)).1.2]
    exact Nat.findGreatest_eq_iff.2 ⟨le_rfl, fun _ => (h.past _ le_rfl).trans hE, fun i a b => absurd b (not_le.2 a)⟩
  have e' : ((c.stand K q γ l).A.find E).val = c.log.size := e
  unfold adoptAt
  simp only [e']
  by_cases hi : i ≤ c.log.size
  · rw [if_pos hi, if_pos hi]
    change (do let v ← c.log.get i; return (v.map Prod.fst).getD 0 : Steps ℕ).val = _
    simp only [Steps.val_bind, Steps.val_pure, (g i hi).1]
    rfl
  · rw [if_neg hi, if_neg hi]

/-! ### What the kit reads, in terms of lists -/

theorem kit_mark (K : Kit σs σl) (x : SmallHigh σs σl) (γ : ℕ) (p : ℤ) : ((highKit K).mark x γ p).val = ((x.c.lays[γ]?).map fun l => l.pt p).getD (0, 0) ∧ ((highKit K).mark x γ p).cost = 1 := by
  simp only [highKit, Steps.val_bind, Steps.val_pure, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure, High.arr_at, and_self]

theorem kit_stay (K : Kit σs σl) (x : SmallHigh σs σl) (γ : ℕ) (s : Bool) : (highKit K).stay x γ s = if s then x.last.getD γ noFix else ((x.c.lays[γ]?).map Lay.fix).getD noFix := by
  have e : x.fin.getD γ noFix = x.last.getD γ noFix := by
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]; exact congrArg (·.getD noFix) Array.getElem?_toList.symm
  simp only [highKit, High.arr_at, e]

theorem kit_grab (K : Kit σs σl) (x : SmallHigh σs σl) (t : ℕ) : let L := pairsT x.c.lays ((x.c.log.at_ t).val.getD [])
    ((highKit K).grab x t).val = (x.q, L.val.toArray) ∧ ((highKit K).grab x t).cost = (x.c.log.at_ t).cost + (L.cost + (L.val.length + 1)) := ⟨rfl, rfl⟩

theorem kit_leg (K : Kit σs σl) (q : Site) (L : List (Lay × LayVer σl)) (γ : ℕ) : (highKit K).leg (q, L.toArray) γ = match L[γ]? with
    | some (l, v) => (readA K q l v.st, readC K q l v.st)
    | none => (fun _ _ => return 0, fun _ _ => return 0) := by
  simp only [highKit, List.getElem?_toArray]
  cases L[γ]? <;> rfl

/-- **`SameHigh` for one small high cell**: `x` at the date `now`, `x'` later, with the same layers. -/
theorem same_high {x x' : SmallHigh σs σl} {t : BelowHalf.Term} {date date' : ℕ → ℕ} {ver ver' : ℕ → List (LayVer σl)} (h : Track x.q.n x.c.log (evT t act) s₀ now date ver) (h' : Track x.q.n x'.c.log (evT t act) s₀ now' date' ver')
    (hq : x'.q = x.q) (hl : x'.c.lays = x.c.lays) (hn : now ≤ now') {E : ℕ} (hE : now' ≤ E) (n b : ℕ) (C : Term) : SameHigh ((highKit K).one x n b) ((highKit K).one x' n b) C E now := by
  obtain ⟨s1, s2, s3⟩ := h.same h' hn
  have st : ((highKit K).one x n b).stand C = x.c.stands K x.q := rfl
  have st' : ((highKit K).one x' n b).stand C = x'.c.stands K x'.q := rfl
  refine ⟨?_, fun γ l l' a a' => ?_⟩
  · rw [st, st', hq]
    unfold High.stands
    refine List.ext_getElem? fun γ => ?_
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_mapIdx, List.getElem?_mapIdx, hl]
    cases x.c.lays[γ]? <;> rfl
  · rw [st, High.stands, List.getElem?_mapIdx, Option.map_eq_some_iff] at a
    rw [st', High.stands, List.getElem?_mapIdx, hl, Option.map_eq_some_iff] at a'
    obtain ⟨m, a1, rfl⟩ := a
    obtain ⟨m', a2, rfl⟩ := a'
    rw [a1, Option.some_inj] at a2
    subst a2
    refine ⟨fun p _ _ => ?_, fun i hi => ?_⟩
    · change ((highKit K).mark x' γ p).val = ((highKit K).mark x γ p).val
      rw [(kit_mark K x' γ p).1, (kit_mark K x γ p).1, hl]
    · rw [hq] at hi ⊢
      rw [adopt_date h (hn.trans hE), adopt_date h' hE] at hi ⊢
      by_cases a : i ≤ x.c.log.size
      · rw [if_pos a, if_pos (a.trans s1)]; exact s2 i a
      · rw [if_neg a] at hi ⊢
        rcases hi with hi | hi
        · omega
        · by_cases a' : i ≤ x'.c.log.size
          · rw [if_pos a'] at hi; exact absurd (s3 i a' hi) a
          · rw [if_neg a'] at hi; omega

/-- **The layers of a cell never change**, at the dates `i ≤ j` of the life of a triangle. -/
theorem cell_same (hP : P.Good K V) (hG : Given q Z act s₀ now) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) {i : ℕ} {c : High σl} (hc : (triAt K q s₀ (Z s₀) act i).cell e = some (.high c)) :
    ∀ {j : ℕ}, i ≤ j → s₀ + j ≤ now → ∃ c', (triAt K q s₀ (Z s₀) act j).cell e = some (.high c') ∧ c'.t = c.t ∧ c'.lays = c.lays := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => ⟨c, hc, rfl, rfl⟩
  | succ j _ ih =>
    intro hj
    obtain ⟨c', a1, a2, a3⟩ := ih (by omega)
    have m := tri_moves hP hG (i := j) (by omega) he
    cases ha : act (s₀ + j) with
    | none => rw [ha] at m; exact ⟨c', m.trans a1, a2, a3⟩
    | some a =>
      rw [ha] at m
      by_cases hs : e.term.Sees a.2.2
      · have st := tri_state hP hG j (by omega)
        obtain ⟨x, x1, x2⟩ := st.cell (tree_facts hG) he
        rw [a1, Option.some_inj] at x1
        subst x1
        obtain ⟨k1, k2, k, date, ver, H⟩ := x2
        have tk : q.spot.Takes c'.t := k2 ▸ (term_in hG he).takes hG.site
        obtain ⟨⟨r1, r2⟩, -, -⟩ := high_event hP.quick hP.edge P.PF hP.rect hG tk (by omega) H ha (k2 ▸ hs)
        refine ⟨_, ?_, r1.trans a2, r2.trans a3⟩
        rw [m]
        simp only [if_pos hs, a1, Option.map_some]
        rfl
      · simp only [if_neg hs] at m
        exact ⟨c', m.trans a1, a2, a3⟩

/-- **The copy rule**, for the draw number `γ`. -/
theorem full_at {Ps : List (List WaveLIS.Point)} {γ : ℕ} {Q : List WaveLIS.Point} (h : Ps[γ]? = some Q) :
    (Q ≠ [] → (fullT Ps).val[γ]? = some Q) ∧ (Q = [] → (fullT Ps).val[γ]? = some ((Ps.filter fun P => !P.isEmpty).headD [])) := by
  have e : (fullT Ps).val = Ps.map fun P => if P.isEmpty then (Ps.filter fun P => !P.isEmpty).headD [] else P := rfl
  rw [e, List.getElem?_map, h]
  exact ⟨fun c => congrArg some (if_neg (by simpa using c)), fun c => congrArg some (if_pos (by simpa using c))⟩

/-- **The layer number `γ` of a cell is the draw number `γ`**, if this is not empty. -/
theorem HighIs.layer_of {c : High σl} {k κ : ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} (h : HighIs K V q c Z act s₀ now k κ date ver) {γ : ℕ} {Q : List WaveLIS.Point}
    (hQ : (BelowHalf.layersS q.M q.ws (BelowHalf.band (Z s₀) c.t.l c.t.w)).val.2[γ]? = some Q) (hne : Q ≠ []) : ∃ l, c.lays[γ]? = some l ∧ l.ps.toList = Q := by
  have a := (full_at hQ).1 hne
  rw [← h.draws, List.getElem?_map, Option.map_eq_some_iff] at a
  exact a

end RangeLIS.Curve.Little
