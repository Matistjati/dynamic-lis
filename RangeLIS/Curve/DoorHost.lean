import RangeLIS.Curve.DoorLives

/-!
# The small tool: one high term after a life

**Paper:** `lem:query`, `lem:assignments`.

* `Host`: what the contract knows of the small generation `g`, in the words of B4.
* `HighNow`: what the state of the tool knows of one high term: the cell of B4 with its dates as the contract numbers them (`adoptAt`), its trees, its changes; **`high_now`**.
* `legs_at`: `depthOf` reads the legs of B4 off the programs.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Few (quadAt)
open Ind (Truth Meaning)
open Ind.Comp (adoptAt depthOf)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ v i : ℕ}

/-- **The small generation `g` in the words of B4**: `s₀` its birth, `v` its last date, `D` the present one. -/
structure Host (W : Truth) (I : Ind.Place) (M : Meaning) (g : Gen) (D v : ℕ) (shut : Bool) (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ : ℕ) : Prop where
  given : Given q Z act s₀ v
  birth : I.date W g.birth = s₀
  until_ : I.until_ W M.G g D = v
  open_ : g ∈ M.G.V (I.loc W D) → shut = false ∧ v = D
  closed : g ∉ M.G.V (I.loc W D) → shut = true
  late : v ≤ W.es.length
  small : g.dom.Small
  recs : (Z s₀).length ≤ held (M.recs g.birth) g.dom
  site : (q.a = I.a ∧ q.b = I.b) ∧ (q.L = 4 * W.n + 4 ∧ q.η = bits W.n ^ 3) ∧ q.ws.length = W.Q ∧ q.e ≤ W.n
  score : ∀ s, s₀ ≤ s → s ≤ v → ∀ x j, q.d ≤ x → x ≤ j → j ≤ q.e → I.score W s x j = Story.T q Z s x j
  seen : ∀ t : BelowHalf.Term, q.d ≤ t.l → t.w ≤ q.e → ∀ s, I.seen W (boxOf t) s = evT t act s
  pts : ∀ s, s₀ ≤ s → s ≤ v → ∀ c : Point, q.d < c.2 → c.2 ≤ q.e → (c ∈ Z s ↔ c ∈ I.pop W s)

theorem Host.serving {W : Truth} {I : Ind.Place} {M : Meaning} {g : Gen} {D : ℕ} {shut : Bool} (h : Host W I M g D v shut q Z act s₀) {t : ℕ} : I.Serving W M.G g D t ↔ s₀ ≤ t ∧ t ≤ v := by
  unfold Ind.Place.Serving; rw [h.birth, h.until_]

/-! ### The solvers of the birth -/

theorem lays_fix (K : Kit σs σl) (q : Site) (s₀ : ℕ) (e : Item) : ∀ l ∈ (highBuildT K q s₀ e).val.lays, l.fix.d = Nat.log 2 l.ps.size + 1 := fun l hl => by
  simp only [highBuildT, val_bind, val_pure, val_mapL] at hl
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
  rw [val_traverseL] at hy
  obtain ⟨P, -, rfl⟩ := List.mem_map.1 hy
  simp only [layBuildT, val_bind, val_pure, fixed_d]
  simp [toArrayL]

/-! ### The dates -/

/-- The dates of the versions as the contract numbers them: after the last one they are behind `E`. -/
theorem HighIs.late {c : High σl} {k κ : ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} (h : HighIs K V q c Z act s₀ v k κ date ver) {E : ℕ} (hE : v ≤ E) :
    ∃ date', HighIs K V q c Z act s₀ v k κ date' ver ∧ (∀ γ l i, adoptAt (c.stand K q γ l) E i = date' i) ∧ ∀ i, c.log.size < i → E < date' i := by
  obtain ⟨d', mono, old, aft⟩ : ∃ d' : ℕ → ℕ, StrictMono d' ∧ (∀ i ≤ c.log.size, d' i = date i) ∧ ∀ i, c.log.size < i → d' i = E + (i - c.log.size) := by
    refine ⟨fun i => if i ≤ c.log.size then date i else E + (i - c.log.size), strictMono_nat_of_lt_succ fun i => ?_, fun i hi => if_pos hi, fun i hi => if_neg (by omega)⟩
    beta_reduce
    by_cases a : i + 1 ≤ c.log.size
    · rw [if_pos a, if_pos (by omega)]; exact h.track.is.mono (Nat.lt_succ_self i)
    · rw [if_neg a]
      split_ifs with b
      · have := h.track.past i b; omega
      · omega
  refine ⟨d', ⟨⟨h.track.is.congr mono old fun _ _ => rfl, by rw [old 0 (Nat.zero_le _)]; exact h.track.zero, fun i hi s a b => by rw [old i hi]; exact h.track.when i hi s a b,
    fun i hi => by rw [old i hi]; exact h.track.past i hi, h.track.size⟩, h.lays, h.count, h.draws, fun i hi => by rw [old i hi]; exact h.state i hi, fun i hi => by rw [old i hi.le, old (i + 1) hi]; exact h.move i hi⟩,
    fun γ l i => ?_, fun i hi => by rw [aft i hi]; omega⟩
  rw [adopt_date h.track hE γ l i]
  split_ifs with a
  · exact (old i a).symm
  · exact (aft i (by omega)).symm

/-- **One high term after a life until `v`.** -/
structure HighNow (K : Kit σs σl) (V : Keep σs σl) (κ : ℕ) (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ v E : ℕ) (e : Item) (x : SmallHigh σs σl) (k : ℕ) (date : ℕ → ℕ) (ver : ℕ → List (LayVer σl)) : Prop where
  mem : e ∈ terms q (Z s₀)
  kind : e.term.kind = .high
  site : x.q = q
  term : x.c.t = e.term
  cell : HighIs K V q x.c Z act s₀ v k κ date ver
  dates : ∀ γ l i, adoptAt (x.c.stand K q γ l) E i = date i
  far : ∀ i, x.c.log.size < i → E < date i
  fix : ∀ l ∈ x.c.lays, l.fix.d = Nat.log 2 l.ps.size + 1
  turned : x.turned = if x.c.log.size = 0 then none else (turnedT x.c).val
  tree : ∃ date ver, PtsLog q e.term x.P Z act s₀ v date ver

theorem high_now (hK : Quick K V PL PS) (hG : Given q Z act s₀ v) (hi : s₀ + i = v) {E : ℕ} (hE : v ≤ E) {e : Item} (he : e ∈ terms q (Z s₀)) {x : SmallHigh σs σl} (h : WrapIs q Z act s₀ v (quadAt K q s₀ (Z s₀) act i) e (.inl x)) :
    ∃ k date ver, HighNow K V ((parts PL PS).hi.unit q.n 0) q Z act s₀ v E e x k date ver := by
  obtain ⟨h1, hk, h2, -, h3, h4⟩ := h
  obtain ⟨t1, -⟩ := quad_tab hK hG hi.le
  obtain ⟨y, y1, y2⟩ := (tri_state (parts_good hK) hG i hi.le).cell (tree_facts hG) he
  rw [t1] at h2
  rw [h2, Option.some_inj] at y1
  subst y1
  obtain ⟨-, ht, k, date, ver, hh⟩ := y2
  rw [hi] at hh
  obtain ⟨date', g1, g2, g3⟩ := hh.late hE
  refine ⟨k, date', ver, he, hk, h1, ht, g1, g2, g3, ?_, h3, h4⟩
  have b := tri_first (parts_good hK) hG he
  have b' : cellBuildT K q s₀ e = (do let c ← highBuildT K q s₀ e; return .high c) := by unfold cellBuildT; rw [if_pos (BelowHalf.Kind.isHigh_iff.2 hk)]
  rw [b'] at b
  obtain ⟨c', c1, -, c3⟩ := cell_same (parts_good hK) hG he b (Nat.zero_le i) hi.le
  rw [h2, Option.some_inj, Cell.high.injEq] at c1
  subst c1
  rw [c3]
  exact lays_fix K q s₀ e

/-! ### The legs -/

variable {W : Truth} {I : Ind.Place} {M : Meaning} {g : Gen} {D k κ : ℕ} {shut : Bool} {e : Item} {x : SmallHigh σs σl} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)}

/-- The kit of one term, and its meaning. -/
abbrev kitOf (K : Kit σs σl) (x : SmallHigh σs σl) (W : Truth) : Ind.TermKit := (highKit K).one x W.n (bits W.n)

theorem arr_at (c : High σl) (γ : ℕ) : c.arr[γ]? = c.lays[γ]? := Array.getElem?_toList.symm

theorem mark_at (K : Kit σs σl) (W : Truth) {γ : ℕ} {l : Lay} (hγ : x.c.lays[γ]? = some l) (C : Curve.Term) (p : ℤ) : ((kitOf K x W).mark C γ p).val = l.pt p ∧ ((kitOf K x W).mark C γ p).cost = 1 := by
  change ((highKit K).mark x γ p).val = _ ∧ ((highKit K).mark x γ p).cost = 1
  simp only [highKit, val_bind, val_pure, cost_bind, cost_tick, cost_pure, arr_at, hγ, Option.map_some, Option.getD_some, and_self]

theorem pts_at (hG : Given q Z act s₀ v) (h : HighNow K V κ q Z act s₀ v W.es.length e x k date ver) {t : ℕ} (h1 : s₀ ≤ t) (h2 : t ≤ v) :
    (ptsT x.P t).val = band (Z t) e.term.l e.term.w ∧ (ptsT x.P t).cost ≤ q.pen * ((band (Z t) e.term.l e.term.w).length + 1) := by
  obtain ⟨d, w, p⟩ := h.tree
  exact pts_read p hG.site hG.story le_rfl h1 h2

/-- **The legs of the contract are those of B4.** -/
theorem legs_at (H : Host W I M g D v shut q Z act s₀) (h : HighNow K V κ q Z act s₀ v W.es.length e x k date ver) {γ : ℕ} {l : Lay} (hγ : x.c.lays[γ]? = some l) (C : Curve.Term) :
    (∀ p, (depthOf (kitOf K x W) I W.es.length).ht C (x.c.stand K q γ l) p = l.ht p) ∧
      ∀ t, s₀ ≤ t → t ≤ v → (depthOf (kitOf K x W) I W.es.length).A C (x.c.stand K q γ l) t = l.one q e.term (Z t) ∧ (depthOf (kitOf K x W) I W.es.length).C C (x.c.stand K q γ l) t = l.two q e.term (Z t) := by
  have mk : (fun p => ((kitOf K x W).mark C γ p).val) = l.pt := funext fun p => (mark_at K W hγ C p).1
  have id : (x.c.stand K q γ l).id = γ := rfl
  obtain ⟨⟨a, b⟩, ⟨c, -⟩, -⟩ := H.site
  refine ⟨fun p => ?_, fun t h1 h2 => ?_⟩
  · change ((kitOf K x W).mark C (x.c.stand K q γ l).id p).val.2 = _
    rw [id, (mark_at K W hγ C p).1]; rfl
  · have p := (pts_at H.given h h1 h2).1
    change legFirst (ptsT x.P t).val I.a (fun p => ((kitOf K x W).mark C (x.c.stand K q γ l).id p).val) (4 * (W.n : ℤ) + 4) = _ ∧ legSecond (ptsT x.P t).val I.b (fun p => ((kitOf K x W).mark C (x.c.stand K q γ l).id p).val) (4 * (W.n : ℤ) + 4) = _
    rw [id, mk, p, ← a, ← b, ← c]
    exact ⟨rfl, rfl⟩

/-- A layer in the list of the kit. -/
theorem stand_mem (h : HighNow K V κ q Z act s₀ v W.es.length e x k date ver) {C : Curve.Term} {γ : ℕ} {L : StandLayer} (hL : ((kitOf K x W).stand C)[γ]? = some L) : ∃ l, x.c.lays[γ]? = some l ∧ L = x.c.stand K q γ l := by
  change (x.c.stands K x.q)[γ]? = some L at hL
  rw [h.site, High.stands, List.getElem?_mapIdx, Option.map_eq_some_iff] at hL
  obtain ⟨l, a, b⟩ := hL
  exact ⟨l, a, b.symm⟩

end RangeLIS.Curve.Little
