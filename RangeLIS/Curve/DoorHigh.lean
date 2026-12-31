import RangeLIS.Curve.DoorHost

/-!
# The small tool: `HighTerm`, the fields about one state of the legs

**Paper:** `lem:query`, `lem:assignments`.

| field of `HighTerm` | theorem | from |
|---|---|---|
| `stand` | `high_stand` | `high_good`, `Standing.carry` |
| `geo`, `pts` | `high_geo` | `pts_read`, `Rim.marks`, `LayIs.strict` |
| `stay` | `high_stay` | `LayIs.fix`, `Shuts` |
| `grab` | `high_grab` | `HighIs.ver_at`, `read_one`, `read_two` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band mem_band sorted_band)
open RangeLIS.BelowHalf.Piece (Keep mark_mem)
open RangeLIS.PaperText.Below (bits)
open Ind (Truth Meaning)
open Ind.Comp (adoptAt depthOf)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ v : ℕ}
  {W : Truth} {I : Ind.Place} {M : Meaning} {g : Gen} {D k κ K' : ℕ} {shut : Bool} {e : Item} {x : SmallHigh σs σl} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} {C : Curve.Term}

/-- **T2 for the term**, with `P = 1` and `H = 1`: every event on the span is an adoption. -/
theorem high_stand (hK : Quick K V PL PS) (H : Host W I M g D v shut q Z act s₀) (h : HighNow K V ((parts PL PS).hi.unit q.n 0) q Z act s₀ v W.es.length e x k date ver) (hC : C.dom = boxOf e.term)
    (h1 : q.unit (standPrice PL (parts PL PS).hi).1 1 ≤ K') (h2 : 2 ≤ K') : let Y := depthOf (kitOf K x W) I W.es.length
    Standing C.dom ((kitOf K x W).stand C) (I.score W) (Y.A C) (Y.C C) (Y.ht C) (I.seen W C.dom) (Y.at_ C) (I.date W g.birth) (I.until_ W M.G g D) W.n K' K' (0 + 1) 1 (bits W.n ^ 3) Y.steep := by
  intro Y
  have hG := H.given
  have T := term_in hG h.mem
  have hn := hG.story.span
  obtain ⟨A, B, ht, at_, S, rep⟩ := (high_good hK hG h.mem h.kind h.term h.cell le_rfl).stand
  have S := S (8 * (W.n : ℤ) + 8) (by rw [H.site.2.1.1]; omega)
  rw [h.term, H.site.2.1.2] at S
  have st : (kitOf K x W).stand C = x.c.stands K q := by change x.c.stands K x.q = _; rw [h.site]
  rw [st, H.birth, H.until_, hC]
  have cr := T.cross (by rw [h.kind]; decide)
  have lb := T.labels
  have si := T.site
  have own : ∀ L ∈ x.c.stands K q, ∃ γ l, x.c.lays[γ]? = some l ∧ L = x.c.stand K q γ l ∧ (∀ s, A L s = l.one q e.term (Z s) ∧ B L s = l.two q e.term (Z s)) ∧ ht L = l.ht := by rw [← h.term]; exact rep
  refine S.carry (fun L hL s a b => ?_) (fun L hL p => ?_) (fun s a b x' j hx hj => ?_) (fun s => ?_) (fun L hL => ⟨?_, fun i hi => ?_⟩) hn h1 h2 (by have := H.site.2.2.2; have := hG.site.labels; omega)
  · obtain ⟨γ, l, c1, rfl, c3, -⟩ := own L hL
    obtain ⟨-, d⟩ := legs_at H h c1 C
    rw [(c3 s).1, (c3 s).2]; exact d s a b
  · obtain ⟨γ, l, c1, rfl, -, c4⟩ := own L hL
    rw [c4]; exact (legs_at H h c1 C).1 p
  · have hx' : e.term.l ≤ x' ∧ x' ≤ e.term.h := hx
    have hj' : e.term.v ≤ j ∧ j ≤ e.term.w := hj
    exact H.score s a b x' j (by omega) (by omega) (by omega)
  · exact H.seen e.term lb.1 lb.2 s
  · obtain ⟨γ, l, c1, rfl, -⟩ := own L hL
    have : Y.at_ C (x.c.stand K q γ l) = date := funext fun i => h.dates γ l i
    rw [this]; exact h.cell.track.is.mono
  · obtain ⟨γ, l, c1, e1, -⟩ := own L hL
    have e2 : Y.at_ C L i = date i := by rw [e1]; exact h.dates γ l i
    have tr := h.cell.track
    obtain ⟨lg, -, -⟩ := S.legs L hL
    obtain ⟨-, G, -⟩ := S.legs L hL
    obtain ⟨-, get, -, fnd, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 x.c.log date ver tr.is
    have f1 : (L.A.find v).val = x.c.log.size := by
      rw [e1]
      change (x.c.log.find v).val = _
      rw [(fnd v (tr.zero ▸ tr.le)).1.2, tr.find hn le_rfl, tr.size]
    obtain ⟨f2, f3, -⟩ := G.find v (lg.symm ▸ hn) le_rfl
    rw [f1] at f2 f3
    have le : i ≤ x.c.log.size := by
      rcases hi with hi | hi
      · by_contra c
        exact absurd (G.dates.monotone (show x.c.log.size + 1 ≤ i by omega)) (not_le.2 (lt_of_le_of_lt hi f3))
      · by_contra c
        rw [e2] at hi
        have := h.far i (by omega)
        have := H.late
        omega
    have d1 := (G.date i ((G.dates.monotone le).trans f2)).1
    have d2 : (L.A.date i).val = date i := by
      rw [e1]
      change (do let v ← x.c.log.get i; return (v.map Prod.fst).getD 0 : Steps ℕ).val = _
      simp only [val_bind, val_pure, (get i le).1, Option.map_some, Option.getD_some]
    rw [e2, ← d2, d1]

/-- `PtsAre` for the trees of a term. -/
theorem pts_are (H : Host W I M g D v shut q Z act s₀) (he : e ∈ terms q (Z s₀)) (hC : C.dom = boxOf e.term) {L : Log Trie} (hp : ∃ date ver, PtsLog q e.term L Z act s₀ v date ver) (hu : q.pen ≤ K') {t : ℕ} (ht : I.Serving W M.G g D t) :
    (∀ c, c ∈ (ptsT L t).val ↔ c ∈ I.pop W t ∧ C.dom.Sees c.2) ∧ (ptsT L t).val.Pairwise (fun c c' => c.1 < c'.1) ∧ (ptsT L t).cost ≤ K' * ((ptsT L t).val.length + 1) := by
  obtain ⟨t1, t2⟩ := H.serving.1 ht
  have hG := H.given
  obtain ⟨d, w, p⟩ := hp
  obtain ⟨p1, p2⟩ := pts_read p hG.site hG.story le_rfl t1 t2
  have lb := (term_in hG he).labels
  rw [← p1] at p2
  refine ⟨fun c => ?_, ?_, p2.trans (Nat.mul_le_mul_right _ hu)⟩
  · rw [p1, mem_band, hC]
    change _ ↔ _ ∧ e.term.l < c.2 ∧ c.2 ≤ e.term.w
    exact and_congr_left fun hc => H.pts t t1 t2 c (by omega) (by omega)
  · rw [p1]; exact sorted_band (hG.story.holds t1 t2).sorted _ _

/-- **R5, B2, the pivots.** -/
theorem high_geo (H : Host W I M g D v shut q Z act s₀) (h : HighNow K V κ q Z act s₀ v W.es.length e x k date ver) (hC : C.dom = boxOf e.term) (hu : q.pen ≤ K') (h1 : 1 ≤ K') : let T := kitOf K x W; let Y := depthOf T I W.es.length
    ∃ mk : ℕ → ℤ → Point, (4 * W.n + 4 ≤ T.ext ∧ 2 * T.ext ≤ Y.steep) ∧ Ind.PtsAre K' W I M T D g C ∧
    ∀ γ l, (T.stand C)[γ]? = some l → BelowHalf.Sel.Marks I.a I.b l.p₀ l.p₁ (mk γ) ∧ (∀ q, l.p₀ ≤ q → q ≤ l.p₁ → (T.mark C γ q).val = mk γ q ∧ (T.mark C γ q).cost ≤ K' ∧ Y.ht C l q = (mk γ q).2 ∧ C.dom.Sees (mk γ q).2) ∧ (∀ q, l.p₀ ≤ q → q < l.p₁ → (mk γ q).2 < (mk γ (q + 1)).2) ∧
      ∀ t, I.Serving W M.G g D t → (∀ x q, C.dom.r₁ ≤ x → x ≤ C.dom.r₂ → l.p₀ ≤ q → q ≤ l.p₁ → Y.A C l t x q = legFirst (T.pts C t).val I.a (mk γ) T.ext x q) ∧ ∀ q j, l.p₀ ≤ q → q ≤ l.p₁ → C.dom.c₁ ≤ j → j ≤ C.dom.c₂ → Y.C C l t q j = legSecond (T.pts C t).val I.b (mk γ) T.ext q j := by
  intro T Y
  refine ⟨fun γ p => (T.mark C γ p).val, ⟨le_rfl, ?_⟩, fun t ht => pts_are H h.mem hC h.tree hu ht, fun γ L hL => ?_⟩
  · change 2 * (4 * (W.n : ℤ) + 4) ≤ 8 * (W.n : ℤ) + 8; omega
  · obtain ⟨l, hγ, rfl⟩ := stand_mem h hL
    have LI := h.cell.lays l (List.mem_of_getElem? hγ)
    have mk : (fun p => (T.mark C γ p).val) = l.pt := funext fun p => (mark_at K W hγ C p).1
    have mk' : ∀ p, (T.mark C γ p).val = l.pt p := fun p => (mark_at K W hγ C p).1
    refine ⟨?_, fun p a b => ⟨rfl, (mark_at K W hγ C p).2.le.trans h1, rfl, ?_⟩, fun p a b => ?_, fun t ht => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩
    · change BelowHalf.Sel.Marks _ _ _ _ (fun p => (T.mark C γ p).val)
      rw [mk, ← H.site.1.1, ← H.site.1.2]; exact LI.rim.marks
    · beta_reduce
      rw [mk', hC, ← h.term]; exact (LI.rim.inside p a b).2
    · beta_reduce
      rw [mk', mk']
      have a' : 0 ≤ p := a
      have b' : p < (l.ps.size : ℤ) - 1 := b
      obtain ⟨-, m1⟩ := mark_mem a' b'.le
      obtain ⟨-, m2⟩ := mark_mem (ps := l.ps) (p := p + 1) (by omega) (by omega)
      obtain ⟨i1, j1⟩ := List.getElem?_eq_some_iff.1 m1
      obtain ⟨i2, j2⟩ := List.getElem?_eq_some_iff.1 m2
      have := (List.pairwise_iff_getElem.1 LI.strict p.toNat (p + 1).toNat i1 i2 (by omega)).2
      rw [j1, j2] at this
      exact this

/-- A solver with its depth. -/
theorem fix_n (H : Host W I M g D v shut q Z act s₀) (h : HighNow K V κ q Z act s₀ v W.es.length e x k date ver) {l : Lay} (hl : l ∈ x.c.lays) {F : Fixed} {A B : BelowHalf.Meet.Mat} {ht : ℤ → ℤ} {κ₁ : ℕ} (hF : F.Good ht e.term.l e.term.h e.term.v e.term.w A B κ₁ q.n) (hd : F.d = Nat.log 2 l.ps.size + 1) (hu : κ₁ ≤ K') :
    F.Good ht e.term.l e.term.h e.term.v e.term.w A B K' W.n := by
  have T := term_in H.given h.mem
  have s := lay_short (h.cell.lays l hl) (by rw [h.term]; exact T.site.1.trans T.site.2.2.2)
  rw [h.term] at s
  have := H.site.2.2.2; have := H.given.site.labels; have := T.labels
  exact hF.at_n hu (hd ▸ depth_le (by omega))

/-- **T3 at both ends of the life.** -/
theorem high_stay (H : Host W I M g D v shut q Z act s₀) (h : HighNow K V κ q Z act s₀ v W.es.length e x k date ver) (hC : C.dom = boxOf e.term) {κ₁ : ℕ} (hs : shut = true → Shuts q x.c (Z v) κ₁ x.last) (hu : κ ≤ K') (hu₁ : κ₁ ≤ K') : let T := kitOf K x W; let Y := depthOf T I W.es.length
    ∀ γ l, (T.stand C)[γ]? = some l → ∀ s : Bool, (s = true → g ∉ M.G.V (I.loc W D)) → let v := if s then I.until_ W M.G g D else I.date W g.birth
    ((T.stay C γ s).p₀ = l.p₀ ∧ (T.stay C γ s).p₁ = l.p₁) ∧ (T.stay C γ s).Good (Y.ht C l) C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂ (Y.A C l v) (Y.C C l v) K' W.n := by
  intro T Y γ L hL s hsh v'
  obtain ⟨l, hγ, rfl⟩ := stand_mem h hL
  have m := List.mem_of_getElem? hγ
  have hn := H.given.story.span
  have LI := h.cell.lays l m
  obtain ⟨a1, a2⟩ := legs_at H h hγ C
  have hh : Y.ht C (x.c.stand K q γ l) = l.ht := funext a1
  rw [hh, hC]
  cases s with
  | false =>
    have e1 : T.stay C γ false = l.fix := by
      change (if (false : Bool) then x.fin.getD γ noFix else ((x.c.arr[γ]?).map Lay.fix).getD noFix) = _
      rw [arr_at, hγ]; rfl
    have e2 : v' = s₀ := H.birth
    rw [e1, e2, (a2 s₀ le_rfl hn).1, (a2 s₀ le_rfl hn).2]
    have f := LI.fix
    rw [h.term] at f
    exact ⟨f.1, fix_n H h m f.2 (h.fix l m) hu⟩
  | true =>
    obtain ⟨E, F⟩ := hs (H.closed (hsh rfl))
    obtain ⟨f, f1, f2, f3, f4⟩ := layer_at E hγ
    obtain ⟨f', f1', f5⟩ := layer_at F hγ
    rw [f1, Option.some_inj] at f1'
    subst f1'
    have e1 : T.stay C γ true = f := by
      change (if (true : Bool) then x.fin.getD γ noFix else ((x.c.arr[γ]?).map Lay.fix).getD noFix) = _
      have f1' : x.fin[γ]? = some f := Array.getElem?_toList.symm.trans f1
      rw [if_pos rfl, Array.getD_eq_getD_getElem?, f1']; rfl
    have e2 : v' = v := H.until_
    rw [e1, e2, (a2 v hn le_rfl).1, (a2 v hn le_rfl).2]
    rw [h.term] at f4
    exact ⟨⟨f2, f3⟩, fix_n H h m f4 f5 hu₁⟩

theorem pairs_spec {α β : Type} : ∀ (A : List α) (B : List β), (pairsT A B).val = A.zip B ∧ (pairsT A B).cost ≤ A.length + 1
  | [], B => by simp [pairsT]
  | x :: A, [] => by simp [pairsT]
  | x :: A, y :: B => by
    obtain ⟨a, b⟩ := pairs_spec A B
    simp only [pairsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a, List.length_cons, List.zip_cons_cons, true_and]
    omega

/-- **The private capture (30).** -/
theorem high_grab (hK : Quick K V PL PS) (H : Host W I M g D v shut q Z act s₀) (h : HighNow K V κ q Z act s₀ v W.es.length e x k date ver) (hC : C.dom = boxOf e.term) (hu : Log.price₂.1.unit q.n 0 + 2 * q.ws.length + 2 ≤ K') (hu₁ : PL.unit q.n 0 + 1 ≤ K') : let T := kitOf K x W; let Y := depthOf T I W.es.length
    ∀ t, I.Serving W M.G g D t → (T.grab C t).cost ≤ K' * (0 + 1) ∧ ∀ γ l, (T.stand C)[γ]? = some l →
    (T.leg (T.grab C t).val γ).1.Reads (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁) (Y.A C l t) K' ∧ (T.leg (T.grab C t).val γ).2.Reads (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂) (Y.C C l t) K' := by
  intro T Y t ht
  obtain ⟨t1, t2⟩ := H.serving.1 ht
  have hG := H.given
  have tr := h.cell.track
  obtain ⟨-, -, -, fnd, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 x.c.log date ver tr.is
  have at1 := (fnd t (tr.zero.trans_le t1)).2.2.2
  obtain ⟨p1, p2⟩ := pairs_spec x.c.lays ((x.c.log.at_ t).val.getD [])
  rw [h.cell.count] at p2
  have g1 : (T.grab C t).val = (x.q, (x.c.lays.zip ((x.c.log.at_ t).val.getD [])).toArray) := by
    change ((highKit K).grab x t).val = _
    simp only [highKit, val_bind, val_pure, val_toArrayL, p1]
  have g2 : (T.grab C t).cost = (x.c.log.at_ t).cost + ((pairsT x.c.lays ((x.c.log.at_ t).val.getD [])).cost + (((pairsT x.c.lays ((x.c.log.at_ t).val.getD [])).val.length + 1) + 0)) := rfl
  have g4 : (pairsT x.c.lays ((x.c.log.at_ t).val.getD [])).val.length ≤ q.ws.length := by rw [p1, List.length_zip, h.cell.count]; exact Nat.min_le_left _ _
  refine ⟨by rw [g2]; omega, fun γ L hL => ?_⟩
  obtain ⟨l, hγ, rfl⟩ := stand_mem h hL
  obtain ⟨w, w1, ⟨b, -, w2⟩, -⟩ := h.cell.ver_at hG.story le_rfl hγ t1 t2
  have hr := (h.cell.lays l (List.mem_of_getElem? hγ)).rim
  have w3 : ((x.c.log.at_ t).val.getD [])[γ]? = some w := by
    simp only [High.ver, Log.peek, Option.bind_eq_some_iff] at w1
    obtain ⟨u, u1, u2⟩ := w1
    rw [u1]; exact u2
  have g3 : T.leg (T.grab C t).val γ = (readA K q l w.st, readC K q l w.st) := by
    rw [g1]
    change (match (x.c.lays.zip ((x.c.log.at_ t).val.getD [])).toArray[γ]? with
      | some (l, v) => (readA K x.q l v.st, readC K x.q l v.st)
      | none => (fun _ _ => return 0, fun _ _ => return 0)) = _
    rw [List.getElem?_toArray, show (x.c.lays.zip ((x.c.log.at_ t).val.getD []))[γ]? = some (l, w) from List.getElem?_zip_eq_some.2 ⟨hγ, w3⟩, h.site]
  obtain ⟨-, a2⟩ := legs_at H h hγ C
  rw [g3, (a2 t t1 t2).1, (a2 t t1 t2).2, hC, ← h.term]
  have r1 := read_one hK hG.site hr w2
  have r2 := read_two hK hG.site hr w2
  exact ⟨fun a p f => ⟨(r1 a p f).1, (r1 a p f).2.trans hu₁⟩, fun a p f => ⟨(r2 a p f).1, (r2 a p f).2.trans hu₁⟩⟩

end RangeLIS.Curve.Little
