import RangeLIS.Curve.KPickSame

/-!
# D4, one high cell: `HighTerm.stand`

**Paper:** `lem:high-step`.

| field of `Standing` | here |
|---|---|
| `offer` | `lay_offer`: a pivot gives at most the raw score, one that is not eligible gives less |
| `slope` | `leg_slope` with `4 n + 4 ≤ 8 n + 8` |
| `cover` | `cell_cover`: B3 (`site_dense`) for the layers of the cell; a copy of another draw hits or misses, so no more layers miss than draws |
| `masks` | `cell_masks`: one mask for each event of the span |
| `legs`, `reads` | **hypotheses** `LegsOk` (`PCellStatements.lean`) and `ReadsOk` (here: the profiles at the adoptions, `Layer.LegsRead`) |
| `first`, `bounds`, `trees` | from the state (`LayGood`, `Layer.TreesGood`) |

**`standOk : LegsOk B → ReadsOk B → StandOk B`.**
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open WaveLIS (Point Sorted score)
open RangeLIS.PaperText.Below (bits Hits)
open RangeLIS.BelowHalf (layersS)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve.Little (Lay)
open DynLIS.CubeOuter (lg)
open RangeLIS.Curve.Sample (missing bins)
open Comp

/-- **The profiles at the adoptions**: what `Layer.readA`, `Layer.readC` give at each adoption date until now. -/
def ReadsOk (B : ℕ) : Prop := Always B fun p _ k κ₀ κ K' A Z W I q now => ∀ (L : Layer A), L.Good Z W p k κ₀ B κ I q (tms W I q) now → ∀ i, tms W I q i ≤ now → L.LegsRead q.fx q.dom (tms W I q i) (row W I q (tms W I q i)) K'

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B b κ : ℕ} {I : Place} {q : Plot} {N : Num} {c : Cell A} {L : Layer A} {D v γ s : ℕ}

/-- Other names for the dates after `now`, and for the legs at them. -/
theorem _root_.RangeLIS.Curve.Adopted.Good.redate {E : Adopted} {S : Shape} {M M' : ℕ → Mat} {ev at_ at' : ℕ → ℕ} {now κ φ Pa H : ℕ} (h : E.Good S M ev at_ now κ φ Pa H) (hm : StrictMono at')
    (he : ∀ i, (at' i ≤ now ↔ at_ i ≤ now) ∧ (at_ i ≤ now → at' i = at_ i)) (h0 : at_ 0 ≤ now) (hM : ∀ s, at_ 0 ≤ s → s ≤ now → M' s = M s) : E.Good S M' ev at' now κ φ Pa H := by
  have z : at' 0 = at_ 0 := (he 0).2 h0
  have lo : ∀ i, at_ 0 ≤ at_ i := fun i => h.dates.monotone (Nat.zero_le i)
  have back : ∀ {i}, at' i ≤ now → at' i = at_ i ∧ at_ i ≤ now := fun {i} hi => ⟨(he i).2 ((he i).1.1 hi), (he i).1.1 hi⟩
  have next : ∀ {i t}, t ≤ now → t ≤ at' i → t ≤ at_ i := fun {i t} ht hi => by
    by_cases c : at' i ≤ now
    · rwa [← (back c).1]
    · exact ht.trans (not_le.1 fun k => c ((he i).1.2 k)).le
  refine ⟨hm, fun s h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_, fun s h1 h2 L hL hO => ?_, fun i u t h1 h2 h3 h4 L hL hO => ?_, fun i t h1 h2 h3 => ?_, h.allow, fun u t h1 h2 h3 => ?_⟩
  · obtain ⟨a, b, d⟩ := h.find s (z ▸ h1) h2
    refine ⟨((he _).2 (a.trans h2)).trans_le a, ?_, d⟩
    by_cases g : at' ((E.find s).val + 1) ≤ now
    · rw [(back g).1]; exact b
    · omega
  · rw [(back hi).1]; exact h.date i (back hi).2
  · obtain ⟨e, l⟩ := back hi
    have l' : at_ i ≤ now := (h.dates (Nat.lt_succ_self i)).le.trans l
    rw [e, (he i).2 l', hM _ (lo _) l, hM _ (lo _) l']
    exact h.index i l
  · rw [hM s (z ▸ h1) h2]; exact h.now_ s (z ▸ h1) h2 L hL hO
  · obtain ⟨e, -⟩ := back (h1.trans (h2.trans h4))
    rw [e] at h1
    rw [hM t ((lo i).trans (h1.trans h2)) h4, hM u ((lo i).trans h1) (h2.trans h4)]
    exact h.near i u t h1 h2 (next h4 h3) h4 L hL hO
  · obtain ⟨e, -⟩ := back (h1.trans h3)
    rw [e] at h1 ⊢
    exact h.short i t h1 (next h3 h2) h3
  · rw [z] at h1
    rw [hM u h1 (h2.trans h3), hM t (h1.trans h2) h3]; exact h.path u t h1 h2 h3

/-- The dates that the programs give are increasing. -/
theorem adopt_mono (h : L.Good Z W p k κ₀ B κ I q (tms W I q) D) (fx : Fix) (γ : ℕ) : StrictMono fun i => adoptAt (L.stand fx γ) W.es.length i := by
  obtain ⟨⟨ver, l⟩, -, hE, hd⟩ := lay_log h false
  change ∀ i, tms W I q i ≤ D ↔ i ≤ L.one.log.size at hd
  intro i j hij
  simp only [adopt_date h]
  split_ifs with h1 h2 h2
  · exact l.mono hij
  · have := (hd i).2 h1; omega
  · omega
  · omega

/-! ### The offer of a pivot -/

/-- A pivot offers at most the raw score, and less if it is not eligible. -/
theorem lay_offer (hW : W.Ok B) (hs : Site W I N q v) (g : LayGood L.lay I.a I.b q.dom W.n) {x j r : ℤ} (hx : q.dom.Has x j) (hr : 0 ≤ r ∧ r ≤ L.lay.last) :
    L.true_ W I q false s x r + L.true_ W I q true s r j ≤ I.score W s x j ∧ (¬ (x ≤ L.lay.ht r ∧ L.lay.ht r ≤ j) → L.true_ W I q false s x r + L.true_ W I q true s r j < I.score W s x j) := by
  obtain ⟨⟨x1, x2⟩, j1, j2⟩ := hx
  have bx := hs.box.1
  have few := row_length hW hs s
  have o := legs_offer (mk := L.lay.pt) (p := r) (L := slope q.fx) (x := x) (j := j) (row_spec hW I q s).1 (by rw [slope_eq hs]; omega) ((lay_marks g).col r hr.1 hr.2) (by omega)
  rw [row_score hW x1 j2] at o
  exact o

/-! ### The sample -/

/-- A pivot of the sample that hits gives the raw score. -/
theorem lay_hit (hW : W.Ok B) (g : LayGood L.lay I.a I.b q.dom W.n) {x j r : ℤ} (hx : q.dom.r₁ ≤ x ∧ j ≤ q.dom.c₂) (hr : 0 ≤ r ∧ r ≤ L.lay.last) (h1 : x ≤ (L.lay.pt r).2) (h2 : (L.lay.pt r).2 ≤ j)
    (e : PaperText.Below.offer (I.file W s) I.a I.b x j (L.lay.pt r) = PaperText.Below.tr (I.file W s) I.a I.b x j) : L.true_ W I q false s x r + L.true_ W I q true s r j = I.score W s x j := by
  obtain ⟨i, ep⟩ := pt_get L.lay hr.1 hr.2
  have ins := g.inside _ (List.getElem_mem i)
  rw [← ep] at ins
  have o := legs_hit (Z := row W I q s) (a := I.a) (b := I.b) (mk := L.lay.pt) (L := slope q.fx) (p := r) ⟨h1, h2⟩ (by
    rw [row_ch hW ⟨le_rfl, hx.1⟩ ⟨ins.1.2, ins.2.2⟩, row_ch hW ⟨ins.1.1, ins.2.1.le⟩ ⟨le_rfl, hx.2⟩, row_ch hW ⟨le_rfl, hx.1⟩ ⟨le_rfl, hx.2⟩]
    exact_mod_cast e)
  rw [row_score hW hx.1 hx.2] at o
  exact o

/-- **At every date all but the part `L⁻³` of the layers have a pivot that gives the raw score.** -/
theorem cell_cover (hW : W.Ok B) (hs : Site W I N q v) (hV : bins W.n ≤ N.V) (hl : c.lays.map (fun L => L.lay.ps.toList) = picks q) (g : ∀ L ∈ c.lays, LayGood L.lay I.a I.b q.dom W.n) (h1 : q.D ≤ s) (h2 : s ≤ v) {x j : ℤ} (hx : q.dom.Has x j) :
    bits W.n ^ 3 * Nat.card {γ : Fin c.lays.length // ¬ ∃ r, (0 ≤ r ∧ r ≤ (c.lays.get γ).lay.last) ∧ (x ≤ (c.lays.get γ).lay.ht r ∧ (c.lays.get γ).lay.ht r ≤ j) ∧
      (c.lays.get γ).true_ W I q false s x r + (c.lays.get γ).true_ W I q true s r j = I.score W s x j} ≤ c.lays.length := by
  classical
  have d := site_dense hW hs hV h1 h2 hx
  have len : c.lays.length = W.Q := by rw [← (picks_spec hW hs hV).1, ← hl, List.length_map]
  refine (Nat.mul_le_mul_left _ ?_).trans (d.le.trans len.ge)
  have ev : missing (bins W.n) W.χ (I.file W q.D) (I.file W s) I.a I.b q.dom.r₁ q.dom.c₂ x j =
      Nat.card {γ : Fin W.Q // ¬ Hits (I.file W s) I.a I.b (Sample.drawn (bins W.n) (I.file W q.D) I.a I.b q.dom.r₁ q.dom.c₂ (W.χ γ)) x j} := by
    unfold missing; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [ev]
  refine Nat.card_le_card_of_injective (fun γ => ⟨Fin.cast len γ.1, fun hit => γ.2 ?_⟩) fun a b hab => Subtype.ext (Fin.ext (congrArg (fun y => (y.1 : Fin _).1) hab))
  obtain ⟨r, r1, r2, r3, r4⟩ := hit
  obtain ⟨⟨γ, hγ⟩, bad⟩ := γ
  change r ∈ Sample.drawn _ _ _ _ _ _ (W.χ ⟨γ, len ▸ hγ⟩) at r1
  rw [← mem_draw hW hs] at r1
  -- the draw is not empty, so it is the layer
  have ed := draws_spec hW hs
  have ef : picks q = (layersS (256 * q.fx.b ^ 6) q.fx.sd.χ.toList q.pts).val.2.map fun P => if P.isEmpty then ((layersS (256 * q.fx.b ^ 6) q.fx.sd.χ.toList q.pts).val.2.filter fun P => !P.isEmpty).headD [] else P := rfl
  have e1 : (picks q)[γ]? = some (c.lays[γ]).lay.ps.toList := by rw [← hl, List.getElem?_map, List.getElem?_eq_getElem hγ]; rfl
  have e2 : (layersS (256 * q.fx.b ^ 6) q.fx.sd.χ.toList q.pts).val.2[γ]? = some (BelowHalf.layer (bins W.n) (top W I q) q.pts (1 + W.χ ⟨γ, len ▸ hγ⟩ % top W I q)) := by
    rw [ed, List.getElem?_map, List.getElem?_ofFn, dif_pos (len ▸ hγ)]; rfl
  rw [ef, List.getElem?_map, e2, Option.map_some, Option.some_inj] at e1
  have ne : (BelowHalf.layer (bins W.n) (top W I q) q.pts (1 + W.χ ⟨γ, len ▸ hγ⟩ % top W I q)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem r1
  rw [ne] at e1
  simp only [Bool.false_eq_true, ite_false] at e1
  rw [e1] at r1
  obtain ⟨m, hm, em⟩ := List.getElem_of_mem r1
  have hm' : m < (c.lays[γ]).lay.ps.size := by rwa [Array.length_toList] at hm
  have mr : (0 : ℤ) ≤ m ∧ (m : ℤ) ≤ (c.lays[γ]).lay.last := ⟨Int.natCast_nonneg _, by unfold Lay.last; omega⟩
  have pm : (c.lays[γ]).lay.pt m = r := by
    obtain ⟨_, e⟩ := pt_get (c.lays[γ]).lay mr.1 mr.2
    rw [e, ← em]; simp
  have G := g _ (List.getElem_mem hγ)
  refine ⟨m, mr, ?_, ?_⟩
  · show x ≤ ((c.lays[γ]).lay.pt m).2 ∧ ((c.lays[γ]).lay.pt m).2 ≤ j
    rw [pm]; exact ⟨r2, r3⟩
  · exact lay_hit hW G ⟨hx.1.1, hx.2.2⟩ mr (by rw [pm]; exact r2) (by rw [pm]; exact r3) (by rw [pm]; exact r4)

/-- **The change of the raw scores of the cell** is one mask for each event of the span. -/
theorem cell_masks (hW : W.Ok B) (hs : Site W I N q v) {u t : ℕ} (h : u ≤ t) : Masks (full q.dom.r₁ q.dom.r₂ q.dom.c₁ q.dom.c₂) (evs (I.seen W q.dom) u t) fun x j => I.score W t x j - I.score W u x j := by
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := hs.box
  have a := Masks.cut (a := q.dom.r₁) (b := q.dom.r₂) (c := q.dom.c₁) (d := q.dom.c₂) le_rfl (by omega) (by omega) le_rfl (lossMasks _ _ _ I.a I.b q.dom.r₁ q.dom.c₂ hs.place.slab.2.1 (row_dates hW hs h))
  refine a.congr fun x j f => ?_
  obtain ⟨f1, f2⟩ := feas_full.1 f
  have e : ∀ t, trans (row W I q t) I.a I.b x j = I.score W t x j := fun t => by
    unfold trans; rw [if_pos (by omega)]; exact row_score hW f1.1 f2.2 t
  rw [e, e]

end RangeLIS.Curve.Ind.Tall
