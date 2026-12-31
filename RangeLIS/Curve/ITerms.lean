import RangeLIS.Curve.IClaims
import RangeLIS.Curve.TAdoptStatements
import RangeLIS.Curve.TServices
import RangeLIS.Curve.GDefs
import RangeLIS.Curve.SRawWords

/-!
# The step of the induction: what the terms of a group offer to its services

**Paper:** `thm:levels`.

The step from the children to a group goes in two halves.  First the terms: small ones without children (B4, B5), a high cell from its groups at the level `i+1` (D4), the low crossing from its groups at the level `i` (D5).  Then the services of `Claims` from the terms (T5, S2, H, P2, O3, E1), without a look at the children.  This file is the interface between the halves; it names one contract for each object.

| text | here |
|---|---|
| T4, D2: event logs, generations, the index of a closed region | `LogKit` |
| T2: a high cell with all layers, any two dates, the four lines | `HighTerm.stand`: `Standing` (`TAdoptStatements.lean`); `cover` with `η = L³` from the sample |
| T3: "a raw restricted solver for that endpoint `v`" | `HighTerm.stay`: `Fixed.Good` at the birth and at the closing date |
| "An immediate term can use `P_C = 1`"; "zero in the immediate case" | the allowance is `P_C + 1`, and `P_C = 0` for a small term, whose legs are adopted at every event |
| D1, "The low ones are on the raw crossing rectangle"; the ordinary terms of a small triangle | `FlatTerm`: screen between any two dates, points at a date |
| "Save or private direct work" | `grab` |
| R5: "by paper 2, even on the extended domain" | `HighTerm.geo`: the legs as `legFirst`, `legSecond` |
| P1, P2: "a restricted solver for `f_i^u + M_v` where `v` is its own direct matrix reference", with the two bullets on `v`; H for a layer; P2, all terms in use together | `Searches`: `View.Good` (`GDefs.lean`) |
| the contacts of H, as S2 reads them | `Noted` |
| O3: which term a version belongs to, and what it answers | `Slots` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Sel (Marks)
open RangeLIS.PaperText.Below (bits)
open WaveLIS (Point)

namespace Place

variable (W : Truth) (I : Place)

/-- The number of events in the span of `b` between the dates `s` and `s + 1`. -/
def seen (b : Box) (s : ℕ) : ℕ := ((I.own W s (s + 1)).filter fun v => decide (b.Sees v.c.2)).length

/-- The last date until `D` at which the generation `g` serves; its closing date is included. -/
noncomputable def until_ (G : History) (g : Gen) (D : ℕ) : ℕ := by
  classical exact if g ∈ G.V (I.loc W D) then D else I.date W (G.last g (I.loc W D))

/-- `t` is a date of the life of `g`. -/
def Serving (G : History) (g : Gen) (D t : ℕ) : Prop := I.date W g.birth ≤ t ∧ t ≤ I.until_ W G g D

end Place

/-! ### Programs -/

/-- **What the state knows of the generations.**  `clock`, `date`: from a date of the file to the clock of the group and back; `all t`: the generations in use at the date `t`; `near t j`: the terms in use with the exit `j`; `path … index` are the fields of `Services` of T5, on the clock of the group; `ys`: the heights of the events; `now`: the present clock reading. -/
structure LogKit where
  clock : ℕ → Steps ℕ
  date : ℕ → Steps ℕ
  all : ℕ → Steps (List Gen)
  near : ℕ → ℤ → Steps (List (Gen × Term))
  path : ℕ → Steps (List Gen)
  stop : Gen → ℕ → Steps (Option ℕ)
  hit : Gen → ℤ → Steps (List Term)
  index : Gen → Box → Steps (Option ℤ)
  ys : Array ℤ
  now : ℕ

/-- **Programs of the terms.**  A field without `Steps` is one read of a stored array, at the name `C.name` of the term.  `tag C γ`: the name of the layer number `γ`; **A layer is named by its number `γ` in `stand C`** (a `StandLayer` is a bundle of programs, nobody can compare two of them).  `stay C γ`: the solver of T3 at the birth (`false`) and at the closing date; `mark C γ q`: the pivot `q` of the layer number `γ` as a vertex; `pts C t`: the points in the span at the date `t`.  `grab C t`: the private direct data of one term at the date `t`; `leg`, `mat`: reading them.  `turned C`: the changes of the two legs in each layer, if the last event has completed an adoption.  `last C t`: for a term that is not a high cell, the latest date until `t` with stored entries; `kept C v`: these entries.  `view q π t`: all terms in use at the date `t`, with their searches for the frozen family of the period `π`, read through `q`; nothing else depends on the family; `b`: the logarithm `L`, kept from the birth; `ext`, `steep`: the slopes of the extended legs and of the continued inputs. -/
structure TermKit where
  b : ℕ
  ext : ℤ
  steep : ℤ
  Grab : Type
  σ : Type
  [inhσ : Inhabited σ]
  τ : Type
  high : Term → Bool
  tag : Term → ℕ → ℕ
  stand : Term → List StandLayer
  stay : Term → ℕ → Bool → Fixed
  mark : Term → ℕ → ℤ → Steps Point
  pts : Term → ℕ → Steps (List Point)
  across : Term → ℕ → ℕ → Screen
  values : Term → ℕ → List (ℤ × ℤ) → Steps (List ℤ)
  grab : Term → ℕ → Steps Grab
  leg : Grab → ℕ → Entry × Entry
  mat : Grab → Entry
  turned : Term → Option (List (List Shift × List Shift))
  last : Term → ℕ → Steps ℕ
  kept : Term → ℕ → Entry
  view : Lent → ℕ → ℕ → One.View σ τ

attribute [instance] TermKit.inhσ

/-- What the statements know of the high cells: the extended legs `A`, `C` of a layer at every date, the heights of its pivots, its adoption dates; `steep`: the slope with which H continues the inputs. -/
structure Depth where
  A : Term → StandLayer → ℕ → Mat
  C : Term → StandLayer → ℕ → Mat
  ht : Term → StandLayer → ℤ → ℤ
  at_ : Term → StandLayer → ℕ → ℕ
  steep : ℤ

/-! ### The claims for the logs -/

/-- **T4 and D2 at the present date `D`.** -/
structure LogKit.Good (L : LogKit) (K : ℕ) (W : Truth) (I : Place) (M : Meaning) (D : ℕ) : Prop where
  clock : ∀ t, I.D₀ ≤ t → t ≤ D → (L.clock t).val = I.loc W t ∧ (L.clock t).cost ≤ K
  date : ∀ s ≤ I.loc W D, (L.date s).val = I.date W s ∧ (L.date s).cost ≤ K
  all : ∀ t, I.D₀ ≤ t → t ≤ D → (L.all t).val = M.G.V (I.loc W t) ∧ (L.all t).cost ≤ K * ((M.G.V (I.loc W t)).length + 1)
  near : ∀ t j, I.D₀ ≤ t → t ≤ D → I.d ≤ j → j ≤ I.e → (L.near t j).val = (M.G.V (I.loc W t)).flatMap (fun g => (g.terms.filter fun C => One.exit j C.dom).map fun C => (g, C)) ∧ (L.near t j).cost ≤ K
  now : L.now = I.loc W D
  ys : ∀ m, L.ys.getD m I.d = (M.G.stop (I.loc W D)).y m
  /-- the first four fields of `Services.Good`, for the history that is stopped at the present date -/
  log : ∃ Q : Services, (Q.path = L.path ∧ Q.stop = L.stop ∧ Q.hit = L.hit ∧ Q.index = L.index) ∧ let G := M.G.stop (I.loc W D)
    (∀ s, (Q.path (s + 1)).val = (G.V s).filter (fun g => decide (g.dom.Sees (G.y (s + 1)))) ∧ (Q.path (s + 1)).cost ≤ K * ((Q.path (s + 1)).val.length + 1)) ∧
    (∀ s t g, s ≤ t → g ∈ G.V s → (∀ v, (Q.stop g t).val = some v → v ≤ t ∧ G.Ends g v) ∧ ((Q.stop g t).val = none → g ∈ G.V t) ∧ (Q.stop g t).cost ≤ K) ∧
    (∀ s g y, g ∈ G.V s → (Q.hit g y).val = g.terms.filter (fun C => decide (C.dom.Sees y)) ∧ (Q.hit g y).cost ≤ K * ((Q.hit g y).val.length + 1)) ∧
    ∀ g v, G.Ends g v → ExactOn (Q.index g) g.dom (fun x j => G.T v x j - G.T g.birth x j) K

variable (N : Num) (K : ℕ) (W : Truth) (I : Place) (M : Meaning) (Y : Depth) (T : TermKit) (D : ℕ)

/-! ### The claims for terms -/

/-- `T.pts C t` lists the points in the span of `C` by slots, at every date of the life. -/
def PtsAre (g : Gen) (C : Term) : Prop := ∀ t, I.Serving W M.G g D t → (∀ c, c ∈ (T.pts C t).val ↔ c ∈ I.pop W t ∧ C.dom.Sees c.2) ∧ (T.pts C t).val.Pairwise (fun c c' => c.1 < c'.1) ∧ (T.pts C t).cost ≤ K * ((T.pts C t).val.length + 1)

/-- **One high cell `C` of the generation `g`**, all layers. -/
structure HighTerm (g : Gen) (C : Term) : Prop where
  /-- T2 with B3; the screens inside an adoption interval (`Adopted.Good.near`) are those of P6, with the additive price `P_C + 1` -/
  stand : ∃ H, Standing C.dom (T.stand C) (I.score W) (Y.A C) (Y.C C) (Y.ht C) (I.seen W C.dom) (Y.at_ C) (I.date W g.birth) (I.until_ W M.G g D) W.n K K (M.PC C + 1) H (bits W.n ^ 3) Y.steep
  /-- one layer for each draw, "keep duplicates"; **an empty draw is replaced, at its index, by a copy of one that is not empty** (difference from B2, "count empty layers"): so no layer is empty, and there are still `W.Q` layers, one for each draw -/
  few : ((T.stand C).length = W.Q ∧ W.Q ≤ K) ∧ ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → l.p₀ ≤ l.p₁ ∧ l.id = γ
  /-- (23): `r ≲ S / V` in a large generation; `r ≲ 1 + m / S` for (24) -/
  thin : ∀ l ∈ T.stand C, (¬ g.dom.Small → (l.p₁ + 1 - l.p₀).toNat * N.V ≤ K * N.S) ∧ (l.p₁ + 1 - l.p₀).toNat * N.S ≤ K * (N.S + held (M.recs g.birth) g.dom)
  /-- B2: `X ≤ Z` -/
  apart : C.dom.r₂ ≤ C.dom.c₁
  /-- the legs are those of real points and marks at every date, with one extension (R5, `legFirst`, `legSecond`) -/
  geo : ∃ mk : ℕ → ℤ → Point, (4 * W.n + 4 ≤ T.ext ∧ 2 * T.ext ≤ Y.steep) ∧
    PtsAre K W I M T D g C ∧
    ∀ γ l, (T.stand C)[γ]? = some l → Marks I.a I.b l.p₀ l.p₁ (mk γ) ∧ (∀ q, l.p₀ ≤ q → q ≤ l.p₁ → (T.mark C γ q).val = mk γ q ∧ (T.mark C γ q).cost ≤ K ∧ Y.ht C l q = (mk γ q).2 ∧ C.dom.Sees (mk γ q).2) ∧ (∀ q, l.p₀ ≤ q → q < l.p₁ → (mk γ q).2 < (mk γ (q + 1)).2) ∧
      ∀ t, I.Serving W M.G g D t → (∀ x q, C.dom.r₁ ≤ x → x ≤ C.dom.r₂ → l.p₀ ≤ q → q ≤ l.p₁ → Y.A C l t x q = legFirst (T.pts C t).val I.a (mk γ) T.ext x q) ∧ ∀ q j, l.p₀ ≤ q → q ≤ l.p₁ → C.dom.c₁ ≤ j → j ≤ C.dom.c₂ → Y.C C l t q j = legSecond (T.pts C t).val I.b (mk γ) T.ext q j
  /-- D4, "move the actual profiles from the preceding adoption to this date": if the last event has completed an adoption, the changes of both legs since the one before, as R5 reads them; the number of intervals is `≲ r · H`.  An adoption is caused by an event in the span -/
  turned : g ∈ M.G.V (I.loc W D) → ∀ (γ : ℕ) (l : StandLayer) (i : ℕ), (T.stand C)[γ]? = some l → Y.at_ C l i < D → D = Y.at_ C l (i + 1) → (∃ s, s + 1 = D ∧ 1 ≤ I.seen W C.dom s) ∧ ∃ (L : List (List Shift × List Shift)) (VA VC : List Shift), T.turned C = some L ∧ L[γ]? = some (VA, VC) ∧
    ((∀ v ∈ VA, (l.p₀ ≤ v.1 ∧ v.1 ≤ l.p₁) ∧ v.2.1 ≤ v.2.2.1) ∧ ∀ v ∈ VC, (l.p₀ ≤ v.1 ∧ v.1 ≤ l.p₁) ∧ v.2.1 ≤ v.2.2.1) ∧
    (∀ x p, (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁).Feas x p → Y.A C l D x p = Y.A C l (Y.at_ C l i) x p + nameLine VA p x) ∧
    (∀ p j, (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂).Feas p j → Y.C C l D p j = Y.C C l (Y.at_ C l i) p j + nameLine VC p j) ∧
    VA.length + VC.length ≤ K * ((l.p₁ + 1 - l.p₀).toNat * ∑ u ∈ Finset.Ico (Y.at_ C l i) D, I.seen W C.dom u)
  /-- an event in the span without an adoption leaves `none` -/
  quiet : g ∈ M.G.V (I.loc W D) → ∀ s, s + 1 = D → 1 ≤ I.seen W C.dom s → T.turned C = none ∨ ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → ∃ i, Y.at_ C l i < D ∧ D = Y.at_ C l (i + 1)
  /-- T3 at both ends of the life -/
  stay : ∀ γ l, (T.stand C)[γ]? = some l → ∀ s : Bool, (s = true → g ∉ M.G.V (I.loc W D)) → let v := if s then I.until_ W M.G g D else I.date W g.birth
    ((T.stay C γ s).p₀ = l.p₀ ∧ (T.stay C γ s).p₁ = l.p₁) ∧ (T.stay C γ s).Good (Y.ht C l) C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂ (Y.A C l v) (Y.C C l v) K W.n
  /-- the private capture (30): both legs of all layers, at any date -/
  grab : ∀ t, I.Serving W M.G g D t → (T.grab C t).cost ≤ K * (M.AC C + 1) ∧ ∀ γ l, (T.stand C)[γ]? = some l →
    (T.leg (T.grab C t).val γ).1.Reads (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁) (Y.A C l t) K ∧ (T.leg (T.grab C t).val γ).2.Reads (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂) (Y.C C l t) K

/-- **One other term**: the low crossing of a large generation (D5), or an ordinary term of a small one (B4). -/
structure FlatTerm (g : Gen) (C : Term) : Prop where
  /-- O4, "For arbitrary dates in this crossing's life"; zero behind the diagonal of a small triangle, as S4 reads it -/
  across : ∀ s t, I.Serving W M.G g D s → s ≤ t → I.Serving W M.G g D t → let c := ∑ u ∈ Finset.Ico s t, I.seen W C.dom u
    (T.across C s t).Good (boxS C.dom) (onF (fun x j => x ≤ j) fun x j => I.score W t x j - I.score W s x j) K (K * c) (K * (M.PC C + c))
  /-- T1 at a leaf reads the points -/
  pts : g.dom.Small → PtsAre K W I M T D g C
  values : ∀ t, I.Serving W M.G g D t → Rates.Points (T.values C t) (I.score W t) C.dom.Owns K (K * M.PC C)
  /-- the private opening (32) -/
  grab : ∀ t, I.Serving W M.G g D t → (T.grab C t).cost ≤ K * (M.AC C + 1) ∧ (T.mat (T.grab C t).val).Reads (One.half C.dom) (I.score W t) K
  /-- P1, the bullet on real names: "Require the number of earlier local events back to `v` to be `≲ P_C`"; stored entries at such a date -/
  kept : ∀ t, I.Serving W M.G g D t → let v := (T.last C t).val; (I.Serving W M.G g D v ∧ v ≤ t) ∧ ∑ u ∈ Finset.Ico v t, I.seen W C.dom u ≤ K * (M.PC C + 1) ∧ (T.last C t).cost ≤ K ∧ (T.kept C v).Reads (One.half C.dom) (I.score W v) K

/-- **How often a term that is not a high cell gets a new reference**: a selector costs `≲ 1 +` its longest chain, and the events since the last one pay it: `S V y ≲ S · (D₀ y)` for the low cell, `≲ S` for one event in a small triangle.  Asked only at an event in the span. -/
def Renews (g : Gen) (C : Term) : Prop := ∀ t t', I.Serving W M.G g D t → t ≤ t' → I.Serving W M.G g D t' → (∃ s, s + 1 = t' ∧ 1 ≤ I.seen W C.dom s) → let v := (T.last C t).val; let v' := (T.last C t').val
  v < v' → (if C.dom.r₂ ≤ C.dom.c₁ then (I.score W v' C.dom.r₁ C.dom.c₂).toNat else (T.pts C v').val.length) + 1 ≤ K * N.S * ∑ u ∈ Finset.Ico v v', I.seen W C.dom u

/-- All terms of one kind, of all generations until the date `D`. -/
def AllTerms (kind : Gen → Bool → Prop) : Prop := ∀ s ≤ I.loc W D, ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, kind g (T.high C) →
  if T.high C then HighTerm N K W I M Y T D g C else FlatTerm K W I M T D g C

/-! ### The claims for the searches with an incoming family -/

/-- The frozen inputs with their steep continuation (H). -/
def Fam.steep (φ : Fam) (π : ℕ) : Mat := High.low φ.lo Y.steep (φ.f π)

def Fam.Name (φ : Fam) (i : ℤ) : Prop := φ.n₀ ≤ i ∧ i ≤ φ.n₁

/-- **All terms in use together** at the date `t` of the period `π` (R2, R5, B5, O4 for the single terms): the ages, flags and prices above `K` add up to at most `P_G` at the two dates and the events between them.  At most the part `1/L²` of the layers misses a pair, so H finds contacts for 19 of 20. -/
def Searches (q₀ : Lent) (φ : Fam) (π t : ℕ) : Prop := ∃ (G : One.Stand T.σ T.τ) (q miss : ℕ), (20 * ((bits W.n + 3) * miss) ≤ q ∧ G.age ≤ W.es.length ∧ 2 ≤ Y.steep ∧ T.b = bits W.n) ∧
  (T.view q₀ π t).Good G φ.Name (φ.steep Y π) (I.score W t) Y.steep W.n K q miss K (K * (M.load W I π + M.load W I t + (I.own W π t).length)) ∧
  ((T.view q₀ π t).d = I.d ∧ (T.view q₀ π t).e = I.e) ∧
  ∀ x j a m, 20 * m ≤ q → I.d ≤ x → x ≤ j → j ≤ I.e → One.Noted G (I.score W t) m x j a → M.note t x j a

/-! ### The notes -/

/-- **A right note** for the edge `(x, j)` at the date `t`, the content of `NoteOk` (`SRawWords.lean`) for all high cells in use at this date: entries are first contacts, and at most a twentieth of the layers has none. -/
def Noted (t : ℕ) (x j : ℤ) (con : Notes ℕ) : Prop := con.length ≤ K ∧ ∀ g ∈ M.G.V (I.loc W t), ∀ C ∈ g.terms, T.high C = true → C.dom.Has x j →
  (∀ γ l, (T.stand C)[γ]? = some l → ∀ s, List.lookup (T.tag C γ) con = some s → IsLeast {q | (l.p₀ ≤ q ∧ q ≤ l.p₁) ∧ Y.A C l t x q + Y.C C l t q j = I.score W t x j} s) ∧
    20 * ((List.range (T.stand C).length).countP fun γ => decide (List.lookup (T.tag C γ) con = none)) ≤ (T.stand C).length

/-! ### What a version at an opening can answer -/

/-- A term of the sweep O3: an ordinary term or one layer, as the programs see it. -/
abbrev Slot := Low.Plain ⊕ Low.Layered

/-- **The terms of the captured block `B` at the date `t`.**  `slot m`: the term, the number of its layer (`0` for a flat term), and its searches; `seat C γ`: the number of a term and a layer in the block; `means m s w`: the version `s` of the term `m` has the weights `w`.  So `OneReads`, `TwoReads` answer all old questions for an artificial family. -/
structure Slots (B : Low.Block Low.Ver) (means : ℕ → Low.Ver → (ℤ → ℤ) → Prop) (slot : ℕ → Term × ℕ × Slot) (seat : Term → ℕ → Steps ℕ) (t : ℕ) : Prop where
  flat : ∀ g ∈ M.G.V (I.loc W t), ∀ C ∈ g.terms, T.high C = false → let m := (seat C 0).val; (m < B.N ∧ (seat C 0).cost ≤ K) ∧ (slot m).1 = C ∧ (slot m).2.1 = 0
  /-- O3, "for each nonempty high layer" -/
  layer : ∀ g ∈ M.G.V (I.loc W t), ∀ C ∈ g.terms, T.high C = true → ∀ γ l, (T.stand C)[γ]? = some l → l.p₀ ≤ l.p₁ → let m := (seat C γ).val; (m < B.N ∧ (seat C γ).cost ≤ K) ∧ (slot m).1 = C ∧ (slot m).2.1 = γ
  is : ∀ m < B.N, let C := (slot m).1; (∃ g ∈ M.G.V (I.loc W t), C ∈ g.terms) ∧ match (slot m).2.2 with
    | .inl Q => (T.high C = false ∧ B.term m = Q.ops ∧ Q.x₀ = C.dom.r₁ ∧ Q.x₁ = C.dom.r₂ ∧ Q.z₀ = C.dom.c₁ ∧ Q.z₁ = C.dom.c₂) ∧
        ∃ A : Mat, (∀ x j, (One.half C.dom).Feas x j → A x j = I.score W t x j) ∧ Q.Fits A W.n K (2 * W.n) ∧ ∀ s w, means m s w ↔ Low.OneIs Q.a Q.slab A s.one w
    | .inr Q => (T.high C = true ∧ B.term m = Q.ops ∧ Q.x₀ = C.dom.r₁ ∧ Q.x₁ = C.dom.r₂ ∧ Q.z₀ = C.dom.c₁ ∧ Q.z₁ = C.dom.c₂) ∧
        ∃ l, (T.stand C)[(slot m).2.1]? = some l ∧ Q.p₀ = l.p₀ ∧ Q.p₁ = l.p₁ ∧ Q.Fits (Y.A C l t) (Y.C C l t) (Y.ht C l) W.n K (2 * W.n) ∧ ∀ s w, means m s w ↔ Q.Is (Y.A C l t) (Y.C C l t) s w

end RangeLIS.Curve.Ind
