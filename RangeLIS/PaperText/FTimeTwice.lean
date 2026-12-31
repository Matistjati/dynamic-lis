import RangeLIS.PaperText.FTimeRoute
import RangeLIS.BelowHalf.RouteCuts

/-!
# The static scores at the birth of a route, with doubled coordinates (`lem:static-scores`)

The oracle of the library asks that no point shares a slot or a height with a source.  In the text a source is a grid vertex: a pivot, a *turned* pivot (then the point at the next height has its height), or
a vertex in slot 0.  As in the proof of `lem:static-scores` the coordinates are doubled: a point gets the coordinates `2j`, a vertex `2j+1`.  So the condition holds for every route, and nothing is asked of the
sources and the points (`staticT_good` in `FTimeReal.lean`).

`Twin`: a stored profile, that is a lazy store over one row of the oracle, as `Root` of the library, but read at the vertices `(2x+1,2t+1)`.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Vecs Wave Start snapPrice)
open RangeLIS.BelowHalf (Store.Vec Store.Cold)
open RangeLIS.BelowHalf.Store (vecGood)
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock (snapGood snapOps)
open DynLIS.CubeBlock.K3 (Cheap)

/-- "a point": both coordinates doubled. -/
def twoP (c : Pt) : Pt := (2 * c.1, 2 * c.2)

/-- "a vertex": between the points. -/
def twoV (u : Pt) : Pt := (2 * u.1 + 1, 2 * u.2 + 1)

theorem twoP_inj : Function.Injective twoP := fun c d h => by
  unfold twoP at h; rw [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)

theorem two_slt {c d : Pt} : twoP c ≺ twoP d ↔ c ≺ d := by
  change 2 * c.1 < 2 * d.1 ∧ 2 * c.2 < 2 * d.2 ↔ c.1 < d.1 ∧ c.2 < d.2; omega

theorem two_between {u v c : Pt} : (twoV u ≺ twoP c ∧ twoP c ≤ twoV v) ↔ (u ≺ c ∧ c ≤ v) := by
  change (2 * u.1 + 1 < 2 * c.1 ∧ 2 * u.2 + 1 < 2 * c.2) ∧ (2 * c.1 ≤ 2 * v.1 + 1 ∧ 2 * c.2 ≤ 2 * v.2 + 1) ↔ (u.1 < c.1 ∧ u.2 < c.2) ∧ (c.1 ≤ v.1 ∧ c.2 ≤ v.2)
  omega

/-- **Doubling changes no score.** -/
theorem ch_two (P : Finset Pt) (u v : Pt) : ch (P.image twoP) (twoV u) (twoV v) = ch P u v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hc, e⟩ := exists_len (btw (P.image twoP) (twoV u) (twoV v))
    unfold ch; rw [← e]
    have sub : C ⊆ (P.filter fun c => twoP c ∈ C).image twoP := fun d hd => by
      obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_btw.1 (hC hd)).1
      exact mem_image_of_mem _ (mem_filter.2 ⟨hc, hd⟩)
    refine (card_le_card sub).trans (card_image_le.trans (le_len (fun c hc => ?_) ?_))
    · have h := (mem_filter.1 hc)
      exact mem_btw.2 ⟨h.1, two_between.1 (mem_btw.1 (hC h.2)).2⟩
    · intro c hc1 d hd1 hne
      have := hc _ (mem_filter.1 hc1).2 _ (mem_filter.1 hd1).2 (fun h => hne (twoP_inj h))
      rwa [two_slt, two_slt] at this
  · obtain ⟨C, hC, hc, e⟩ := exists_len (btw P u v)
    unfold ch; rw [← e, ← card_image_of_injective C twoP_inj]
    refine le_len (fun d hd => ?_) ?_
    · obtain ⟨c, hc', rfl⟩ := mem_image.1 hd
      have := mem_btw.1 (hC hc')
      exact mem_btw.2 ⟨mem_image_of_mem _ this.1, two_between.2 this.2⟩
    · intro c hc1 d hd1 hne
      obtain ⟨c, hc', rfl⟩ := mem_image.1 hc1
      obtain ⟨d, hd', rfl⟩ := mem_image.1 hd1
      rw [two_slt, two_slt]
      exact hc c hc' d hd' (fun h => hne (by rw [h]))

/-! ### A stored profile -/

/-- The oracle, the number of the source, the slot, and the changes since the birth. -/
structure Twin where
  snap : DynLIS.CubeBlock.K4.Snap
  i : ℕ
  x : ℤ
  v : Store.Vec

namespace Twin

/-- The first values.  No minimum is ever asked. -/
def cold (r : Twin) : Store.Cold := .points fun t => snapOps.read r.snap r.i (2 * r.x + 1, 2 * t + 1)

def rd (r : Twin) (t : ℤ) : Steps ℤ := r.v.get r.cold t

def fix (r : Twin) (e : Wave) : Steps Twin := do
  let v ← r.v.add r.cold e.lo e.hi (BelowHalf.Piece.sign e.up)
  return ⟨r.snap, r.i, r.x, v⟩

/-- The price of one reading of the oracle, whose coordinates are up to `2n+1`. -/
def price (n : ℕ) : ℕ := snapPrice (2 * n + 1)

/-- The profile stands for `w` on `l … b`: `f` are its first values, `F` its present ones. -/
def Is (n : ℕ) (r : Twin) (l b : ℤ) (w : ℤ → ℤ) : Prop := (l ≤ b ∧ b - l ≤ n) ∧
  ∃ f F, r.cold.Reads (price n) l b f ∧ Store.Vec.Is False f l b r.v F ∧ ∀ t, l ≤ t → t ≤ b → F t = w t

variable {n : ℕ} {r : Twin} {l b : ℤ} {w : ℤ → ℤ}

theorem rd_spec (H : r.Is n l b w) {t : ℤ} (h1 : l ≤ t) (h2 : t ≤ b) : (r.rd t).val = w t ∧ (r.rd t).cost ≤ vecGood.1.unit n (price n) := by
  obtain ⟨⟨a, c⟩, f, F, hC, hv, e⟩ := H
  obtain ⟨g1, g2⟩ := ((vecGood.2 n _ l b r.cold f a c hC).2 False r.v F False.elim hv).1 t h1 h2
  exact ⟨g1.trans (e t h1 h2), g2⟩

theorem fix_spec (H : r.Is n l b w) (e : Wave) : (r.fix e).val.Is n l b (fun t => w t + e.at t) ∧ (r.fix e).cost ≤ vecGood.1.unit n (price n) := by
  obtain ⟨⟨a, c⟩, f, F, hC, hv, h⟩ := H
  obtain ⟨g1, g2⟩ := ((vecGood.2 n _ l b r.cold f a c hC).2 False r.v F False.elim hv).2.1 e.lo e.hi (BelowHalf.Piece.sign e.up)
  refine ⟨⟨⟨a, c⟩, f, _, hC, g1, fun t h1 h2 => ?_⟩, by simpa [fix] using g2⟩
  simp only [Wave.at, ← h t h1 h2]
  split_ifs <;> simp

end Twin

/-- One price for all operations. -/
def rootPrice : {P : Price // ∀ n, vecGood.1.unit n (Twin.price n) ≤ P.unit n 0 ∧ Twin.price n + vecGood.1.unit n 0 ≤ P.unit n 0} := by
  obtain ⟨P, hP⟩ := Cheap.both (f := fun n _ => vecGood.1.unit n (snapGood.1.unit (2 * n + 1) 0)) (g := fun n _ => snapGood.1.unit (2 * n + 1) 0 + vecGood.1.unit n 0)
    (by cheap) (by cheap)
  exact ⟨P, fun n => hP n 0⟩

/-- The two operations of a stored profile. -/
def twinVecs : Vecs Twin := ⟨Twin.rd, Twin.fix⟩

theorem twin_good (n : ℕ) : twinVecs.Good (Twin.Is n) (rootPrice.1.unit n 0) :=
  { congr := fun ⟨a, f, F, h1, h2, h3⟩ h => ⟨a, f, F, h1, h2, fun t t1 t2 => (h3 t t1 t2).trans (h t t1 t2)⟩
    rd := fun H h1 h2 => (Twin.rd_spec H h1 h2).imp id (·.trans (rootPrice.2 n).1)
    fix := fun e H => (Twin.fix_spec H e).imp id (·.trans (rootPrice.2 n).1) }

/-- **The static scores.**  "`O(n log n)`": the coordinates of all points and sources are doubled, and the oracle of the library is built.  Nothing is computed for a profile at the start. -/
def staticT (n : ℕ) : Start DynLIS.CubeBlock.K4.Snap Twin where
  build ps Z := do
    let ps' ← mapL twoV ps
    let Z' ← mapL twoP Z
    snapOps.build (2 * n + 1) ps' Z'
  root hi S i p x := do
    let v ← Store.Vec.start p.2 hi
    return ⟨S, i, x, v⟩

end RangeLIS.PaperText.Below
