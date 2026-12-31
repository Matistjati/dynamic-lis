import RangeLIS.Curve.DoorTerm
import RangeLIS.Curve.KSmTerm

/-!
# The small tool: the life as the contract knows it, and all prices

**Paper:** `lem:query`, `lem:assignments`.

* **`host_of`**: `Host` from `Living` (T4, D2) and `Told` (the bridge to B4).
* **`Site.whole`**: the sum of all prices of B4, B5 and E2; `≲ 1` by `Slight`, so below the constant of the contract.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.PaperText.Below (bits)
open Ind (Truth Meaning)
open Ind.Comp (Living)

variable {B : ℕ} {W : Truth} {I : Ind.Place} {M : Meaning} {g : Gen} {p : Ind.Plot} {D v : ℕ} {shut : Bool} {N : Ind.Num} {q : Site} {PL PS R : Price} {K' : ℕ}

/-- **One life of a small generation.** -/
theorem host_of (hW : W.Ok B) (L : Living W I N M g p D v shut) (hs : g.dom.Small) (hd : p.dom = tri p.dom.r₁ p.dom.c₂)
    (t : Ind.Told W I N p v (siteAt p) (listOf W (spot I p)) (actOn W (spot I p))) : Host W I M g D v shut (siteAt p) (listOf W (spot I p)) (actOn W (spot I p)) p.D := by
  have e := siteAt_eq L.fix
  have e1 : (siteAt p).d = p.dom.r₁ := by rw [e]
  have e2 : (siteAt p).e = p.dom.c₂ := by rw [e]
  have J := (spot_ok L).labels
  have lab : I.d ≤ p.dom.r₁ ∧ p.dom.c₂ ≤ I.e := L.box.2
  have sh := L.shut
  refine ⟨t.given, L.birth, L.until_, fun h => ?_, fun h => ?_, L.dates.2.1.trans L.dates.2.2, hs, ?_, ?_, fun s h1 h2 x j hx hxj hj => ?_, fun u h1 h2 s => ?_, fun s _ _ c h1 h2 => ?_⟩
  · cases shut with
    | true => exact absurd h sh
    | false => exact ⟨rfl, sh.2⟩
  · cases shut with
    | true => rfl
    | false => exact absurd sh.1 h
  · rw [t.start, ← L.recs.1]; exact L.list.2.2
  · refine ⟨⟨by rw [e], by rw [e]⟩, ⟨by rw [e], by rw [e]⟩, t.size.2.2.2, ?_⟩
    rw [e2]; exact J.2.2
  · rw [e1] at hx; rw [e2] at hj
    refine (t.score s h1 h2 x j ?_).symm
    rw [hd]
    exact ⟨⟨⟨hx, hxj.trans hj⟩, hx.trans hxj, hj⟩, hxj⟩
  · rw [e1] at h1; rw [e2] at h2
    exact (evT_seen hW (J := spot I p) (I := I) ⟨rfl, rfl, rfl⟩ lab ⟨h1, h2⟩ s).symm
  · rw [e1] at h1; rw [e2] at h2
    rw [mem_listOf]
    unfold Ind.Place.pop
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1, lt_of_le_of_lt lab.1 h1, h2.trans lab.2⟩, fun h => ⟨h.1, h.2.1, h1, h2⟩⟩

/-! ### The prices -/

/-- All prices of a small triangle together. -/
def Site.whole (PL PS R : Price) (q : Site) : ℕ :=
  q.unit (standPrice PL (parts PL PS).hi).1 1 + (parts PL PS).hi.unit q.n 0 + q.pen + (Log.price₂.1.unit q.n 0 + 2 * q.ws.length + 2) + (PL.unit q.n 0 + 1) + (parts PL PS).PF.unit q.n 0 + 2 +
    q.flat PL PS + q.fan + q.mass + (q.bear PL PS (q.unit R 3) + 1) + q.move PL PS (q.unit R 3) + q.closing (parts PL PS).PF

theorem Slight.bear (PL PS R : Price) : Slight fun q => q.bear PL PS (q.unit R 3) :=
  (((parts PL PS).birth_slight _).add (.unit R 3)).add (((((Slight.const 4).mul .fan).add (((Slight.const 4).mul .fan).mul .wrap)).add (Slight.pen.mul .fan)).add ((Slight.const 2).mul .wrap))

theorem Slight.move (PL PS R : Price) : Slight fun q => q.move PL PS (q.unit R 3) :=
  (((parts PL PS).step_slight.add (Slight.fan.mul (((Slight.const 2).mul .wrap).add (.const 4)))).add (.const 6)).add (.unit R 3)

theorem Slight.whole (PL PS R : Price) : Slight (Site.whole PL PS R) :=
  ((((((((((((Slight.unit _ 1).add (.price _)).add .pen).add (((Slight.price _).add ((Slight.const 2).mul .draws)).add (.const 2))).add ((Slight.price _).add (.const 1))).add (.price _)).add (.const 2)).add (.flat PL PS)).add .fan).add .mass).add
    ((Slight.bear PL PS R).add (.const 1))).add (.move PL PS R)).add (.closing _)

/-- Every single price is below the constant. -/
structure AllCheap (K' : ℕ) (q : Site) (PL PS R : Price) : Prop where
  high : HighCheap K' q PL PS ((parts PL PS).PF.unit q.n 0)
  flat : q.flat PL PS ≤ K'
  fan : q.fan ≤ K'
  mass : q.mass ≤ K'
  bear : q.bear PL PS (q.unit R 3) + 1 ≤ K'
  move : q.move PL PS (q.unit R 3) ≤ K'
  closing : q.closing (parts PL PS).PF ≤ K'

theorem all_cheap (h : q.whole PL PS R ≤ K') : AllCheap K' q PL PS R := by
  unfold Site.whole at h
  exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩

end RangeLIS.Curve.Little
