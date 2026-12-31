import RangeLIS.Short.ShortSizeKitItem
import RangeLIS.Short.ShortSizeKitIn
import RangeLIS.Short.SweepKit

/-!
# Short proof, sizes of the numbers in the desks, 7: the state of a low calculation, and **`lowKit.Sized LowNum`**

**Paper:** `sec:formal`, "The size of the numbers"; `sec:sweep`.

| stored | field |
|---|---|
| `n`, the number of groups | `nums` |
| for each group the profiles west of it, the versions of its items (sums of weights, thresholds of the switch trees), the numbers of the items, the rectangles of the terms | `groups` (`GroupNum`) |
| the last profiles | `last` |
| the signed rectangles of the scores: four sides and the weight | `rects` |

**The numbers of the items** are places in the array of the items of the group; they are at most its length, and this is what `GroupNum` says of them.  The length is known only with the exponent of the views (`many`).
Functions (the one-column structures, the desks of cold starts, the views in the dictionary apart from their rectangles) are not data.
The sweep makes all numbers anew, so the bound does not grow with the date: `(n + 2)^5` is enough.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Ver Versions groupsGood)
open RangeLIS.Curve.Size (Sized sized_cons sized_nil sweepN vecN verN TabIn RectAt vec_sized)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat)
open DynLIS.CubeOuter (lg)
open KitRow (KeptOut StoreOut row_in)
open LowT (LowLaws low_laws)

/-- The versions of a group with `N` items. -/
def VersNum (M N : ℕ) : Versions Ver → Prop
  | ⟨num, tab⟩ => Sized (M : ℤ) (vecN num) ∧ TabIn (M : ℤ) (TabIn ((N : ℤ) + 3) fun s => Sized (M : ℤ) (verN s)) tab

/-- What a sweep keeps of one group. -/
structure GroupNum (M : ℕ) (g : GroupKept) : Prop where
  store : Sized (M : ℤ) (sweepN g.kept.store)
  vers : VersNum M g.items.arr.size g.kept.vers
  items : g.items.at_.All fun p => p.1 + p.2 ≤ g.items.arr.size
  terms : g.terms.All fun r => Sized (M : ℤ) [r.1.box.X₀, r.1.box.X₁, r.1.box.C₀, r.1.box.C₁]

/-- **The numbers of the desk of a low calculation.** -/
structure LowNum (M : ℕ) (S : KitSt) : Prop where
  nums : S.n ≤ M ∧ S.t ≤ M
  groups : S.low.groups.size ≤ M ∧ ∀ g ∈ S.low.groups, GroupNum M g
  last : Sized (M : ℤ) (sweepN S.low.last)
  rects : ∀ x ∈ lowKit.rects S, RectAt (M : ℤ) M x

theorem keep_mem {H R C D : ℤ} {G : ℕ} : ∀ (ps : List Pre) (Ks : List (Low.Kept Ver)), List.Forall₂ (KeptOut H R C D G) (ps.map Pre.block) Ks →
    (keepT ps Ks).val.length ≤ ps.length ∧ ∀ g ∈ (keepT ps Ks).val, ∃ p ∈ ps, g.items = p.items ∧ g.terms = p.terms ∧ KeptOut H R C D G p.block g.kept
  | [], Ks, _ => by simp [keepT]
  | p :: ps, [], h => by cases h
  | p :: ps, K :: Ks, h => by
    rw [List.map_cons] at h
    cases h with
    | cons h hs =>
      obtain ⟨l, k⟩ := keep_mem ps Ks hs
      simp only [keepT, val_bind, val_pure, List.length_cons]
      refine ⟨by omega, fun g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨p, List.mem_cons_self, rfl, rfl, h⟩
      · obtain ⟨q, a, b⟩ := k g hg
        exact ⟨q, List.mem_cons_of_mem _ a, b⟩

/-- From the bounds of the library to one number. -/
theorem group_num {n M : ℕ} (h : 11 * (n + 2) ≤ M) {g : GroupKept} {p : Pre} (e : g.items = p.items) (eN : p.block.N = p.items.arr.size) (hi : p.items.at_.All fun q => q.1 + q.2 ≤ p.items.arr.size)
    (ht : g.terms.All fun r => Sized (M : ℤ) [r.1.box.X₀, r.1.box.X₁, r.1.box.C₀, r.1.box.C₁]) (k : KeptOut ((n : ℤ) + 2) (3 * n + 2) (2 * n + 3) (2 * n) (2 * n) p.block g.kept) : GroupNum M g := by
  obtain ⟨items, terms, ⟨store, ⟨num, tab⟩⟩⟩ := g
  obtain ⟨k1, ⟨k2, k3⟩, k4⟩ := k
  subst e
  rw [eN] at k4
  refine ⟨(k1.sized (by omega) (by omega)).mono (by omega), ⟨(vec_sized k2 k3 (by omega) (by omega)).mono (by omega), (k4.grow (by omega)).imp fun T q => q.imp fun s r => (r.sized (by omega)).mono (by push_cast; omega)⟩, hi, ht⟩

set_option maxHeartbeats 1000000 in
/-- **The numbers of a sweep.** -/
theorem sweep_num {b a : ℕ} {W : Truth} {I : Place} {Cd : CalcData} {μ : ℤ} {u : ℕ} {dv : ℤ → Steps ℤ} {G : ℕ → GView} (hW : W.Ok b) (ht : Cd.t ≤ W.n) (hI : I.Ok W) (hc : Cd.CutsOk I) (h1 : I.d < μ) (h2 : μ ≤ I.e)
    (hG : ReadsAt (lowCalc W I Cd μ) W G u W.n (L W.n ^ a)) (hdv : ∀ x, I.d ≤ x → x ≤ μ → (dv x).val = dividerAt W I μ u x ∧ (dv x).cost ≤ L W.n ^ a) {M : ℕ} (hM : 11 * (W.n + 2) ≤ M) :
    LowNum M (lowKit.sweep W.n Cd I μ dv G).val := by
  have hμ : I.d < μ ∧ μ ≤ I.e := ⟨h1, h2⟩
  obtain ⟨r1, r2, r3⟩ := place_range hI
  have hV : transAt W I u I.d I.e ≤ W.n := (trans_range hW (by omega)).2.trans (by omega)
  obtain ⟨e, hpre⟩ := pre_one a
  set P := preT W.n G Cd.t 1 with eP
  obtain ⟨p1, p2, -⟩ := pre_spec (n := W.n) (G := G) Cd.t 1
  rw [← eP] at p1 p2
  have key : ∀ f, f < Cd.t → ∃ s, (preOneT W.n (G (f + 1))).val.block.Good (blockI W (Cd.slab I (f + 1)) u (G (f + 1)) s) (blockCand W (Cd.slab I (f + 1)) u (G (f + 1)) s) (transAt W (Cd.slab I (f + 1)) u) I.d I.e (L W.n ^ e) (L W.n ^ (3 * a)) (blockR W (G (f + 1)) s) W.n ∧
      (preOneT W.n (G (f + 1))).val.block.N ≤ many W.n a := fun f hf => by
    obtain ⟨D, κ, cφ, cρ, fin, src, hV', -⟩ := hG (f + 1) (by omega) hf
    obtain ⟨-, -, s, -, x4, -, x6, -⟩ := hpre b W (Cd.slab I (f + 1)) u D κ cφ cρ fin (G (f + 1)) src _ hW (slab_ok hI hc hf) hV'
    exact ⟨s, x4, x6⟩
  choose! s hs using key
  -- the numbers of line 1
  have one : ∀ f, f < Cd.t → let p := (preOneT W.n (G (f + 1))).val
      Curve.Size.BlockIn ((W.n : ℤ) + 2) p.block ∧ (p.items.at_.All fun q => q.1 + q.2 ≤ p.items.arr.size) ∧ p.terms.All fun r => Sized (M : ℤ) [r.1.box.X₀, r.1.box.X₁, r.1.box.C₀, r.1.box.C₁] := fun f hf => by
    obtain ⟨D, κ, cφ, cρ, fin, src, hV', -⟩ := hG (f + 1) (by omega) hf
    have tm := fun j τ (e : ((G (f + 1)).term j).val = some τ) => (hV'.term j).2.2 τ e
    obtain ⟨i1, i2⟩ := arr_in (n := W.n) (m := 2 * L W.n) (d := lg W.n) (P := Curve.Size.TermIn ((W.n : ℤ) + 2)) (fun j τ e => items_in hW (slab_ok hI hc hf) (tm j τ e) (Text.one_le_pow _ _) le_rfl) (G (f + 1)).all.val ⟨#[], .nil⟩ (by simp) trivial
    refine ⟨block_in (by omega) i1, i2, boxes_in (P := fun t => Sized (M : ℤ) [t.X₀, t.X₁, t.C₀, t.C₁]) (fun j τ e => ?_) _ _ trivial⟩
    obtain ⟨⟨x0, x, x1, c0, c1⟩, c⟩ := (tm j τ e).box
    have x0 : I.d ≤ τ.box.X₀ := x0
    have x1 : τ.box.X₁ ≤ I.e := x1
    have c0 : I.d ≤ τ.box.C₀ := c0
    have c1 : τ.box.C₁ ≤ I.e := c1
    have ab : ∀ y : ℤ, I.d ≤ y → y ≤ I.e → |y| ≤ (M : ℤ) := fun y h1 h2 => by rw [abs_of_nonneg (by omega)]; omega
    exact sized_cons.2 ⟨ab _ (by omega) (by omega), sized_cons.2 ⟨ab _ (by omega) (by omega), sized_cons.2 ⟨ab _ (by omega) (by omega), sized_cons.2 ⟨ab _ (by omega) (by omega), sized_nil⟩⟩⟩⟩
  have mem : ∀ p ∈ P.val, ∃ f < Cd.t, p = (preOneT W.n (G (f + 1))).val := fun p hp => by
    obtain ⟨f, hf, rfl⟩ := List.mem_iff_getElem.1 hp
    have := p2 f (by omega)
    rw [List.getElem?_eq_getElem hf, show 1 + f = f + 1 by ring] at this
    exact ⟨f, by omega, Option.some.inj this⟩
  set Bl := P.val.map Pre.block with eBl
  have lB : Bl.length = Cd.t := by rw [eBl, List.length_map, p1]
  have Bf : ∀ f (hf : f < Bl.length), Bl[f] = (preOneT W.n (G (f + 1))).val.block := fun f hf => by
    have hf' : f < P.val.length := by omega
    have := p2 f (by omega)
    rw [List.getElem?_eq_getElem hf', show 1 + f = f + 1 by ring] at this
    simp only [eBl, List.getElem_map]; rw [Option.some.inj this]
  -- line 2, as in `lem_sweep`
  have hq := Low.divider_ok (I.file W u) (Cd.cut 0) (Cd.cut Cd.t) μ
  obtain ⟨d1, -⟩ := drops_of (n := W.n) (V := W.n) hμ hq (Low.divider_end _ _ _ le_rfl) (dv := dv) (ω := L W.n ^ a) (fun x x1 x2 => by
      obtain ⟨y1, y2⟩ := hdv x x1 x2; exact ⟨y1.trans (divider_eq (C := Cd) hW hc hμ x1).symm, y2⟩) (by omega) (by
      have := divider_eq (u := u) (C := Cd) hW hc hμ (le_refl I.d)
      refine (show _ = _ from this).le.trans ?_
      unfold dividerAt; rw [min_eq_left h1.le]
      exact (trans_range hW h1.le).2.trans (by omega))
  set E := dropsOfT I.d μ dv with eE
  have entry : E.val.Is I.d μ I.d I.e (fun i => (lowRect W I Cd μ u).q false i ≠ (lowRect W I Cd μ u).q false (i - 1)) (lowF W I Cd μ u 0) :=
    ⟨d1.rises, d1.drops, d1.names, fun i x i1 i2 x1 x2 => (Low.empty_prefix (Z := lowRect W I Cd μ u) false x1).trans (d1.val i x i1 i2 x1 x2)⟩
  have shp : ∀ k ≤ Bl.length, Low.Shaped I.d μ I.d I.e (fun i => (lowRect W I Cd μ u).q false i ≠ (lowRect W I Cd μ u).q false (i - 1)) (lowF W I Cd μ u k) ∧ lowF W I Cd μ u k I.d I.e - lowF W I Cd μ u k I.d I.d ≤ W.n :=
    fun k hk => ⟨low_shaped hW hc hμ (by omega), low_total hW hc hμ hV (by omega)⟩
  have good : ∀ k (hk : k < Bl.length), Bl[k].N ≤ many W.n a ∧ Bl[k].Good (blockI W (Cd.slab I (k + 1)) u (G (k + 1)) (s k)) (blockCand W (Cd.slab I (k + 1)) u (G (k + 1)) (s k)) (transAt W (Cd.slab I (k + 1)) u) I.d I.e (L W.n ^ e) (L W.n ^ (3 * a)) (blockR W (G (k + 1)) (s k)) W.n :=
    fun k hk => by rw [Bf k hk]; exact (hs k (by omega)).symm
  have next : ∀ k < Bl.length, ∀ i j, I.d ≤ i → i ≤ μ → I.d ≤ j → j ≤ I.e → lowF W I Cd μ u (k + 1) i j = High.mx I.d j fun x => lowF W I Cd μ u k i x + transAt W (Cd.slab I (k + 1)) u x j :=
    fun k hk i j i1 i2 j1 j2 => low_next hW hc hμ (by omega) ⟨i1, i2⟩ ⟨j1, j2⟩
  have spread : ∀ k < Bl.length, ∀ i x y, I.d ≤ i → i ≤ μ → I.d ≤ x → x ≤ I.e → I.d ≤ y → y ≤ I.e → lowF W I Cd μ u k i x - lowF W I Cd μ u k i y ≤ W.n :=
    fun k hk i x y _ _ x1 x2 y1 y2 => low_spread hI i ⟨x1, x2⟩ ⟨y1, y2⟩
  have m1 := le_many W.n a
  obtain ⟨f1, f2, -, -⟩ := groupsGood.2 Ver (many W.n a) (L W.n ^ e) (L W.n ^ (3 * a)) W.n I.d μ I.d I.e W.n _ Bl _ _ _ (fun k => lowF W I Cd μ u k) _ E.val
    h1.le (by omega) (by omega) (by omega) good entry shp (low_drops hW hc hμ hV) next spread
  have first : ∀ k ≤ Bl.length, |lowF W I Cd μ u k I.d I.d| ≤ (W.n : ℤ) := fun k hk => by
    have := Low.bounds (lowRect_ok (u := u) hW hc hμ) false (low_bound hW hc hμ hV) (show k ≤ Cd.t by omega) I.d (x := I.d) ⟨le_rfl, by show I.d ≤ I.e; omega⟩
    exact abs_le.2 this
  have ab : ∀ y : ℤ, I.d ≤ y → y ≤ I.e → |y| ≤ (W.n : ℤ) + 2 := fun y h1 h2 => by rw [abs_of_nonneg (by omega)]; omega
  have ends := (⟨⟨ab I.d le_rfl (by omega), ab μ h1.le h2⟩, ab I.d le_rfl (by omega), ab I.e (by omega) le_rfl⟩ : (|I.d| ≤ (W.n : ℤ) + 2 ∧ |μ| ≤ (W.n : ℤ) + 2) ∧ |I.d| ≤ (W.n : ℤ) + 2 ∧ |I.e| ≤ (W.n : ℤ) + 2)
  have row := row_in (H := (W.n : ℤ) + 2) (C := 2 * W.n + 3) (D := 2 * W.n) (G := 2 * W.n) (V := W.n) (X := W.n) (R := 3 * W.n + 2) h1.le (show μ - I.d ≤ (many W.n a : ℕ) by omega) (by omega) (show I.e - I.d ≤ (many W.n a : ℕ) by omega) ends
    (low_drops hW hc hμ hV) (by omega) le_rfl le_rfl le_rfl Bl _ _ _ (fun k => lowF W I Cd μ u k) _ E.val good (fun B hB => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hB
      obtain ⟨f, hf, rfl⟩ := mem p hp
      exact (one f hf).1) entry shp first next spread
  set R := Low.groupsT I.d μ I.d I.e Bl E.val with eR
  rw [eBl] at row
  obtain ⟨k1, k2⟩ := keep_mem P.val R.val.1 row
  have base := Curve.Size.base_of f1 h1.le (by omega)
  have fb := first Bl.length le_rfl
  have bs : |R.val.2.base| ≤ (W.n : ℤ) := by rw [base]; exact fb
  refine ⟨⟨show W.n ≤ M by omega, show Cd.t ≤ M by omega⟩, ⟨?_, fun g hg => ?_⟩, ?_, ?_⟩
  · show (keepT P.val R.val.1).val.toArray.size ≤ M
    rw [List.size_toArray]; omega
  · have hg : g ∈ (keepT P.val R.val.1).val.toArray := hg
    obtain ⟨p, hp, q1, q2, q3⟩ := k2 g (by simpa using hg)
    obtain ⟨f, hf, rfl⟩ := mem p hp
    obtain ⟨-, o2, o3⟩ := one f hf
    exact group_num hM q1 rfl o2 (by rw [q2]; exact o3) q3
  · exact ((Curve.Size.fam_in (R := 3 * W.n + 2) R.val.2 ends (by omega)).sized (by omega) (by omega)).mono (by omega)
  · intro x hx
    have := Curve.Size.cross_in (w := (W.n : ℤ) + 1) f1 ⟨ends.1.1, ends.1.2, ends.2.2⟩ ⟨h1.le, h2⟩ (by omega) (by omega) rfl x hx
    exact ⟨this.1.mono (by omega), this.2.trans (by omega)⟩

/-- A statement about the state that a cold start keeps and each sweep makes true can be added to the invariant. -/
theorem laws_and {b a₀ a a' : ℕ} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → lowKit.St → Prop} (h : LowLaws lowKit b a₀ a a' Inv) : LowLaws lowKit b a₀ a a' fun C W u G T s => Inv C W u G T s ∧ ∀ M, 11 * (W.n + 2) ≤ M → LowNum M s where
  desk C W u G T s i := h.desk C W u G T s i.1
  weak C W u G G' T T' s i F t := ⟨h.weak C W u G G' T T' s i.1 F t, i.2⟩
  cold C W u G T s f j τ i hW hn hG ht f1 f2 e o fr := by
    obtain ⟨x, y⟩ := h.cold C W u G T s f j τ i.1 hW hn hG ht f1 f2 e o fr
    exact ⟨⟨x, fun M hM => by obtain ⟨n1, n2, n3, n4⟩ := i.2 M hM; exact ⟨n1, n2, n3, n4⟩⟩, y⟩
  sweep W I Cd μ u V dv G hW hn ht hC h1 h2 hA hu hG hdv hV := by
    obtain ⟨x, y⟩ := h.sweep W I Cd μ u V dv G hW hn ht hC h1 h2 hA hu hG hdv hV
    exact ⟨⟨x, fun M hM => sweep_num hW ht hC.place.1 hC.cuts h1 h2 hG hdv hM⟩, y⟩

/-- **The numbers in the desk of a low calculation are polynomial.** -/
theorem lowKit_sized : lowKit.Sized LowNum := fun b => by
  obtain ⟨a₀, h⟩ := low_laws lowKit lowKit_ok b
  refine ⟨a₀, 5, fun a => ?_⟩
  obtain ⟨a', l, Inv, i⟩ := h a
  refine ⟨a', l, _, laws_and i, fun C W u G T s M _ q hM => q.2 M (le_trans ?_ hM)⟩
  have h1 : (W.n + 2) ^ 5 ≤ (W.n + u + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 2 ^ 4 ≤ (W.n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h3 : (W.n + 2) ^ 5 = (W.n + 2) ^ 4 * (W.n + 2) := by ring
  have h4 := Nat.mul_le_mul_right (W.n + 2) h2
  omega

end RangeLIS.Short
