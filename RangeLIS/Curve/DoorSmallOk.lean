import RangeLIS.Curve.DoorPrice
import RangeLIS.Curve.DoorBoxes
import RangeLIS.Curve.EQuick

/-!
# The small tool keeps its contract

**Paper:** `lem:query`, `lem:assignments`.

* **`small_ok`**: `SmallOk` for `smallTool K` (B4, B5, (24), T1, E2's tables), if the programs of paper 2 are right (`Quick`).
* **`small_ok_text`**: for the programs of paper 2 themselves (`quick_text`).

| clause | from |
|---|---|
| the life | `told`, `host_of`, `life_is` |
| `Gen.Cut` | `small_cut` |
| terms at one node | `node_ok` |
| `HighTerm` | `high_term` |
| `FlatTerm`, `Renews` | `flat_clause` |
| two dates | `same_two` |
| (24) | `small_weight` |
| costs | `life_is`, `Site.whole`; the closing with `Living.grown` and the quota `M Q_s ≤ S` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.Curve.Few (Right right_good)
open RangeLIS.PaperText.Below (bits)
open Ind.Comp (SmallOk dueT)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price}

/-- The cost of a life before its closing is what is due. -/
theorem due_le {K' S m p c b w : ℕ} (hS : 1 ≤ S) (hm : m ≤ p) (hb : b ≤ K') (hw : w ≤ K') : b * (m + 1) + w * S * c ≤ K' * (S + p) + K' * S * c :=
  Nat.add_le_add (Nat.mul_le_mul hb (by omega)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw))

/-- "`M Q_s ≤ S`" -/
theorem quota_le {c M S : ℕ} (hS : 1 ≤ S) (hM : 2 ≤ M) (h : c * M ≤ S) : c + 1 ≤ S := by
  have : c * 2 ≤ c * M := Nat.mul_le_mul_left c hM
  omega

theorem small_ok (hK : Quick K V PL PS) (B : ℕ) : SmallOk B (smallTool K) := by
  obtain ⟨R, hR⟩ := right_good hK
  obtain ⟨b1, H1⟩ := told B
  obtain ⟨b2, H2⟩ := slight_big (Slight.whole PL PS R) B
  obtain ⟨b3, H3⟩ := node_ok hK B
  refine ⟨max b1 (max b2 b3), fun p st κ₀ κ K' W I M g P D v shut hB hW hn L hs hd htri h0 => ?_⟩
  have t := H1 p st κ₀ κ K' W I M g P D v shut (big_mono hB (le_max_left _ _)) hW hn L hs hd
  have H := host_of hW L hs htri t
  have nodes := H3 p st κ₀ κ K' W I M g P D v shut (big_mono hB ((le_max_right _ _).trans (le_max_right _ _))) hW hn L hs hd
  have hG := t.given
  have Q := all_cheap (H2 p st κ₀ κ K' W (siteAt P) (big_mono hB ((le_max_left _ _).trans (le_max_right _ _))) hW hn hG.site t.size.2.1 t.size.2.2.1 t.size.2.2.2)
  have hS := t.size.1
  have S1 : 1 ≤ st.N.S := hS ▸ hG.site.spot.scale.1
  have len : (listOf W (spot I P) P.D).length ≤ P.p := by rw [t.start]; exact L.list.2.2
  -- the life at every date
  have life := fun u (h1 : P.D ≤ u) (h2 : u ≤ v) => by
    have := life_is (i := u - P.D) (W := W) (I := I) (p := P) hK hR hG (fun _ _ _ => rfl) rfl t.start (by omega)
    rw [show P.D + (u - P.D) = u by omega] at this
    exact this
  have hv := L.dates.1.2
  have ev : P.D + (v - P.D) = v := by omega
  have now := life v hv le_rfl
  have done : DoneIs ((parts PL PS).PF.unit (siteAt P).n 0) (siteAt P) (listOf W (spot I P)) (actOn W (spot I P)) P.D v shut (Few.quadAt K (siteAt P) P.D (listOf W (spot I P) P.D) (actOn W (spot I P)) (v - P.D)) ((smallTool K).at W I P v shut).val.2 := by
    cases shut
    · exact now.1.1
    · exact now.2.1
  obtain ⟨-, boxes, -⟩ := st_start hK hG (p := P) rfl t.start rfl
  have build : ((smallTool K).build P).val.2.map Prod.fst = (terms (siteAt P) (listOf W (spot I P) P.D)).map fun e => boxOf e.term := boxes
  refine ⟨fun hterms => ⟨?_, nodes, fun i C c hC hc => ?_⟩, ?_, ?_, ?_, fun _ => ?_⟩
  · refine small_cut hG ?_ (hterms.trans build) Q.fan
    rw [hd, htri, siteAt_eq L.fix]
  · -- the term number `i`
    have eq := hterms.trans build
    have a : ((terms (siteAt P) (listOf W (spot I P) P.D)).map fun e => boxOf e.term)[i]? = some C.dom := by rw [← eq, List.getElem?_map, hC]; rfl
    rw [List.getElem?_map, Option.map_eq_some_iff] at a
    obtain ⟨e, he, hbox⟩ := a
    have id := id_at hG he
    have m := List.mem_of_getElem? he
    obtain ⟨x, x1, x2, x3⟩ := done.each e m
    rw [id] at x1
    have cx : x = c := Option.some.inj (x1.symm.trans hc)
    subst cx
    have z := h0 C (List.mem_of_getElem? hC)
    refine ⟨?_, fun u h1 h2 => ?_⟩
    · cases x with
      | inl x =>
        obtain ⟨k, date, ver, n⟩ := high_now hK hG ev (L.dates.2.1.trans L.dates.2.2) m x2
        exact high_term hK H n hbox.symm (fun h => x3 h x rfl) hS z Q.high
      | inr f =>
        obtain ⟨-, f2, f3⟩ := flat_clause hK H ev m x2 hbox.symm z hS Q.flat
        exact ⟨f2, f3⟩
    · obtain ⟨y, y1, y2, -⟩ := (life u h1 h2).1.1.each e m
      rw [id] at y1
      have eu : P.D + (u - P.D) = u := by omega
      have r := same_two (i := u - P.D) (j := v - P.D) (E := W.es.length) hK hG (by omega) ev.le m (by rw [eu]; exact y2) (by rw [ev]; exact x2) (by rw [ev]; exact L.dates.2.1.trans L.dates.2.2) W.n (bits W.n) C
      rw [eu] at r
      exact ⟨y, y1, r⟩
  · refine done.len.trans ?_
    rw [← List.length_map (f := fun e : Item => boxOf e.term), ← build, List.length_map]
  · have w := small_weight (i := v - P.D) hK hG ev.le done.len (fun e he => by rw [ev]; obtain ⟨x, x1, x2, -⟩ := done.each e he; exact ⟨x, x1, x2⟩) W.n (bits W.n) ⟨0, P.dom⟩
    rw [hS] at w
    exact w.trans (Nat.mul_le_mul Q.mass (Nat.add_le_add_left len _))
  · refine now.1.2.trans ?_
    unfold lifeCost dueT
    rw [hS]
    exact due_le S1 len Q.bear Q.move
  · refine now.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul Q.closing ?_) _)
    have q := L.quota
    rw [if_pos hs] at q
    have m2 : 2 ≤ Sample.bins W.n := by
      have : 1 ≤ bits W.n ^ 6 := Nat.one_le_pow _ _ (by have := seven_bits W.n; omega)
      unfold Sample.bins; omega
    have c := quota_le S1 m2 q.2
    exact le_trans (le_of_eq ((Nat.add_assoc _ _ _).trans (Nat.add_comm _ _))) (Nat.add_le_add c (len.trans L.grown))

/-- **The contract of the small tool with the programs of paper 2**, without a hypothesis. -/
theorem small_ok_text (B : ℕ) : SmallOk B (smallTool PaperText.Below.innerT) :=
  let ⟨_, _, _, h⟩ := quick_text
  small_ok h B

end RangeLIS.Curve.Little
