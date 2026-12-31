import RangeLIS.Short.LeafCmds
import RangeLIS.Short.ClaimsGroupDefs
import RangeLIS.Curve.BGiven

/-!
# Leaf units, part 13: the numbers of a leaf unit are those of a small triangle

**Paper (short proof):** `lem:small`, `sec:sizes` (eq:sizes, "`u = ⌊S/M⌋`").

**`sit_of`**: for each right life of a leaf unit the numbers `siteOf` satisfy the claims of the small triangles of the library.  A strip of one height has at most one point.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (Ev bits)

variable {W : Truth} {r : Life} {E : Env}

/-- The lives of a leaf unit. -/
structure Alive (W : Truth) (E : Env) (r : Life) : Prop where
  ok : r.Ok W E
  src : r.G.src = []
  small : r.G.Z.length ≤ r.G.N.S ^ 2 ∨ r.G.I.e ≤ r.G.I.d + 1
  x : r.G.x = 1
  quota : r.Quota W

/-- What the numbers of the site are. -/
theorem site_nums (h : Alive W E r) : (siteOf r.G).n = 12 * W.n + W.Q ∧ (siteOf r.G).S = r.G.N.S ∧ (siteOf r.G).M = Sample.bins W.n ∧ (siteOf r.G).ws = List.ofFn W.χ ∧ (siteOf r.G).L = Om W.n ∧ (siteOf r.G).η = bits W.n ^ 3 := by
  have e := h.ok.right.seed
  unfold siteOf
  rw [e]
  simp only [Truth.seed, Array.toList_ofFn, Array.size_ofFn, and_self]

theorem one_height (hW : W.Ok E.b) {I : Place} (h : I.e ≤ I.d + 1) (D : ℕ) : (listOf W I D).length ≤ 1 := by
  by_contra n
  have n0 : 0 < (listOf W I D).length := by omega
  have n1 : 1 < (listOf W I D).length := by omega
  have so := List.pairwise_iff_getElem.1 (listOf_nodup W I D) 0 1 n0 n1 (by omega)
  have a := (mem_listOf.1 (List.getElem_mem n0))
  have b := (mem_listOf.1 (List.getElem_mem n1))
  have m0 := pop_each hW I D _ (PaperText.Below.mem_pl.1 (List.getElem_mem n0)) _ (PaperText.Below.mem_pl.1 (List.getElem_mem n1)) (.inr (by omega))
  exact so m0

/-- **The small triangle.** -/
theorem sit_of (h : Alive W E r) : Sit E.b W r.G.I (siteOf r.G) r.G.I.D₀ r.now ∧ r.G.Z = listOf W r.G.I r.G.I.D₀ := by
  have hW := h.ok.truth
  have hr := h.ok.right
  have J := hr.place
  have hZ : r.G.Z = listOf W r.G.I r.G.I.D₀ := hr.list.trans (pts_list hW _ _)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := site_nums h
  have sz := h.ok.nums.2
  rw [← h.ok.size] at sz
  have b7 := seven_bits W.n
  have M1 : 1 ≤ Sample.bins W.n := by unfold Sample.bins; have := Nat.one_le_pow 6 (bits W.n) (by omega); omega
  have M2 : 2 ≤ Sample.bins W.n := by unfold Sample.bins; have := Nat.one_le_pow 6 (bits W.n) (by omega); omega
  have g2 : 256 ≤ r.G.N.g ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left sz.g16 2)
  have big : 256 * Sample.bins W.n ≤ r.G.N.S := le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ g2) sz.bins
  have Sn : r.G.N.S ≤ W.n := le_trans (Nat.le_self_pow (by decide) _) sz.root
  have SO : SiteOf (siteOf r.G) W r.G.I := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by rw [n1]; have := hW.pos.2; omega⟩
  have m4 : 0 < W.Q := by rw [hW.layers]; unfold Sample.draws; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have sl := J.slab
  have la := J.labels
  have good : (siteOf r.G).Good := by
    refine ⟨⟨by rw [n3]; exact M2, by rw [n3, n2]; omega, by rw [n2, n1]; omega⟩, ⟨sl.2.1, ?_⟩, ⟨la.1, la.2.1, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨rfl, rfl⟩⟩
    · rw [n1]; change r.G.I.b - r.G.I.a ≤ _; have := hW.pos.2; push_cast; omega
    · rw [n1]; change r.G.I.e ≤ _; push_cast; omega
    · rw [n5]; change 4 * r.G.I.e + 4 ≤ _; have := la.2.2; unfold Om; nlinarith [Int.natCast_nonneg W.n]
    · rw [n4, List.length_ofFn]; exact m4
    · rw [n4, List.length_ofFn, n1]; omega
    · rw [n6]; exact le_trans (by norm_num) (Nat.pow_le_pow_left b7 3)
  have few : Curve.evs (evAll (actOn W r.G.I)) r.G.I.D₀ r.now ≤ (siteOf r.G).quota := by
    rw [evs_own hW hr.span.1]
    have := h.quota
    unfold Life.Quota lifetime at this
    rw [h.x, Nat.mul_one] at this
    unfold Site.quota; rw [n2, n3]; exact this
  have small : (listOf W r.G.I r.G.I.D₀).length ≤ (siteOf r.G).S ^ 2 + (siteOf r.G).quota := by
    rw [n2]
    rcases h.small with c | c
    · rw [← hZ]; exact c.trans (Nat.le_add_right _ _)
    · refine (one_height hW c _).trans ((Nat.one_le_pow _ _ (by omega)).trans (Nat.le_add_right _ _))
  exact ⟨⟨hW, SO, sl.2.1, n5, ⟨good, story_of hW J SO hr.span.1, ⟨small, few⟩, dense_of hW SO J good n3 n6 n4 hr.span.1 hr.span.2 few⟩⟩, hZ⟩

end RangeLIS.Short.Leaf
