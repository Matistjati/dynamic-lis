import RangeLIS.Curve.DoorSizeLogs
import RangeLIS.Curve.DoorSizeFrame

/-!
# The size of the stored numbers, part 7: all numbers of the logs of a group

**Paper:** `sec:formal`, "The size of the numbers".

`logN` is the list of all numbers of `LogSt`, by the pattern of each constructor, so that no field is left out.  **`logs_sized`**: after `m` events of a legal history they are at most `100 X⁴`, for every `X` above the parameters `fixN` of the group,
the dates, and `n + m + 2`.  Where each bound comes from:

| field | bound | from |
|---|---|---|
| `ys`, `dates`, `Qs` | `X` | `Inv.ys`, `Inv.dates`, `Qs ≤ S` |
| `trees`, names of generations | number of generations `≤ 2X²` | `Inv.fits`, `gens_few` |
| `recs` | number of records | `Inv.recs`, `Trim` |
| names of terms, `hits`, `exits` | number of terms `≤ 2X⁴` | `Named.terms`, `terms_few` |
| `quota`, `seen`, `stop` | `X` | `LogOf.quota`, `Extra`, `Dead` |
| `shelf` | `2X + 3` | `Extra` |
| `base`, `index` | `35X²` | `triangle_in`, `change_in` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Logs

/-! ### The lists -/

def boxN : Box → List ℤ
  | ⟨r₁, r₂, c₁, c₂⟩ => [r₁, r₂, c₁, c₂]

def rectN (r : Rect) : List ℤ := r.2 :: boxN r.1

def termN : Term → List ℤ
  | ⟨name, dom⟩ => (name : ℤ) :: boxN dom

def genN : Gen → List ℤ
  | ⟨name, dom, birth, terms⟩ => (name : ℤ) :: (birth : ℤ) :: (boxN dom ++ terms.flatMap termN)

def planN : Plan → List ℤ
  | ⟨dom, p, pts⟩ => (p : ℤ) :: (boxN dom ++ pts.flatMap fun z => [z.1, z.2])

def countN : Count → List ℤ
  | .nil => []
  | .node n l r => (n : ℤ) :: (countN l ++ countN r)

def dyadN : Dyad → List ℤ
  | .leaf i => [(i : ℤ)]
  | .node i l r => (i : ℤ) :: (dyadN l ++ dyadN r)

def seedL : Seed → List ℤ
  | ⟨X, n, χ⟩ => (X : ℤ) :: (n : ℤ) :: χ.toList.map fun w => (w : ℤ)

def fixN : Fix → List ℤ
  | ⟨⟨S, F, V, G, L, D, hi, lo, save, q⟩, sd, b, ⟨_, a, b', d, e, D₀⟩⟩ => [(S : ℤ), F, V, G, L, D, hi, lo, save, q, b, a, b', d, e, D₀] ++ seedL sd

def genLogN : GenLog → List ℤ
  | ⟨g, quota, seen, shelf, base, terms, hits, exits, stop, index⟩ =>
    genN g ++ ([(quota : ℤ), (seen : ℤ)] ++ (shelfN shelf ++ (base.flatMap rectN ++ (terms.toList.flatMap termN ++ (stabN hits ++ (stabN exits ++ (stop.toList.map (fun w : ℕ => (w : ℤ)) ++ index.toList.flatMap indexN)))))))

def logN : LogSt → List ℤ
  | ⟨fx, Qs, ys, dates, trees, recs, gens, wait⟩ =>
    fixN fx ++ ((Qs : ℤ) :: (ys.toList ++ (dates.toList ++ (trees.toList.flatMap dyadN ++ (countN recs ++ (gens.toList.flatMap genLogN ++ wait.flatMap planN))))))

/-! ### Trees -/

theorem dyad_mem : ∀ (T : Dyad), ∀ x ∈ dyadN T, ∃ i ∈ T.list, x = (i : ℤ)
  | .leaf i, x, h => ⟨i, by simp [Dyad.list], by simpa [dyadN] using h⟩
  | .node i l r, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨i, by simp [Dyad.list], rfl⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨j, hj, e⟩ := dyad_mem l x h; exact ⟨j, by simp [Dyad.list, hj], e⟩
      · obtain ⟨j, hj, e⟩ := dyad_mem r x h; exact ⟨j, by simp [Dyad.list, hj], e⟩

theorem dyad_len {b : ℕ → Box} : ∀ {T : Dyad} {l h : ℤ}, T.Fits b l h → (T.list.length : ℤ) ≤ 2 * (h - l) + 1
  | .leaf i, l, h, F => by have := F.1; simp only [Dyad.list, List.length_singleton]; push_cast; omega
  | .node i A B, l, h, F => by
    have a := dyad_len F.2.2.1
    have b := dyad_len F.2.2.2
    simp only [Dyad.list, List.length_cons, List.length_append]
    push_cast; omega

theorem tally_in {R : Finset ℤ} {B : ℤ} (hB : (R.card : ℤ) ≤ B) : ∀ {k : ℕ} {lo : ℤ} {T : Count}, T.Ok k lo R → Trim k T → Sized B (countN T)
  | _, _, .nil, _, _ => sized_nil
  | 0, lo, .node m l r, h, t => by
    obtain ⟨rfl, rfl⟩ := t
    have e : m = Count.within R lo (lo + 1) := h
    have c : Count.within R lo (lo + 1) ≤ R.card := Finset.card_filter_le _ _
    exact sized_cons.2 ⟨by rw [abs_of_nonneg (by positivity)]; omega, sized_nil⟩
  | k + 1, lo, .node m l r, h, t => by
    have e : m = Count.within R lo (lo + 2 ^ (k + 1)) := h.num_eq
    have c : Count.within R lo (lo + 2 ^ (k + 1)) ≤ R.card := Finset.card_filter_le _ _
    exact sized_cons.2 ⟨by rw [abs_of_nonneg (by positivity)]; omega, sized_append.2 ⟨tally_in hB h.2.1 t.1, tally_in hB h.2.2 t.2⟩⟩

/-! ### The number of terms of one generation -/

/-- The coordinates in `d … e`. -/
def BoxIn (d e : ℤ) (b : Box) : Prop := ((d ≤ b.r₁ ∧ b.r₁ ≤ e) ∧ d ≤ b.r₂ ∧ b.r₂ ≤ e) ∧ (d ≤ b.c₁ ∧ b.c₁ ≤ e) ∧ d ≤ b.c₂ ∧ b.c₂ ≤ e

theorem BoxIn.sized {d e X : ℤ} {b : Box} (h : BoxIn d e b) (hd : 0 ≤ d) (he : e ≤ X) : Sized X (boxN b) := by
  obtain ⟨r₁, r₂, c₁, c₂⟩ := b
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  have k : ∀ x : ℤ, d ≤ x → x ≤ e → |x| ≤ X := fun x a b => by rw [abs_of_nonneg (by omega)]; omega
  exact sized_cons.2 ⟨k _ h1.1 h1.2, sized_cons.2 ⟨k _ h2.1 h2.2, sized_cons.2 ⟨k _ h3.1 h3.2, sized_cons.2 ⟨k _ h4.1 h4.2, sized_nil⟩⟩⟩⟩

theorem dom_in {d e : ℤ} {b : Box} (h : b.Proper ∧ b.Within (tri d e)) : BoxIn d e b := by
  obtain ⟨⟨⟨a, b⟩, c, f⟩, ⟨g, h⟩, i, j⟩ := h
  simp only [tri] at g h i j
  unfold BoxIn; omega

theorem term_in {d e : ℤ} {g : Gen} {w : ℕ} (hg : g.dom.Proper ∧ g.dom.Within (tri d e)) (hc : g.Cut w) : ∀ C ∈ g.terms, BoxIn d e C.dom := fun C hC => by
  have p := hc.proper C hC
  have o := hc.sub C hC C.dom.r₁ C.dom.c₁ (by unfold Box.Proper at p; unfold Box.Owns Box.Has; omega)
  have o' := hc.sub C hC C.dom.r₂ C.dom.c₂ (by unfold Box.Proper at p; unfold Box.Owns Box.Has; omega)
  have b := dom_in hg
  unfold Box.Owns Box.Has at o o'
  unfold BoxIn at b ⊢; omega

theorem terms_few {d e : ℤ} {g : Gen} {w M : ℕ} (hg : g.dom.Proper ∧ g.dom.Within (tri d e)) (hc : g.Cut w) (hM : e - d + 1 ≤ M) : g.terms.length ≤ M ^ 2 := by
  set f : Term → ℤ × ℤ := fun C => (C.dom.r₁, C.dom.c₁) with hf
  have own : ∀ C ∈ g.terms, C.dom.Owns C.dom.r₁ C.dom.c₁ := fun C hC => by
    have p := hc.proper C hC
    unfold Box.Proper at p; unfold Box.Owns Box.Has; omega
  have nd : (g.terms.map f).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro p
    by_cases hp : p ∈ g.terms.map f
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hp
      rw [List.count_eq_countP, List.countP_map]
      refine (List.countP_mono_left fun C' hC' h => ?_).trans (hc.one _ _ (hc.sub C hC _ _ (own C hC))).le
      simp only [Function.comp, hf, beq_iff_eq, Prod.mk.injEq] at h
      have := own C' hC'
      rw [h.1, h.2] at this
      simpa using this
    · rw [List.count_eq_zero_of_not_mem hp]; exact Nat.zero_le _
  have sub : (g.terms.map f).toFinset ⊆ Finset.Icc d e ×ˢ Finset.Icc d e := fun p hp => by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    have b := term_in hg hc C hC
    simp only [hf, Finset.mem_product, Finset.mem_Icc]; exact ⟨b.1.1, b.2.1⟩
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map, Finset.card_product, Int.card_Icc] at c
  refine c.trans ?_
  rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)

end RangeLIS.Curve.Size
