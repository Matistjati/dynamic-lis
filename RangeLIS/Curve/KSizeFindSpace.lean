import RangeLIS.Curve.USFacts
import RangeLIS.Curve.KSizeFindSt

/-!
# The size of the stored numbers, searches 12: all numbers of `St`, and the room of a true state

**Paper:** `sec:formal`, "The size of the numbers".

* `stN`: the visible numbers of the searches of one generation; `st_sized`: they are at most `T + 4 H + 6 Z + 2 G t + t + n + b₀ + 3`.
* `space_of`: a true state has `Space`, if the names of the family and **the pivots of its high cells** are at most `H`.  The pivots belong to the cells, not to the searches: they are a hypothesis here.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Quest

/-! ### All numbers -/

def itemN : Quest.Item → List ℤ
  | .high cs => cs.toList.flatMap cellN
  | .kin Ks v => (v : ℤ) :: Ks.toList.flatMap birthN
  | .flat c => flatN c

/-- **The visible numbers of the searches of one generation.**  Not here: functions (`Birth.pick`, `Birth.base`, `FlatVer.pick`, `FlatVer.a`). -/
def stN (s : St) : List ℤ := (s.π : ℤ) :: (s.o : ℤ) :: s.a.toList.flatMap itemN

section
variable {B : Lab} {g : Gen} {P : DynLIS.CubeOuter.Price} {T H Z G : ℤ} {t b₀ U a b π : ℕ} {real : Bool} {s : St} {i : Quest.Item} {C : Term}

theorem birth_sized {K : Birth} (h : BirthIn H H (6 * Z + H) K) {n κ : ℕ} {O : Origin} (g : K.Good O n κ) (hx : |K.X.x₀| ≤ H ∧ |K.X.x₁| ≤ H) : Sized (H + n + 3) (birthN K) := by
  have d := g.slab.depth; have l := lg_small n
  have H0 := h.slab.pos.1
  have le : ∀ {x : ℤ}, |x| ≤ H → |x| ≤ H + n + 3 := fun q => q.trans (by omega)
  simp only [birthN, sized_cons]
  refine ⟨le h.slab.names.1, le h.slab.names.2, le hx.1, le hx.2, le h.piv.1, le h.piv.2, ?_, le h.ends.2.1, le h.ends.2.2, sized_nil⟩
  rw [abs_of_nonneg (by positivity)]; omega

/-- **All visible numbers of one term.** -/
theorem item_sized (hB : B.Ok g P) (hS : Space T H Z G t b₀ U B g) (hZ : 0 ≤ Z) (hC : C ∈ g.terms) (hb : b ≤ t) (h : B.ItemIs real π a b C i) (hi : ItemIn T H Z G t b₀ b i) : Sized (T + 4 * H + 6 * Z + 2 * (G * t) + t + B.W.n + b₀ + 3) (itemN i) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans hS.names.1
  have T0 : 0 ≤ T := by have := hS.log; omega
  have Gb : 0 ≤ G * b := mul_nonneg hS.tags (Int.natCast_nonneg _)
  have Gt : G * b ≤ G * t := mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hS.tags
  have bx := (hS.box C hC).1
  unfold Lab.ItemIs at h
  cases hh : B.hi C <;> cases real <;> simp only [hh, if_true, if_false, Bool.false_eq_true] at h
  · obtain ⟨c, d, rfl, -⟩ := h
    obtain ⟨X, h1, h2, h3, h4⟩ := hi
    exact (h4.sized h1 h2 T0 hb).mono (by omega)
  · obtain ⟨c, d, rfl, -⟩ := h
    obtain ⟨X, h1, h2, h3, h4⟩ := hi
    exact (h4.sized h1 h2 T0 hb).mono (by omega)
  · obtain ⟨Ks, rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := hi
    obtain ⟨-, f2, -⟩ := hB.high C hC hh
    refine sized_cons.2 ⟨by rw [abs_of_nonneg (by positivity)]; omega, sized_flat.2 fun K hK => ?_⟩
    obtain ⟨γ, hγ⟩ := List.getElem?_of_mem hK
    rw [Array.getElem?_toList] at hγ
    obtain ⟨⟨d, x1⟩, -, O, g', -⟩ := h.2 γ K hγ
    exact (birth_sized (h1 γ K hγ) g' (by rw [x1]; show |(B.tale C).z.r₁| ≤ H ∧ |(B.tale C).z.r₂| ≤ H; rw [f2]; exact bx)).mono (by omega)
  · obtain ⟨cs, rfl, h⟩ := h
    obtain ⟨-, f2, -⟩ := hB.high C hC hh
    refine sized_flat.2 fun c hc => ?_
    obtain ⟨γ, hγ⟩ := List.getElem?_of_mem hc
    rw [Array.getElem?_toList] at hγ
    obtain ⟨d, hd⟩ := h.2 γ c hγ
    obtain ⟨O, g', -⟩ := hd.good
    exact (CellIn.sized (hi γ c hγ) g'.slab (by rw [hd.axes.1]; show |(B.tale C).z.r₁| ≤ H ∧ |(B.tale C).z.r₂| ≤ H; rw [f2]; exact bx) T0 (by omega) Gb hb).mono (by omega)

/-- **All visible numbers of one generation**; `o`: the name of its first term. -/
theorem st_sized (hB : B.Ok g P) (hS : Space T H Z G t b₀ U B g) (hZ : 0 ≤ Z) (hb : b ≤ t) (h : B.StIs g real a b s) (hi : StIn T H Z G t b₀ b s) : Sized (T + 4 * H + 6 * Z + 2 * (G * t) + t + B.W.n + b₀ + 3 + headOf g) (stN s) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans hS.names.1
  have T0 : 0 ≤ T := by have := hS.log; omega
  have Gt : 0 ≤ G * t := mul_nonneg hS.tags (Int.natCast_nonneg _)
  have fam := hi.fam
  refine sized_cons.2 ⟨by rw [abs_of_nonneg (by positivity)]; omega, sized_cons.2 ⟨by rw [h.o, abs_of_nonneg (by positivity)]; omega, sized_flat.2 fun it hit => ?_⟩⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hit
  rw [Array.getElem?_toList] at hj
  have lt : j < g.terms.length := by rw [← h.size]; exact (Array.getElem?_eq_some_iff.1 hj).1
  have hC := List.getElem?_eq_getElem lt
  obtain ⟨it', e1, e2⟩ := h.item j _ hC
  obtain rfl := Option.some.inj (hj.symm.trans e1)
  exact (item_sized hB hS hZ (List.mem_of_getElem? hC) hb e2 (hi.item j _ hj)).mono (by omega)

end

/-! ### The room of a true state -/

variable {Φ : Step} {Ψ : Sense Φ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (Φ.make N A A')} {B κ₀ K : ℕ} {P : DynLIS.CubeOuter.Price} {k D s : ℕ} {g : Gen} {T H Y G : ℤ} {t b₀ U : ℕ}

/-- **The numbers fit together.** -/
structure NumsOk (T H Y G : ℤ) (t U : ℕ) (W : Ind.Truth) (r : Script (Φ.make N A A')) (B D : ℕ) : Prop where
  names : |r.φ.n₀| ≤ H ∧ |r.φ.n₁| ≤ H
  place : |r.I.d| + 1 ≤ H ∧ |r.I.e| + 1 ≤ H
  one : 1 ≤ Y
  wts : 2 * (W.n : ℤ) + (8 * W.n + 8) * W.n ≤ Y
  legs : (W.n : ℤ) + 2 * (4 * W.n + 4) * H ≤ Y
  lines : 2 * H + 3 ≤ T
  log : (2 * W.n ^ B + 2 : ℕ) + 3 ≤ T
  adopt : 50 * Y * (4 * W.es.length + 1) ≤ G
  feed : 50 * Y * (3 * U + 1) ≤ G
  keys : 2 * D + 1 ≤ t

/-- The pivots of the high cells of a generation. -/
def PivOk (H : ℤ) (T : TermKit) (g : Gen) : Prop := ∀ C ∈ g.terms, T.high C = true → ∀ l ∈ T.stand C, |l.p₀| ≤ H ∧ |l.p₁| ≤ H ∧ |l.p₁ + 1| ≤ H

/-- **A true state has the room.** -/
theorem space_of (h : Body Ψ N K Z Z' W r) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) (hN : NumsOk T H Y G t U W r B D) (hp : PivOk H (r.kit W k) g) : Space T H Y G t b₀ U (labOf Ψ Z Z' W r B κ₀ K P k D g) g := by
  have F := h.frame
  have G' := F.good
  obtain ⟨-, a3, a4, -⟩ := life_ends (I := r.I) (W := W) G' hk.le.2.1 hs hg
  obtain ⟨-, -, x1, -⟩ := F.slopes k D hk
  have gd : (Ψ.m N Z Z' W r).G.d = r.I.d ∧ (Ψ.m N Z Z' W r).G.e = r.I.e := F.shows.ends
  have ends := hN.place
  have near : ∀ y, r.I.d ≤ y → y ≤ r.I.e → |y| ≤ H ∧ |y + 1| ≤ H := fun y y1 y2 => by have a1 := neg_abs_le r.I.d; have a2 := le_abs_self r.I.e; rw [abs_le, abs_le]; omega
  have Y0 : 0 ≤ 50 * Y := by have := hN.one; omega
  have G0 : 0 ≤ G := (mul_nonneg Y0 (by positivity)).trans hN.adopt
  have box : ∀ C ∈ g.terms, C.dom.Proper ∧ r.I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ r.I.e := fun C hC => by
    obtain ⟨b1, -, b2, b3⟩ := in_group G' hg hC
    rw [gd.1] at b2; rw [gd.2] at b3
    exact ⟨b1, b2, b3⟩
  have lim : ∀ C ∈ g.terms, (|C.dom.r₁| ≤ H ∧ |C.dom.r₂| ≤ H) ∧ |C.dom.c₁| ≤ H ∧ |C.dom.c₂| ≤ H ∧ |C.dom.c₂ + 1| ≤ H := fun C hC => by
    obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, b5, b6⟩ := box C hC
    exact ⟨⟨(near _ (by omega) (by omega)).1, (near _ (by omega) (by omega)).1⟩, (near _ (by omega) (by omega)).1, near _ (by omega) (by omega)⟩
  refine ⟨fun C hC hh => ?_, hN.names, lim, hN.log, G0, hN.adopt, hN.feed, ?_⟩
  · have hh : (r.kit W k).high C = true := hh
    have H' := h.term hk hs hg hC
    rw [hh, if_pos rfl] at H'
    obtain ⟨mk, -, -, geo⟩ := H'.geo
    obtain ⟨l1, l2⟩ := lim C hC
    obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, b5, b6⟩ := box C hC
    refine ⟨⟨hN.names, l1, ⟨l2.1, l2.2.1⟩, fun γ hγ => ?_, fun γ hγ p p1 p2 => ?_⟩, hN.one, ?_, ?_, ?_, hN.wts, hN.lines, hN.log, G0⟩
    · obtain ⟨l, hl⟩ : ∃ l, ((r.kit W k).stand C)[γ]? = some l := ⟨_, List.getElem?_eq_getElem hγ⟩
      show |onLay _ C γ 0 StandLayer.p₀| ≤ H ∧ |onLay _ C γ 0 StandLayer.p₁| ≤ H ∧ |onLay _ C γ 0 StandLayer.p₁ + 1| ≤ H
      rw [onLay_eq hl, onLay_eq hl]
      exact hp C hC hh l (List.mem_of_getElem? hl)
    · obtain ⟨l, hl⟩ : ∃ l, ((r.kit W k).stand C)[γ]? = some l := ⟨_, List.getElem?_eq_getElem hγ⟩
      change onLay _ C γ 0 StandLayer.p₀ ≤ p at p1
      change p ≤ onLay _ C γ 0 StandLayer.p₁ at p2
      rw [onLay_eq hl] at p1 p2
      obtain ⟨m1, -, -, m4⟩ := (geo γ l hl).2.1 p p1 p2
      show |((r.kit W k).mark C γ p).val.2| ≤ H
      rw [m1]
      have m5 : C.dom.r₁ < (mk γ p).2 := m4.1
      have m6 : (mk γ p).2 ≤ C.dom.c₂ := m4.2
      exact (near _ (by omega) (by omega)).1
    · show 0 ≤ (r.kit W k).ext; rw [x1]; positivity
    · show (W.n : ℤ) + 2 * (r.kit W k).ext * H ≤ Y; rw [x1]; exact hN.legs
    · show (0 : ℤ) ≤ 8 * W.n + 8; positivity
  · have := hN.keys
    show 2 * r.I.until_ W _ g D + 1 ≤ t
    omega

end RangeLIS.Curve.Size
