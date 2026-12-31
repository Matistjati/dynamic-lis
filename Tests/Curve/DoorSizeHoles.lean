import RangeLIS.Curve.DoorSizeFull

/-!
# The size of the stored numbers: do the predicates see the numbers? (a test)

**Paper:** `sec:formal`, "The size of the numbers".

For **any** state in which the named field is `10^100`, the predicate of the theorem fails with the bound `10^50`.

| field | predicate | test |
|---|---|---|
| `credit` of the frame | `FrameIn` | `credit` |
| the block size `s` of the file | `FrameIn` | `file` |
| the clock of a group | `GroupAll` | `clock` |
| the name of the first term of a generation | `GroupAll` | `first` |
| the date of the family | `GroupAll` | `fam` |
| in a small triangle: the number of versions in the log of a selector | `GroupAll` | `versions` |
| in a small triangle: a value of the static scores of the birth | `GroupAll` | `score` |
| in a small term: the depth of a solver of the closing | `GroupAll` | `depth` |
| in a small term: a place in the changes of the last event | `GroupAll` | `change` |

That the predicates are not simply false: `curve_sized` proves them for the states of the program.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.Holes

open RangeLIS.Curve RangeLIS.Curve.Ind RangeLIS.Curve.Size
open RangeLIS.Curve.Ind.Comp (theTools)
open RangeLIS.PaperText.Below (innerT)
open RangeLIS.BelowHalf.Piece (ShortX LegX)
open RangeLIS.Curve.Little (SmallSt SmallHigh Small)

/-- What the state holds. -/
abbrev big : ℕ := 10 ^ 100
/-- What the predicate allows. -/
abbrev bound : ℤ := 10 ^ 50

theorem no {m : ℤ} (hm : m ≤ bound) (h : ((big : ℕ) : ℤ) ≤ m) : False := absurd (h.trans hm) (by norm_num)

theorem no_abs {m x : ℤ} (hm : m ≤ bound) (e : x = ((big : ℕ) : ℤ)) (h : |x| ≤ m) : False := no hm (by rw [← e]; exact (le_abs_self x).trans h)

/-! ### The frame and the file -/

theorem credit {A : Maker} (σ : PaperText.Below.TextFile.FileT × Top.Frame A) (h : σ.2.credit = big) : ¬ FrameIn (10 ^ 50) σ := by
  obtain ⟨F, ⟨sd, cap, mirror, date, age, used, credit, live⟩⟩ := σ
  intro k
  have := k.2.2.2.2.2.2.2
  dsimp only at h
  rw [h] at this
  exact absurd this (by norm_num)

theorem file {A : Maker} (σ : PaperText.Below.TextFile.FileT × Top.Frame A) (h : σ.1.s = big) : ¬ FrameIn (10 ^ 50) σ := by
  obtain ⟨⟨s, h', w, tree, own, keys⟩, F⟩ := σ
  intro k
  have := k.1.1
  dsimp only at h
  rw [h] at this
  exact absurd this (by norm_num)

/-! ### A group -/

variable {b : ℕ} {A A' : Maker} {P : InnerIn} {QA : A.State → Prop} {QA' : A'.State → Prop} {s : Comp.GroupSt (theTools b) A A'}

theorem clock (h : s.clock = big) : ¬ GroupAll P QA QA' bound s := by
  rintro ⟨⟨m, hm, now, -, g, -⟩, -⟩
  obtain ⟨fx, clock, logs, gens, cells, fam, opens⟩ := s
  dsimp only at h
  exact no_abs hm (congrArg Nat.cast h) (g (clock : ℤ) (List.mem_append_right _ List.mem_cons_self))

theorem first {g : Comp.GenRec (theTools b)} (hg : g ∈ s.gens.toList) (h : g.b.o = big) : ¬ GroupAll P QA QA' bound s := by
  rintro ⟨⟨m, hm, now, -, k, -⟩, -⟩
  obtain ⟨fx, clock, logs, gens, cells, fam, opens⟩ := s
  obtain ⟨⟨G, Q, D, o, n⟩, tri, names⟩ := g
  dsimp only at h
  exact no_abs hm (congrArg Nat.cast h) (k (o : ℤ) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨_, hg, List.mem_append_right _ (List.mem_append_right _ (by simp))⟩))))))

theorem fam {r : Bool} (h : s.fam = some (r, big)) : ¬ GroupAll P QA QA' bound s := by
  rintro ⟨⟨m, hm, now, -, k, -⟩, -⟩
  obtain ⟨fx, clock, logs, gens, cells, fam, opens⟩ := s
  dsimp only at h
  subst h
  exact no_abs hm rfl (k ((big : ℕ) : ℤ) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.2 rfl)))))))

/-! ### Its small cells -/

section
variable {g : Comp.GenRec (theTools b)} {Y : SmallSt ShortX LegX}

theorem versions (hg : g ∈ s.gens.toList) (hY : g.tri = some Y) {E : Few.Fast} (hE : E ∈ Y.D.fast.t.leaves) (h : E.log.size = big) : ¬ GroupAll P QA QA' bound s := by
  rintro ⟨⟨m, hm, now, -, -, k, -⟩, -⟩
  obtain ⟨v, hv, a⟩ := k g hg Y hY
  obtain ⟨q, ⟨tri, fast⟩, W⟩ := Y
  obtain ⟨D, ⟨size, tab⟩⟩ := E
  have := (a.2.2.1.2 _ hE).2.1
  dsimp only at h
  rw [h] at this
  exact no hm ((by exact_mod_cast this : ((big : ℕ) : ℤ) ≤ v).trans hv)

theorem score (hg : g ∈ s.gens.toList) (hY : g.tri = some Y) {i : ℕ} {l r : DynLIS.CubeBlock.K4.Halves} {top : ℤ} {src : Array WaveLIS.Point} {spots : Array DynLIS.CubeBlock.K4.Spot} {u₁ u₂ : Option ℕ × ℤ}
    (h : Y.D.tri.birth.1.snap = ⟨top, src, spots, .node i #[⟨((big : ℕ) : ℤ), u₁, u₂⟩] l r⟩) : ¬ GroupAll P QA QA' bound s := by
  rintro ⟨⟨m, hm, now, -, -, k, -⟩, -⟩
  obtain ⟨v, hv, a⟩ := k g hg Y hY
  obtain ⟨q, ⟨⟨s₀, part, cells, pts, ⟨⟨snap, slots, keys⟩, rects⟩⟩, fast⟩, W⟩ := Y
  dsimp only at h
  subst h
  exact no_abs hm rfl (a.2.1.2.2.2.2.1.1.2.2.2.1.2.1 ⟨((big : ℕ) : ℤ), u₁, u₂⟩ (by simp)).1
end

section
variable {x : SmallHigh ShortX LegX}

theorem depth (hx : Comp.smallCell (T := theTools b) (A := A) (A' := A') (.inl x) ∈ s.cells.toList) {F : Fixed} (hF : F ∈ x.fin.toList) (h : F.d = big) : ¬ GroupAll P QA QA' bound s := by
  rintro ⟨⟨m, hm, now, -, -, -, k⟩, -⟩
  obtain ⟨v, hv, a⟩ := k _ hx (.inl x) rfl
  obtain ⟨q, c, E, P', tu, fin⟩ := x
  have := a.2.2.2.2 F hF
  obtain ⟨p₀, p₁, d, lo, hi, ask⟩ := F
  dsimp only at h
  have := this.2.2
  rw [h] at this
  exact no hm this

theorem change (hx : Comp.smallCell (T := theTools b) (A := A) (A' := A') (.inl x) ∈ s.cells.toList) {l : List (List Shift × List Shift)} (hl : x.turned = some l) {p : List Shift × List Shift} (hp : p ∈ l) {q : Shift} (hq : q ∈ p.1) (h : q.1 = ((big : ℕ) : ℤ)) :
    ¬ GroupAll P QA QA' bound s := by
  rintro ⟨-, ⟨m, hm, -, k⟩, -⟩
  obtain ⟨n, i, C, -, -, c1, -, a⟩ := k _ hx (.inl x) rfl
  exact no_abs (c1.trans hm) h ((a.2.2 l hl p hp).1.2 q hq).1
end

end RangeLIS.Curve.Size.Holes

#print axioms RangeLIS.Curve.Size.Holes.score
#print axioms RangeLIS.Curve.Size.Holes.change
