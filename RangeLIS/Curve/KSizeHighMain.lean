import RangeLIS.Curve.KSizeHighCell
import RangeLIS.Curve.KSizeHighLife

/-!
# The size of the stored numbers, high cells 13: the theorem

**Paper:** `sec:formal`, "The size of the numbers".

**`high_in`**: in a legal life every large high cell is in, `HighIn Q (X ^ b)`, open or closed, if `Q` holds for the groups in it.  `high_sized`: the same as `HighSized` of the interface (`DoorSizeKid.lean`).

| part of the state | from |
|---|---|
| what the programs store | `CellKept` (`KSizeHighLife`) |
| names, places, roles, ways, the groups | `Cell.Good`, `Flank.Own` with `layer_in` (`KSizeHighCell`) |
| the solvers after the closing | `closeOk` |

Not covered (functions, see `KSizeHighDefs`): `Fixed.lo`, `Fixed.hi`, `Fixed.ask`, the functions of a `Pass.Nest` outside its rows; the lengths of lists and arrays.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ b κ v t' : ℕ} {N : Ind.Num} {I : Ind.Place} {q : Plot} {B M : ℤ} {c : Tall.Cell A} {Q : A.State → Prop}

/-- The records of a group at the date `D`. -/
theorem cap_date (hW : W.Ok b) (hI : I.Ok W) (D : ℕ) : I.cap W D ≤ W.n + D := by
  refine Nat.add_le_add (RangeLIS.Curve.Low.pop_le hW hI _) ?_
  unfold Ind.Place.loc Ind.Place.own
  refine (List.length_filter_le _ _).trans ?_
  unfold PaperText.Below.evsAt
  split
  · rw [List.length_map, List.length_drop, List.length_take]; omega
  · rw [List.length_drop, List.length_take]; omega

/-- **A cell is in**, with any solvers `fs` that are in. -/
theorem cell_in (R : Room W.n B) (hW : W.Ok b) (hS : Site W I N q v) (g : c.Good Z W p k κ₀ b κ I q v) (h : CellKept Z W p k κ₀ I q B v c) (hB : B ≤ M) (hm : (b : ℤ) + 1 ≤ M) (ht : (v : ℤ) + W.n ≤ t' ∧ (t' : ℤ) ≤ M) (hx : Sized M (fixN q.fx)) (hp : (q.per : ℤ) ≤ M)
    (hQ : ∀ s : Script A, s.Right Z W p.S κ₀ → s.I.Rank W p k s.now → s.now = v → Quiet (2 * W.n) s → (|s.φ.n₀| ≤ M ∧ |s.φ.n₁| ≤ M) → Q (s.play W.seed s.cs.length)) {fs : List Fixed} (hf : ∀ F ∈ fs, fixedIn M F) : tallIn Q M t' { c with fin := fs } := by
  obtain ⟨r1, -, -⟩ := R.facts
  have lab : 0 ≤ q.dom.r₁ ∧ q.dom.r₁ ≤ q.dom.c₂ ∧ q.dom.c₂ ≤ W.n := (home_ok hS).labels
  have box := hS.box.1
  obtain ⟨s1, s2, s3⟩ := g.same
  have big : ∀ {x : ℤ}, |x| ≤ B → |x| ≤ M := fun hx => hx.trans hB
  have fan : (q.fx.N.F : ℤ) ≤ M := (le_abs_self _).trans (hx _ (by simp [fixN]))
  have age : (c.age : ℤ) ≤ q.per := by exact_mod_cast h.age
  refine ⟨⟨by rw [s1]; exact hx, ?_⟩, fun L hL => layer_in R hW hS (g.each L hL) (h.lays L hL).1 hB hm fan ht le_rfl (h.lays L hL).2 hQ, ?_, hf, ?_⟩
  · rw [s2, s3]
    refine sized_cons.2 ⟨?_, sized_cons.2 ⟨?_, sized_cons.2 ⟨?_, sized_cons.2 ⟨?_, sized_cons.2 ⟨?_, sized_cons.2 ⟨?_, sized_nil⟩⟩⟩⟩⟩⟩ <;> rw [abs_le] <;> constructor <;> omega
  · obtain ⟨_, _, l, -⟩ := g.shelf
    have few := l.few
    obtain ⟨y1, ⟨y2, y3, y4⟩, y5⟩ := h.pts
    exact ⟨by omega, ⟨y2.trans hB, y3.trans hB, y4.trans hB⟩, fun x hx => ⟨(y5 x hx).1.trans (by omega), (y5 x hx).2.sized.mono (by omega)⟩⟩
  · intro V hV x hx
    have e : c.turned = some V := hV
    rw [g.turned] at e
    split_ifs at e
    obtain rfl := Option.some_inj.1 e
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
    have k := (h.lays L hL).1
    have top : ∀ F : Flank A, Kept B W.n (grow W.n) v F → ∀ s ∈ (F.log.top.val.map Ver.V).getD [], shiftIn M s := fun F hF s hs => by
      obtain ⟨y, y1, -⟩ := hF.top
      rw [y1] at hs
      obtain ⟨-, z, -⟩ := hF.log.top y1
      obtain ⟨c1, c2, c3, c4⟩ := z s hs
      exact ⟨big c1, big c2, big c3, big c4⟩
    exact ⟨top L.one k.one, top L.two k.two⟩

/-- **In a legal life every large high cell is in**, if `Q` holds for the groups in it. -/
theorem high_in (B : ℕ) (P : InnerIn) : CellSized B P true Stage.high fun {A} Q M W I q v shut => HighIn Q M ((Tall.highTool A).at W I q v shut).val := by
  obtain ⟨e₁, h₁⟩ := cell_kept B
  obtain ⟨e₂, h₂⟩ := closeOk (picksOk B)
  obtain ⟨e, he⟩ : ∃ e, e = e₁ + e₂ := ⟨_, rfl⟩
  obtain ⟨b₁, h₁⟩ := h₁ e (by omega)
  obtain ⟨b₂, h₂⟩ := h₂ e (by omega)
  obtain ⟨b, hb⟩ : ∃ b, b = b₁ + b₂ + B + 8 := ⟨_, rfl⟩
  refine ⟨b, fun p st κ₀ K K₁ K' A Z W I M g q D v shut Q X big le kids hW hn hr hl hg hf hw => ?_⟩
  obtain ⟨k, E⟩ := Env.of big le (fun k h => (kids k h).1) hW hn hr hl hg hf
  have inside := (kids k E.high).2.1
  have hS := E.site
  have vD : v ≤ D := hl.dates.2.1
  -- the numbers
  have n1 : (1 : ℤ) ≤ W.n := by exact_mod_cast hW.pos.1
  have size : ((W.n : ℤ) + 2) ^ 9 ≤ X := by have := hw.size; push_cast at this; exact this
  have X3 : (1000 : ℤ) ≤ X := by
    have : (3 : ℤ) ^ 9 ≤ ((W.n : ℤ) + 2) ^ 9 := pow_le_pow_left₀ (by norm_num) (by omega) 9
    norm_num at this; omega
  have X1 : (1 : ℤ) ≤ X := by omega
  have p1 : X ≤ X ^ b := le_self_pow₀ X1 (by omega)
  have p2 : X ^ 2 ≤ X ^ b := pow_le_pow_right₀ X1 (by omega)
  have two : 2 * X ≤ X ^ b := le_trans (by nlinarith) p2
  have room : 1000 * ((W.n : ℤ) + 2) ^ 5 ≤ X ^ b := by
    have a : ((W.n : ℤ) + 2) ^ 5 ≤ X := (pow_le_pow_right₀ (by omega) (by norm_num)).trans size
    have a0 : 0 ≤ ((W.n : ℤ) + 2) ^ 5 := by positivity
    refine le_trans ?_ p2
    rw [pow_two]; exact mul_le_mul X3 a a0 (by omega)
  have hB : (B : ℤ) + 1 ≤ X ^ b := by
    have a : (B : ℤ) + 1 ≤ 2 ^ (B + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := B + 1)).le
    exact a.trans ((pow_le_pow_left₀ (by norm_num) (by omega) _).trans (pow_le_pow_right₀ X1 (by omega)))
  have dates := hw.dates
  have units : (2 * (W.n : ℤ) + 1) * (4 * v + 1) ≤ X ^ b := by
    refine le_trans ?_ (pow_le_pow_right₀ X1 (show 3 ≤ b by omega))
    have a : (2 * (W.n : ℤ) + 1) * (4 * v + 1) ≤ X * (5 * X) := mul_le_mul (by omega) (by omega) (by positivity) (by omega)
    have c : X * (5 * X) ≤ X ^ 3 := by rw [show X ^ 3 = X * (X * X) by ring]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by omega) (by omega)) (by omega)
    exact a.trans c
  have per : (q.per : ℤ) ≤ X ^ b := by
    have a : q.per ≤ 2 * q.p := by
      have l := hS.large.1
      have e : q.per = (q.p + st.N.S ^ 2 - 1) / st.N.S ^ 2 := by unfold Plot.per period; rw [hS.fix]
      rw [e]; exact (Nat.div_le_self _ _).trans (by omega)
    have c := hl.recs.2.trans (cap_date hW hl.place D)
    omega
  obtain ⟨G, C⟩ := h₁ b (by omega) p st k κ₀ K K₁ K' A Z W I q v E (1000 * ((W.n : ℤ) + 2) ^ 5) le_rfl v hS.dates.2.1 le_rfl
  have cell := fun fs hfs => cell_in (M := X ^ b) (t' := v + W.n) (Q := Q) (fs := fs) (le_refl _) hW hS G C room hB ⟨by push_cast; exact le_rfl, by push_cast; omega⟩ (hw.fix.mono p1) per
    (fun s s1 s2 s3 s4 s5 => inside s s1 s2 (by rw [s3]; exact vD) (s4.said P (by omega)) ⟨s5, s4.units (by positivity) (fun c hc => (s1.inside c hc).2.trans s3.le) units⟩) hfs
  refine ⟨v + W.n, by push_cast; omega, ?_⟩
  cases shut
  · show tallIn Q (X ^ b) (v + W.n) (run A W I q v).val
    have := cell (run A W I q v).val.fin (by rw [C.fin]; exact fun _ h => absurd h List.not_mem_nil)
    exact this
  · obtain ⟨x1, x2, -⟩ := h₂ p st k κ₀ K K₁ K' A Z W I q v (E.less (by omega)) _ G
    rw [run_shut.1, x1]
    refine cell _ fun F hF => ?_
    obtain ⟨l1, l2⟩ := List.forall₂_iff_get.1 x2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
    have hi' : i < (closeT v (run A W I q v).val).val.lays.length := by rw [l1]; exact hi
    have s := l2 i hi' hi
    have m : (closeT v (run A W I q v).val).val.lays[i] ∈ (run A W I q v).val.lays := by
      have a := List.getElem_mem hi'
      exact (congrArg (fun l => (closeT v (run A W I q v).val).val.lays[i] ∈ l) (congrArg Tall.Cell.lays x1)).mp a
    have few := (G.each _ m).lay.few
    refine fixed_in s ?_ (by omega)
    have last : (closeT v (run A W I q v).val).val.lays[i].lay.last = ((closeT v (run A W I q v).val).val.lays[i].lay.ps.size : ℤ) - 1 := rfl
    show |(closeT v (run A W I q v).val).val.lays[i].lay.last| ≤ X ^ b
    rw [last, abs_le]; omega

/-- **Part 1 of the interface**, for every record of predicates whose field `high` follows from `HighIn`. -/
theorem high_sized (B : ℕ) (P : InnerIn) (hP : ∀ {A : Maker} (Q : A.State → Prop) (M : ℤ) (c : Tall.Cell A), HighIn Q M c → P.high Q M c) : HighSized B P := by
  obtain ⟨b, h⟩ := high_in B P
  exact ⟨b, fun p st κ₀ K K₁ K' A Z W I M g q D v shut Q X h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => hP Q _ _ (h p st κ₀ K K₁ K' A Z W I M g q D v shut Q X h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)⟩

end RangeLIS.Curve.Size.High
