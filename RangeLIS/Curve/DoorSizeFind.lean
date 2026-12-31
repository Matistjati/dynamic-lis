import RangeLIS.Curve.DoorSizeFindHas
import RangeLIS.Curve.KSizeFindEnd

/-!
# The size of the stored numbers, part 27: the searches of a group

**Paper:** `sec:formal`, "The size of the numbers".

`FindIn M n`: all visible numbers `stN` of the searches `n` of a generation are at most `M`; what `stN` leaves out is named in `KSizeFindEnd.lean`.
**`find_sized`**: `FindSized`, from `found_sized`. Its hypotheses come from here:

| hypothesis | from |
|---|---|
| `PivOk`, the pivots of the high terms | they begin at `0` (`stand_zero`) and end below `n` (`HighTerm.stand`) |
| the names of the family; the units of an exposed list | `ToldIn` |
| `Has`, there is a family | `has_of` |
| the name of the first term | `GroupIn` (`terms_named`) |
| the number of events of the file | `W.Ok B`: at most `n^B` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (composeMake theTools theStep meaning)
open RangeLIS.Curve.Quest

/-- The searches of one generation. -/
def FindIn (M : ℤ) (n : Quest.St) : Prop := Sized M (stN n)

/-- The polynomial `foundM` is below a power. `L`: above `X` and the number of events. -/
theorem found_small {X L n e t D : ℤ} (h0 : 512 ≤ X) (hL : X ≤ L) (hn : 0 ≤ n ∧ 12 * n + D + 2 ≤ X) (he : 0 ≤ e ∧ e ≤ L) (hD : 0 ≤ D) (ht : t = 2 * D + 1) {b c : ℤ} (hb : b ≤ X) (hc : c ≤ 540 * X ^ 4) :
    let Y := 2 * n + (8 * n + 8) * n + (n + 2 * (4 * n + 4) * X) + 1
    let G := 50 * Y * (4 * e + 1) + 50 * Y * (3 * X + 1)
    (2 * X + 3 + ((2 * e + 2) + 3)) + 4 * X + 6 * Y + 2 * (G * t) + t + n + b + 3 + c ≤ L ^ 8 := by
  intro Y G
  have n1 : n ≤ X := by omega
  have Y1 : Y ≤ X * X := by
    have a1 : (8 * n + 8) * n ≤ X * n := mul_le_mul_of_nonneg_right (by omega) hn.1
    have a2 : X * (12 * n) ≤ X * (X - 2 - D) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have a3 : 512 * X ≤ X * X := mul_le_mul_of_nonneg_right h0 (by omega)
    have a4 : 0 ≤ X * D := mul_nonneg (by omega) hD
    have a5 : 0 ≤ X * n := mul_nonneg (by omega) hn.1
    show 2 * n + (8 * n + 8) * n + (n + 2 * (4 * n + 4) * X) + 1 ≤ X * X
    nlinarith
  have Y0 : 0 ≤ Y := by have := mul_nonneg (show 0 ≤ 8 * n + 8 by omega) hn.1; have := mul_nonneg (show 0 ≤ 2 * (4 * n + 4) by omega) (show 0 ≤ X by omega); show 0 ≤ 2 * n + (8 * n + 8) * n + (n + 2 * (4 * n + 4) * X) + 1; omega
  have YL : Y ≤ L * L := Y1.trans (mul_le_mul hL hL (by omega) (by omega))
  have L0 : 512 ≤ L := h0.trans hL
  have L2 : 0 ≤ L * L := by positivity
  have G0 : 0 ≤ G := add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
  have G1 : G ≤ 400 * (L * L * L) := by
    have a : G = 50 * (Y * (4 * e + 3 * X + 2)) := by show 50 * Y * (4 * e + 1) + 50 * Y * (3 * X + 1) = _; ring
    have b : Y * (4 * e + 3 * X + 2) ≤ L * L * (8 * L) := mul_le_mul YL (by omega) (by omega) L2
    rw [a]; nlinarith
  have L3 : 0 ≤ L * L * L := by positivity
  have t1 : 0 ≤ t ∧ t ≤ 2 * L := by omega
  have G2 : G * t ≤ 400 * (L * L * L) * (2 * L) := mul_le_mul G1 t1.2 t1.1 (by omega)
  have X4 : X ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by omega) hL 4
  have L4 : L ^ 4 = L * L * L * L := by ring
  have p1 : L ≤ L ^ 4 := le_self_pow₀ (by omega) (by omega)
  have p2 : L * L ≤ L ^ 4 := by rw [← pow_two]; exact pow_le_pow_right₀ (by omega) (by omega)
  have fin : 512 * L ^ 4 * 512 ≤ L ^ 8 := by
    have a : (512 : ℤ) * 512 ≤ L * L := mul_le_mul L0 L0 (by norm_num) (by omega)
    have c : L * L ≤ L ^ 4 := p2
    calc 512 * L ^ 4 * 512 = L ^ 4 * (512 * 512) := by ring
      _ ≤ L ^ 4 * L ^ 4 := mul_le_mul_of_nonneg_left (a.trans c) (by positivity)
      _ = L ^ 8 := by ring
  have G3 : G * t ≤ 800 * L ^ 4 := by rw [L4]; linarith
  linarith

/-- **Part 3 of the interface: the searches.** -/
theorem find_sized (B : ℕ) {P : InnerIn} (hP : ∀ M n, FindIn M n → P.find M n) : FindSized B P := by
  obtain ⟨b, hb⟩ := body_in B
  refine ⟨b + 8 * (B + 1), fun p st κ₀ K K₁ K' A A' Z Z' W r k D X big hK kids hs hk wide said told γ hγ n hn => hP _ _ ?_⟩
  obtain ⟨K₂, body, calls, quiet, ⟨K₃, K₄, hF, hKn⟩, grp⟩ := hb p st κ₀ K K₁ K' A A' Z Z' W r X (Comp.bigLess big (by omega)) hK kids hs wide
  have hr := hs.right
  obtain ⟨hW, hn'⟩ := hs.truth
  have good := body.frame.good
  have X5 := wide.large
  have dts := wide.dates
  have Dn := hk.le.2.2
  -- the generation
  obtain ⟨-, hD, hnow⟩ := hk.le
  have hm : r.I.loc W D ≤ r.I.loc W r.now := Ind.Place.loc_mono hD hnow
  obtain ⟨H, t⟩ := Comp.track_run hr hF hKn.logs k hk.le.1
  have t : Comp.Track (theTools B) W r.I st.N r.now r.Z (Comp.mkOf W r) K₃ (r.I.loc W D) (r.play W.seed k) H :=
    Eq.mp (congrArg (fun m => Comp.Track (theTools B) W r.I st.N r.now r.Z (Comp.mkOf W r) K₃ m (r.play W.seed k) H) (Comp.upto_clock hr hk)) t
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hγ
  have ei : (r.play W.seed k).gens[i]? = some γ := by rw [← Array.getElem?_toList, List.getElem?_eq_getElem hi, ei]
  have hβ : γ.b ∈ Comp.bases (r.play W.seed k) := List.mem_map_of_mem hγ
  have nm : γ.b.g.name = i := by
    have e := t.inv.base i
    have e0 : (Comp.bases (r.play W.seed k))[i]? = some γ.b := by
      unfold Comp.bases
      rw [List.getElem?_map, Array.getElem?_toList, ei]; rfl
    rw [e0] at e
    obtain ⟨E, e1, e2⟩ := Option.map_eq_some_iff.1 e.symm
    have := (t.inv.ok i E e1).1.1
    rw [← e2]; exact this
  have g0 : γ.b.g ∈ (List.range (r.I.loc W D + 1)).flatMap (Comp.mkOf W r) := by rw [← t.all]; exact List.mem_map_of_mem hβ
  obtain ⟨s, hs', g1⟩ := List.mem_flatMap.1 g0
  have hs' : s ≤ r.I.loc W D := by have := List.mem_range.1 hs'; omega
  have g2 := ((hKn.logs.new s (hs'.trans hm) (named_le hKn.named (hs'.trans hm)) γ.b.g).2 g1).1
  have hg : γ.b.g ∈ (meaning W r).G.V s := by rw [← hKn.V hr.span.1 (hs'.trans hm) le_rfl]; exact g2
  have en : (r.play W.seed k).searches γ.b.g.name = some n := by unfold Comp.GroupSt.searches; rw [nm, ei]; exact hn
  have has := has_of hr good calls quiet k D hk s hs' _ hg (by rw [en]; exact Option.some_ne_none _)
  -- the numbers
  have lab := hr.place.labels
  have nX : (W.n : ℤ) + 1 ≤ X := by omega
  have hU : ∀ (m d : ℕ) (L : List Shift), r.cs[m]? = some (d, Cmd.expose L) → unitsOf L ≤ X.toNat := fun m d L e => by
    have := told.2 _ (List.mem_of_getElem? e) L rfl; omega
  have nums := nums_exist (Φ := Comp.compose (theTools B) B) (N := st.N) (A := A) (A' := A') (W := W) (r := r) (H := X) (U := X.toNat) (B := B) (D := D)
    ⟨told.1, by rw [abs_of_nonneg lab.1]; omega, by rw [abs_of_nonneg (by omega)]; omega⟩
  have piv : ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, PivOk X (Script.kit (Φ := Comp.compose (theTools B) B) (N := st.N) (A := A) (A' := A') r W k) g := fun s hs g hg C hC hh l hl => by
    have H' := body.term hk hs hg hC
    rw [hh, if_pos rfl] at H'
    obtain ⟨_, stn⟩ := H'.stand
    have z := stand_zero (b := B) (A := A) (A' := A') (r.play W.seed k) C l hl
    obtain ⟨⟨a1, a2, -⟩, -⟩ := stn.axes l hl
    rw [z] at a1 a2 ⊢
    refine ⟨by rw [abs_zero]; omega, ?_, ?_⟩ <;> (rw [abs_le]; constructor <;> omega)
  have key := found_sized (T₀ := theTools B) (B := B) body (by rw [← big.place.num.same.1] at hr; exact hr) hW calls hk nums hU piv s hs' _ hg n has en
  refine key.mono (le_trans ?_ (pow_le_pow_right₀ (by omega) (Nat.le_add_left (8 * (B + 1)) b)))
  have hd : ((headOf γ.b.g : ℕ) : ℤ) ≤ 540 * X ^ 4 := by
    unfold headOf
    rcases e : γ.b.g.terms with _ | ⟨C, L⟩
    · simp; positivity
    · have := terms_named (grp k hk.le.1) hβ C (by rw [e]; exact List.mem_cons_self)
      exact (le_abs_self _).trans (this (C.name : ℤ) (by unfold termN; simp))
  have LX : X ≤ X ^ (B + 1) := le_self_pow₀ (by omega) (by omega)
  have ev : (W.es.length : ℤ) ≤ X ^ (B + 1) := by
    have a : (W.es.length : ℤ) ≤ (W.n : ℤ) ^ B := by exact_mod_cast hW.short
    exact a.trans ((pow_le_pow_left₀ (by positivity) (by omega) B).trans (pow_le_pow_right₀ (by omega) (by omega)))
  have ev' : ((W.n ^ B : ℕ) : ℤ) ≤ X ^ (B + 1) := by
    push_cast; exact (pow_le_pow_left₀ (by positivity) (by omega) B).trans (pow_le_pow_right₀ (by omega) (by omega))
  have bn : ((bits W.n : ℕ) : ℤ) ≤ X := (le_abs_self _).trans (wide.fix _ (by simp [fixN]))
  have := found_small (X := X) (L := X ^ (B + 1)) (n := W.n) (e := max (W.es.length : ℤ) ((W.n ^ B : ℕ) : ℤ)) (t := 2 * D + 1) (D := D) X5 LX ⟨by positivity, by omega⟩ ⟨le_max_of_le_left (by positivity), max_le ev ev'⟩ (by positivity) rfl bn hd
  rw [show X ^ (8 * (B + 1)) = (X ^ (B + 1)) ^ 8 by rw [← pow_mul, Nat.mul_comm]]
  refine le_trans ?_ this
  have e1 : (W.es.length : ℤ) ≤ max (W.es.length : ℤ) ((W.n ^ B : ℕ) : ℤ) := le_max_left _ _
  have e2 : ((W.n ^ B : ℕ) : ℤ) ≤ max (W.es.length : ℤ) ((W.n ^ B : ℕ) : ℤ) := le_max_right _ _
  have tx : (X.toNat : ℤ) = X := Int.toNat_of_nonneg (by omega)
  generalize max (W.es.length : ℤ) ((W.n ^ B : ℕ) : ℤ) = e at e1 e2 ⊢
  obtain ⟨Y, qY⟩ : ∃ Y : ℤ, Y = 2 * W.n + (8 * W.n + 8) * W.n + (W.n + 2 * (4 * W.n + 4) * X) + 1 := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [qY]; have := mul_nonneg (show (0 : ℤ) ≤ 2 * (4 * W.n + 4) by positivity) (show 0 ≤ X by omega); positivity
  unfold foundM
  simp only [tx]
  rw [← qY]
  have g1 : 50 * Y * (4 * (W.es.length : ℤ) + 1) ≤ 50 * Y * (4 * e + 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have g2 := mul_le_mul_of_nonneg_right (add_le_add_right g1 (50 * Y * (3 * X + 1))) (show (0 : ℤ) ≤ 2 * D + 1 by positivity)
  push_cast at e2 g2 ⊢
  linarith

end RangeLIS.Curve.Size
