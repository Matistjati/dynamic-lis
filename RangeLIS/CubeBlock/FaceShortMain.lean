module

public import RangeLIS.CubeBlock.FaceShort

/-!
# A short window: `ShortGoodS`

**Proved here, from `StripGood`, `UnitStmt`, `ToggleStmt`:** `faceShort`: one `Price` for all `T`, `n`, `l`, `r`.

`short_event`: the moves of the strip are turned into the direction "without → with the point", sorted twice, paired and swept; the lemmas are in
`FaceMoves.lean`, `FaceBands.lean`, `FaceShort.lean`. At most `2h + 4` cells move, and the height `h` is at most `800 T + age + 1 ≤ 801 T`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K9

open RangeLIS Steps K3

variable {τ : Type} {O : StripOps τ} {inv : StripInv τ} {R : Price} {T n : ℕ} {l r : ℤ} {w : Win} {s : Whole τ} {age : ℕ} {lo hi : Grid} {z : Point}
  {X Y : ℤ} {P Q : ℤ → ℤ} {mv : List (ℤ × ℤ × ℤ)}

theorem gain_first (S : Scene X Y P Q lo hi z) (G : ToggleStmt) (h : -X ≤ Y) : Stretch X Y (gain P Q lo hi) (-X) 0 0 := fun s hs => by
  rw [sub_self]
  by_contra n
  have := ((S.toggle G hs ⟨le_rfl, h⟩).2 n).2.2
  have := S.grid.box z S.mem
  simp only [vertex, S.cutQ.first] at *; omega

theorem moved_few {r r' : ℤ → ℤ → ℤ} (hm : Moved X Y r r' mv) (C : Cells X Y r) (C' : Cells X Y r') : (mv.length : ℤ) ≤ max 0 (X + Y) := by
  have sub : (mv.map Prod.fst).toFinset ⊆ Finset.Ico (-X) Y := fun e he => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    exact Finset.mem_Ico.2 ((hm.2 a.1 a.2.1 a.2.2).1 ha).1
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (hm.rows C C'), List.length_map, Int.card_Ico] at this
  omega

theorem pairS_length (A B : List (ℤ × ℤ × ℤ)) : (pairS A B).val.length ≤ A.length := by
  induction A generalizing B with
  | nil => simp [pairS]
  | cons a A ih =>
    cases B with
    | nil => simp [pairS]
    | cons b B => have := ih B; simp only [pairS, val_bind, val_pure, List.length_cons]; omega

theorem sorted_by (f : ℤ × ℤ × ℤ → ℤ) (l : List (ℤ × ℤ × ℤ)) :
    (msort (fun a b => decide (f a ≤ f b)) l.length l).1.Pairwise fun a b => f a ≤ f b :=
  (KP.msort_pairwise (fun a b => decide (f a ≤ f b)) (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _ l le_rfl).imp fun h => by simpa using h

/-- The second half of an event, for the moves in the right direction. -/
theorem sweep_all (b : Wide n l r) (U : UnitStmt) (G : ToggleStmt) (hz : w.Holds z.2) (hf : Fit n z.2) (g : Grew lo hi z l r)
    (pl : Pts n l r (w.pts lo l r)) (ph : Pts n l r (w.pts hi l r)) (hm : let F := frame n l r
      Moved F.X F.Y (raw (mat lowC (highC F) (coded F w lo l r))) (raw (mat lowC (highC F) (coded F w hi l r))) mv)
    {A B : List (ℤ × ℤ × ℤ)} (hA : A = (msort (fun a b => decide (a.2.2 ≤ b.2.2)) mv.length mv).1)
    (hB : B = (msort (fun a b => decide (a.2.1 ≤ b.2.1)) mv.length mv).1) : let F := frame n l r
    let out := sweepS F w.a (pairS A B).val (-F.X) 0 0
    IsBands w lo hi l r out.val ∧ out.val.length ≤ mv.length ∧ out.cost ≤ mv.length + 1 ∧ (pairS A B).cost ≤ mv.length + 1 := by
  intro F
  have S := short_scene (w := w) b hz hf g ph
  have pA : A.Perm mv := hA ▸ msort_perm _ _ _
  have pB : B.Perm mv := hB ▸ msort_perm _ _ _
  have turns := turns_of S U G hm pA pB (hA ▸ sorted_by (fun m => m.2.2) mv) (hB ▸ sorted_by (fun m => m.2.1) mv)
  have hX : 0 ≤ F.X := b.zeroX
  have hM : 0 ≤ F.M := b.M
  have hU : 0 ≤ F.U := by simp only [F, frame]; omega
  have hY : 0 < F.Y := by unfold Frame.Y; positivity
  have e0 : IsE F.X F.Y 0 := ⟨by omega, hY⟩
  have sw := sweep_spec (a := w.a) hM hU (gain_of S G) _ (-F.X) 0 0 le_rfl (by omega) e0 e0 (gain_first S G (by omega)) turns
  have len := pairS_length A B
  have lA := pA.length_eq
  dsimp only
  refine ⟨short_bands b hz hf g pl ph G sw, (sweepS_length ..).trans (len.trans lA.le), ?_, (pairS_cost A B).trans (by omega)⟩
  rw [sweepS_cost]; omega

theorem short_event {add : Bool} (h : StripGood O inv R) (U : UnitStmt) (G : ToggleStmt)
    (hs : shortInv inv T n l r s w (if add then lo else hi) age) (ha : age < T) (hz : w.Holds z.2) (hf : Fit n z.2) (g : Grew lo hi z l r) :
    let out := (shortOps O n l r).event s z add
    out.val.1 = s ∧ shortInv inv T n l r out.val.2.1 w (if add then hi else lo) (age + 1) ∧ IsBands w lo hi l r out.val.2.2 ∧
      out.val.2.2.length ≤ 1606 * T ∧ out.cost ≤ R.unit (size n) 1 * (803 * T) + (4 + 8 * lg (size n)) * (1606 * T) + 7 := by
  obtain ⟨b, pts, sa, st, hl⟩ := hs
  obtain ⟨pl, ph⟩ := pts_both (w := w) g hf (by cases add; exacts [Or.inr pts, Or.inl pts])
  have S := short_scene (w := w) b hz hf g ph
  dsimp only at S
  have hh := height_step S
  have t : Turn (coded (frame n l r) w lo l r) (coded (frame n l r) w hi l r) ((frame n l r).point z) := ⟨sorted_nodup S.grid.sorted, S.mem, S.eq⟩
  obtain ⟨f1, f2, _⟩ := t.flip add
  have st' : inv (size n) 1 (frame n l r).X (frame n l r).Y lowC (highC (frame n l r)) s.strip
      (if add then coded (frame n l r) w lo l r else coded (frame n l r) w hi l r) := by cases add <;> exact st
  have E := ((strip_good h b).2 _ _ st').2 (if add then coded (frame n l r) w hi l r else coded (frame n l r) w lo l r) ((frame n l r).point z) f1
    (by rw [f2]; exact S.grid) S.past S.before
  obtain ⟨E1, E2, _, E4⟩ := E
  have hm : Moved (frame n l r).X (frame n l r).Y (raw (mat lowC (highC (frame n l r)) (coded (frame n l r) w lo l r)))
      (raw (mat lowC (highC (frame n l r)) (coded (frame n l r) w hi l r)))
      ((O.toggle s.strip ((frame n l r).point z)).val.2.1.map fun m : ℤ × ℤ × ℤ => if add then m else (m.1, m.2.2, m.2.1)) := by
    cases add
    · exact Moved.swap E2
    · have E2 : Moved _ _ _ _ _ := E2
      simpa using E2
  have few := moved_length S U G hm
  obtain ⟨C, C'⟩ := S.cells U
  have small := moved_few hm C C'
  have fits := b.fits
  have sz : 0 ≤ (frame n l r).X + (frame n l r).Y := by have := b.zeroX; have := b.zeroY; omega
  have low : lis ((if add then coded (frame n l r) w lo l r else coded (frame n l r) w hi l r).map Prod.snd) ≤ 801 * T ∧
      lis ((coded (frame n l r) w hi l r).map Prod.snd) ≤ 801 * T ∧
      lis ((coded (frame n l r) w (if add then hi else lo) l r).map Prod.snd) ≤ 800 * T + (age + 1) := by
    cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;> omega
  simp only [shortOps, shortEventS, val_bind, cost_bind, cost_tick, val_mapL, cost_mapL, val_lenL, cost_lenL, val_ofPair,
    cost_ofPair, val_pure, cost_pure, sa]
  have len := List.length_map (as := (O.toggle s.strip ((frame n l r).point z)).val.2.1) fun m : ℤ × ℤ × ℤ => if add then m else (m.1, m.2.2, m.2.1)
  generalize hmv : (O.toggle s.strip ((frame n l r).point z)).val.2.1.map (fun m : ℤ × ℤ × ℤ =>
    if add then m else (m.1, m.2.2, m.2.1)) = mv at hm few small len
  have W := sweep_all b U G hz hf g pl ph hm rfl rfl
  dsimp only at W
  obtain ⟨W1, W2, W3, W4⟩ := W
  have pw : mv.length ≤ 2 ^ lg (size n) := by have := lt_two_pow_lg (size n); omega
  have c1 := msort_cost (fun a b : ℤ × ℤ × ℤ => decide (a.2.2 ≤ b.2.2)) mv.length _ mv pw
  have c2 := msort_cost (fun a b : ℤ × ℤ × ℤ => decide (a.2.1 ≤ b.2.1)) mv.length _ mv pw
  have m1 : mv.length ≤ 1606 * T := by omega
  refine ⟨trivial, ⟨b, by cases add <;> assumption, rfl, by cases add <;> exact E1, low.2.2⟩, W1, by omega, ?_⟩
  have e1 : R.unit (size n) 1 * (lis ((if add then coded (frame n l r) w lo l r else coded (frame n l r) w hi l r).map Prod.snd) + 2) ≤
    R.unit (size n) 1 * (803 * T) := Nat.mul_le_mul_left _ (by omega)
  have e2 : (4 + 8 * lg (size n)) * mv.length ≤ (4 + 8 * lg (size n)) * (1606 * T) := Nat.mul_le_mul_left _ m1
  have e3 : (4 + 8 * lg (size n)) * mv.length = 4 * mv.length + 2 * (4 * mv.length * lg (size n)) := by ring
  have E4' := E4.trans e1
  omega

theorem big_enough {u u' L C g v : ℕ} (hP : 1606 * u + (12848 * C + 7000) * g + (12848 * C + 7000) ≤ v) (e : u' = u * 2) (hL : L ≤ C * g) :
    803 * u' + 12848 * L + 7000 ≤ v := by
  subst e
  have h1 : 12848 * L ≤ 12848 * C * g := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hL
  rw [add_mul] at hP
  linarith [Nat.zero_le (7000 * g), Nat.zero_le (12848 * C)]

end K9

open K9 in
/-- **A short window.** One price for all thresholds, strips and bounds. -/
def faceShort {τ : Type} {O : StripOps τ} {inv : ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → (ℤ → ℤ) → τ → Grid → Prop} {R : Price}
    (h : StripGood O inv R) (U : UnitStmt) (G : ToggleStmt) :
    {P : Price // ∀ (T n : ℕ) (l r : ℤ), ShortGoodS (shortOps O n l r) (shortInv inv T n l r) P T n l r} := by
  obtain ⟨C, hC⟩ : {C // ∀ n, lg (size n) ≤ C * lg n} := ⟨_, fun n => K3.lg_poly_le (a := 26) (b := 2) (c := 6) (le_of_eq (by unfold size; ring))⟩
  obtain ⟨P, hP⟩ := unit_bound R 1606 (12848 * C + 7000)
  refine ⟨P, fun T n l r hT => ?_⟩
  have big := big_enough (hP n) (K3.unit_eq R (size n) 1) (hC n)
  refine ⟨fun s w X age hs i j hij hc => ?_, fun w Y hY sm k0 _ low => ?_, fun s w X age X' z add hs ha hz hf g => ?_⟩
  · have := short_read h hs hij hc
    generalize lg (size n) = L at *
    exact ⟨this.1, this.2.trans (by omega)⟩
  · have := short_build h hY sm k0 low
    generalize lg (size n) = L at *
    refine ⟨this.1, this.2.trans ?_⟩
    generalize (w.pts Y l r).length = m
    calc m + 2 + R.unit (size n) 1 * (m + 1) ≤ 2 * (m + T) + R.unit (size n) 1 * (m + T) := by gcongr; omega
      _ = (2 + R.unit (size n) 1) * (m + T) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have g' : Grew (if add then X else X') (if add then X' else X) z l r := by cases add <;> exact g
    have hs' : shortInv inv T n l r s w (if add then (if add then X else X') else (if add then X' else X)) age := by cases add <;> exact hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := short_event h U G hs' ha hz hf g'
    generalize lg (size n) = L at *
    refine ⟨by rw [h1]; exact hs, by cases add <;> exact h2, h3, h4.trans (Nat.mul_le_mul_right _ (by omega)), h5.trans ?_⟩
    calc R.unit (size n) 1 * (803 * T) + (4 + 8 * L) * (1606 * T) + 7
        ≤ R.unit (size n) 1 * (803 * T) + (4 + 8 * L) * (1606 * T) + 7 * T := by omega
      _ = (803 * R.unit (size n) 1 + 12848 * L + 6431) * T := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end DynLIS.CubeBlock
