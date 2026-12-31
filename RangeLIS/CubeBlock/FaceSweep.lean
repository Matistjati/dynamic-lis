module

public import RangeLIS.CubeBlock.FaceSteps

/-!
# The sweep over the columns of a short window

`D s t` is what the entry of row `s` and column `t` gains from the new point. All that is used of it (`Gain`): it is 0 or 1, the gaining rows of a
column are a stretch, and nothing gains in the last column. If the cell of column `c` moves from row `e` to row `e'`, then `D · (c + 1)` is
`D · c` plus one for the rows after `e'` and minus one for the rows after `e` (`Turns`).

* `Stretch c u v`: in column `c` the rows `u < s ≤ v` gain. `stretch_next`: the rule of `sweepS`. If neither `e' = v` nor `e = u`, two different
  edges would go up in one column, so the gaining rows would not be a stretch.
* `strip_spec`, `strip_row`: one band. `sweep_spec`: all bands: what they cover, their order, and that each lower end is a value where `D` goes up.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter

namespace K9

open RangeLIS Steps K3

structure Gain (X Y : ℤ) (D : ℤ → ℤ → ℤ) : Prop where
  unit : ∀ s t, IsV X Y s → IsV X Y t → D s t = 0 ∨ D s t = 1
  conv : ∀ a s b t, IsV X Y a → IsV X Y b → IsV X Y t → a ≤ s → s ≤ b → D a t = 1 → D b t = 1 → D s t = 1
  last : ∀ s, IsV X Y s → D s Y = 0

/-- One for the rows after the edge `a`. -/
def one (a s : ℤ) : ℤ := if a < s then 1 else 0

def Stretch (X Y : ℤ) (D : ℤ → ℤ → ℤ) (c u v : ℤ) : Prop := ∀ s, IsV X Y s → D s c = one u s - one v s

/-- `(c, e', e)` in the list: the cell of column `c` moves from row `e` to row `e'`. All moves from column `c` on. -/
structure Turns (X Y : ℤ) (D : ℤ → ℤ → ℤ) (c : ℤ) (ms : List (ℤ × ℤ × ℤ)) : Prop where
  up : ms.Pairwise fun a b => a.1 < b.1
  mem : ∀ m ∈ ms, (c ≤ m.1 ∧ m.1 < Y) ∧ IsE X Y m.2.1 ∧ IsE X Y m.2.2 ∧ m.2.1 ≠ m.2.2 ∧
    ∀ s, IsV X Y s → D s (m.1 + 1) = D s m.1 + one m.2.1 s - one m.2.2 s
  rest : ∀ c', c ≤ c' → c' < Y → (∀ m ∈ ms, m.1 ≠ c') → ∀ s, IsV X Y s → D s (c' + 1) = D s c'

variable {X Y : ℤ} {D : ℤ → ℤ → ℤ} {c t u v e e' : ℤ} {ms : List (ℤ × ℤ × ℤ)}

theorem Turns.tail {m : ℤ × ℤ × ℤ} (h : Turns X Y D c (m :: ms)) : Turns X Y D (m.1 + 1) ms := by
  obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h.up
  refine ⟨h2, fun x hx => ⟨⟨?_, (h.mem x (List.mem_cons_of_mem _ hx)).1.2⟩, (h.mem x (List.mem_cons_of_mem _ hx)).2⟩, fun c' a b n => ?_⟩
  · have := h1 x hx; omega
  · refine h.rest c' ?_ b fun x hx => ?_
    · have := (h.mem m List.mem_cons_self).1.1; omega
    · rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact n x hx

/-- Between two moves nothing changes. -/
theorem still (h : Turns X Y D c ms) {a b : ℤ} (ha : c ≤ a) (ab : a ≤ b) (hb : b ≤ Y) (free : ∀ m ∈ ms, a ≤ m.1 → b ≤ m.1) {s : ℤ}
    (hs : IsV X Y s) : D s b = D s a := by
  induction b, ab using Int.leInduction with
  | base => rfl
  | succ k ak ih =>
    rw [h.rest k (by omega) (by omega) (fun m hm e => by have := free m hm (by omega); omega) s hs]
    exact ih (by omega) fun m hm a => by have := free m hm a; omega

theorem one_up (a s : ℤ) : one a (s + 1) = one a s + if a = s then 1 else 0 := by unfold one; split_ifs <;> omega

/-- Not two edges of a column go up. -/
theorem Gain.no_two (G : Gain X Y D) (ht : IsV X Y t) (hu : IsE X Y u) (hv : IsE X Y v) (h1 : D (u + 1) t = D u t + 1 + if v = u then 1 else 0)
    (h2 : D (v + 1) t = D v t + 1 + if u = v then 1 else 0) : False := by
  have v1 : IsV X Y u := ⟨hu.1, hu.2.le⟩
  have v2 : IsV X Y (u + 1) := ⟨by have := hu.1; omega, hu.2⟩
  have v3 : IsV X Y v := ⟨hv.1, hv.2.le⟩
  have v4 : IsV X Y (v + 1) := ⟨by have := hv.1; omega, hv.2⟩
  have b1 := G.unit _ _ v1 ht; have b2 := G.unit _ _ v2 ht; have b3 := G.unit _ _ v3 ht; have b4 := G.unit _ _ v4 ht
  rcases lt_trichotomy u v with l | l | l
  · rw [ite_eq_right (by omega)] at h1 h2
    have := G.conv (u + 1) v (v + 1) t v2 v4 ht (by omega) (by omega) (by omega) (by omega); omega
  · rw [ite_eq_left l.symm] at h1; omega
  · rw [ite_eq_right (by omega)] at h1 h2
    have := G.conv (v + 1) u (u + 1) t v4 v2 ht (by omega) (by omega) (by omega) (by omega); omega

theorem stretch_next (G : Gain X Y D) (hc : IsV X Y (c + 1)) (S : Stretch X Y D c u v) (hu : IsE X Y u) (he' : IsE X Y e') (ne : e' ≠ e)
    (step : ∀ s, IsV X Y s → D s (c + 1) = D s c + one e' s - one e s) : Stretch X Y D (c + 1) (nextU u v e') (nextV u v e' e) := by
  intro s hs
  unfold nextU nextV
  split_ifs with h1 h2
  · rw [step s hs, S s hs, h1]; ring
  · rw [step s hs, S s hs, h2]; ring
  · suffices h : e = u by rw [step s hs, S s hs, h]; ring
    by_contra h
    have at' : ∀ x, IsV X Y x → D x (c + 1) = one u x - one v x + one e' x - one e x := fun x hx => by rw [step x hx, S x hx]
    have j1 : D (u + 1) (c + 1) = D u (c + 1) + 1 + if e' = u then 1 else 0 := by
      rw [at' _ ⟨by have := hu.1; omega, hu.2⟩, at' _ ⟨hu.1, hu.2.le⟩, one_up, one_up, one_up, one_up,
        ite_eq_left rfl, ite_eq_right (Ne.symm h1), ite_eq_right h]
      ring
    have j2 : D (e' + 1) (c + 1) = D e' (c + 1) + 1 + if u = e' then 1 else 0 := by
      rw [at' _ ⟨by have := he'.1; omega, he'.2⟩, at' _ ⟨he'.1, he'.2.le⟩, one_up, one_up, one_up, one_up, ite_eq_left (c := e' = e') rfl,
        ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm ne)]
      ring
    exact G.no_two hc hu he' j1 j2

theorem Stretch.iff (S : Stretch X Y D t u v) {s : ℤ} (hs : IsV X Y s) : D s t = 1 ↔ u < s ∧ s ≤ v := by
  rw [S s hs]; unfold one; split_ifs <;> omega

/-! ### One band -/

variable {F : Frame} {a : Option ℤ}

theorem clamp_range (hU : 0 ≤ F.U) (i : ℤ) : -F.U ≤ F.clamp i ∧ F.clamp i ≤ F.U := by unfold Frame.clamp; omega

theorem strip_spec (hM : 0 ≤ F.M) (hU : 0 ≤ F.U) {i j : ℤ} (hj : -F.U ≤ j) (hi : i ≤ F.U) (ha : ∀ x ∈ a, x ≤ i)
    (hc : c ≤ F.key (F.clamp j) - F.X) : (∃ b ∈ F.strip a c t u v, b.Col j ∧ b.Row i) ↔
      F.key (F.clamp j) - F.X ≤ t ∧ u < F.key (F.clamp i) ∧ F.key (F.clamp i) ≤ v := by
  have h1 := ceil_le hM (c + F.X) (F.clamp j)
  have h2 := ceil_le hM (t + 1 + F.X) (F.clamp j)
  have h3 := ceil_le hM (u + 1) (F.clamp i)
  have h4 := ceil_le hM (v + 1) (F.clamp i)
  generalize F.key (F.clamp j) = kj at *
  generalize F.key (F.clamp i) = ki at *
  unfold Frame.clamp at h1 h2 h3 h4
  simp only [Frame.strip]
  generalize F.ceil (c + F.X) = x1 at *
  generalize F.ceil (t + 1 + F.X) = x2 at *
  generalize F.ceil (u + 1) = x3 at *
  generalize F.ceil (v + 1) = x4 at *
  rcases a with _ | a
  · split_ifs <;> simp [Band.Col, Band.Row] <;> omega
  · have := ha a rfl
    split_ifs <;> simp [Band.Col, Band.Row] <;> omega

theorem strip_row (hM : 0 ≤ F.M) {b : Band} (hb : b ∈ F.strip a c t u v) :
    (F.ceil (c + F.X) ≤ b.c0 ∧ -F.U ≤ b.c0 ∧ b.c0 ≤ F.U) ∧ (∀ x, F.ceil (t + 1 + F.X) ≤ x → x ≤ F.U → ∃ y ∈ b.c1, y < x) ∧
    (b.r0 = none → a = none) ∧ ∀ x ∈ b.r0, a = some x ∨ ((∀ y ∈ a, y < x) ∧ (-F.U < x ∧ x ≤ F.U) ∧
      (c ≤ F.key b.c0 - F.X ∧ F.key b.c0 - F.X ≤ t) ∧ (u < F.key x ∧ F.key x ≤ v) ∧ F.key (x - 1) ≤ u) := by
  simp only [Frame.strip] at hb
  split_ifs at hb with h1 h2 h3 h3
  all_goals
    simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb
    try subst hb
  all_goals
    have k1 := ceil_le hM (c + F.X) (max (F.ceil (c + F.X)) (-F.U))
    have k2 := ceil_le hM (t + 1 + F.X) (max (F.ceil (c + F.X)) (-F.U))
    have k3 := ceil_le hM (u + 1)
    have k4 := ceil_le hM (v + 1)
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, fun x hx hx' => ?_, ?_, ?_⟩
  all_goals first
    | exact ⟨_, rfl, by omega⟩
    | (exfalso; omega)
    | exact fun h => h
    | exact fun x hx => Or.inl hx
    | skip
  all_goals
    rcases a with _ | a
    · first
      | (intro h; cases h; done)
      | (intro h; rfl)
      | (intro x hx
         simp only [Option.mem_def, Option.some.injEq] at hx
         subst hx
         have := k3 (F.ceil (u + 1)); have := k3 (F.ceil (u + 1) - 1); have := k4 (F.ceil (u + 1))
         exact Or.inr ⟨by simp, by omega, by dsimp only; omega, by omega, by omega⟩)
    · first
      | (intro h; cases h; done)
      | (intro x hx
         simp only [Option.mem_def, Option.some.injEq] at hx
         rcases le_total (F.ceil (u + 1)) a with l | l
         · left; rw [← hx, max_eq_left l]
         · rcases l.eq_or_lt with l | l
           · left; rw [← hx, max_eq_left l.ge]
           · right
             rw [max_eq_right l.le] at hx
             subst hx
             have := k3 (F.ceil (u + 1)); have := k3 (F.ceil (u + 1) - 1); have := k4 (F.ceil (u + 1))
             exact ⟨by simpa using l, by omega, by dsimp only; omega, by omega, by omega⟩)

theorem strip_top {b : Band} (hb : b ∈ F.strip a c t u v) : b.r1 ≤ F.U := by
  simp only [Frame.strip] at hb
  split_ifs at hb <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb
  all_goals subst hb; exact min_le_right _ _

end K9

end DynLIS.CubeBlock
