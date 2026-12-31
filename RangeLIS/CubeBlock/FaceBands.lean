module

public import RangeLIS.CubeBlock.FaceSweep

/-!
# The bands of a short window: the value of `sweepS`

`sweep_spec`: from the column `c` on, the bands cover the pairs that gain (`covers`), they are in the order of the columns, none is before `c`, and
the lower end of each is the end of the window or a value `x` at which some column starts to gain (`Edge`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter

namespace K9

open RangeLIS Steps K3

variable {F : Frame} {a : Option ℤ} {X Y : ℤ} {D : ℤ → ℤ → ℤ} {c t u v : ℤ} {ms : List (ℤ × ℤ × ℤ)}

theorem sweepS_cons (m : ℤ × ℤ × ℤ) : (sweepS F a (m :: ms) c u v).val =
    match F.strip a c m.1 u v with
    | none => (sweepS F a ms (m.1 + 1) (nextU u v m.2.1) (nextV u v m.2.1 m.2.2)).val
    | some b => b :: (sweepS F a ms (m.1 + 1) (nextU u v m.2.1) (nextV u v m.2.1 m.2.2)).val := by
  simp only [sweepS, val_bind]
  cases F.strip a c m.1 u v <;> rfl

theorem sweepS_cost (F : Frame) (a : Option ℤ) (ms : List (ℤ × ℤ × ℤ)) (c u v : ℤ) : (sweepS F a ms c u v).cost = ms.length + 1 := by
  induction ms generalizing c u v with
  | nil => rfl
  | cons m ms ih =>
    simp only [sweepS, cost_bind, cost_tick, List.length_cons]
    cases F.strip a c m.1 u v <;> simp only [cost_pure, ih] <;> omega

theorem sweepS_length (F : Frame) (a : Option ℤ) (ms : List (ℤ × ℤ × ℤ)) (c u v : ℤ) : (sweepS F a ms c u v).val.length ≤ ms.length := by
  induction ms generalizing c u v with
  | nil => exact le_rfl
  | cons m ms ih =>
    rw [sweepS_cons]
    have := ih (m.1 + 1) (nextU u v m.2.1) (nextV u v m.2.1 m.2.2)
    cases F.strip a c m.1 u v <;> simp only [List.length_cons] <;> omega

/-- In some column the row of `x` gains, and the row of `x - 1` does not. -/
def Edge (F : Frame) (D : ℤ → ℤ → ℤ) (x : ℤ) : Prop :=
  (-F.U < x ∧ x ≤ F.U) ∧ ∃ t, IsV F.X F.Y t ∧ D (F.key x) t = 1 ∧ D (F.key (x - 1)) t = 0

structure Swept (F : Frame) (a : Option ℤ) (D : ℤ → ℤ → ℤ) (c : ℤ) (bs : List Band) : Prop where
  covers : ∀ i j, -F.U ≤ j → i ≤ F.U → (∀ x ∈ a, x ≤ i) → c ≤ F.key (F.clamp j) - F.X →
    (D (F.key (F.clamp i)) (F.key (F.clamp j) - F.X) = 1 ↔ ∃ b ∈ bs, b.Col j ∧ b.Row i)
  order : bs.Pairwise fun b b' => ∃ x ∈ b.c1, x < b'.c0
  each : ∀ b ∈ bs, (F.ceil (c + F.X) ≤ b.c0 ∧ -F.U ≤ b.c0 ∧ b.c0 ≤ F.U) ∧ (b.r0 = none → a = none) ∧
    ∀ x ∈ b.r0, a = some x ∨ ((∀ y ∈ a, y < x) ∧ Edge F D x)
  top : ∀ b ∈ bs, b.r1 ≤ F.U

theorem row_valid (hM : 0 ≤ F.M) (hU : 0 ≤ F.U) (i : ℤ) : 0 ≤ F.key (F.clamp i) ∧ F.key (F.clamp i) ≤ F.Y :=
  ⟨key_nonneg hM (clamp_range hU i).1, key_le_top hM (clamp_range hU i).2⟩

theorem ceil_mono (hM : 0 ≤ F.M) {x y : ℤ} (h : x ≤ y) : F.ceil x ≤ F.ceil y := by
  have := (ceil_le hM y (F.ceil y)).1 le_rfl
  exact (ceil_le hM x _).2 (h.trans this)

theorem sweep_spec (hM : 0 ≤ F.M) (hU : 0 ≤ F.U) (G : Gain F.X F.Y D) : ∀ (ms : List (ℤ × ℤ × ℤ)) (c u v : ℤ), -F.X ≤ c → c ≤ F.Y →
    IsE F.X F.Y u → IsE F.X F.Y v → Stretch F.X F.Y D c u v → Turns F.X F.Y D c ms → Swept F a D c (sweepS F a ms c u v).val := by
  have hX : 0 ≤ F.X := by unfold Frame.X; omega
  intro ms
  induction ms with
  | nil =>
    intro c u v h1 h2 _ _ _ T
    refine ⟨fun i j _ _ _ hc => ?_, List.Pairwise.nil, by simp [sweepS], by simp [sweepS]⟩
    have r := row_valid hM hU i; have q := row_valid hM hU j
    have hs : IsV F.X F.Y (F.key (F.clamp i)) := ⟨by omega, r.2⟩
    have e := still T hc (by omega : F.key (F.clamp j) - F.X ≤ F.Y) le_rfl (by simp) hs
    rw [← e, G.last _ hs]
    simp [sweepS]
  | cons m ms ih =>
    intro c u v h1 h2 hu hv S T
    obtain ⟨⟨m1, m2⟩, m3, m4, m5, m6⟩ := T.mem m List.mem_cons_self
    have first : ∀ x ∈ m :: ms, m.1 ≤ x.1 := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact ((List.pairwise_cons.1 T.up).1 x hx).le
    have S' : ∀ t, c ≤ t → t ≤ m.1 → Stretch F.X F.Y D t u v := fun t a b s hs =>
      (still T le_rfl a (by omega) (fun x hx _ => b.trans (first x hx)) hs).trans (S s hs)
    have next := ih (m.1 + 1) (nextU u v m.2.1) (nextV u v m.2.1 m.2.2) (by omega) (by omega) (by unfold nextU; split_ifs <;> assumption)
      (by unfold nextV; split_ifs <;> assumption) (stretch_next G ⟨by omega, by omega⟩ (S' _ m1 le_rfl) hu m3 m5 m6) T.tail
    rw [sweepS_cons]
    generalize (sweepS F a ms (m.1 + 1) (nextU u v m.2.1) (nextV u v m.2.1 m.2.2)).val = bs at next
    have mono : F.ceil (c + F.X) ≤ F.ceil (m.1 + 1 + F.X) := ceil_mono hM (by omega)
    have cov : ∀ i j, -F.U ≤ j → i ≤ F.U → (∀ x ∈ a, x ≤ i) → c ≤ F.key (F.clamp j) - F.X →
        (D (F.key (F.clamp i)) (F.key (F.clamp j) - F.X) = 1 ↔
          (∃ b ∈ F.strip a c m.1 u v, b.Col j ∧ b.Row i) ∨ ∃ b ∈ bs, b.Col j ∧ b.Row i) := fun i j hj hi ha hc => by
      have r := row_valid hM hU i
      rw [strip_spec hM hU hj hi ha hc]
      by_cases le : F.key (F.clamp j) - F.X ≤ m.1
      · rw [(S' _ hc le).iff ⟨by omega, r.2⟩]
        have no : ¬ ∃ b ∈ bs, b.Col j ∧ b.Row i := by
          rintro ⟨b, hb, col, _⟩
          have h := (next.each b hb).1
          have := (ceil_le hM (m.1 + 1 + F.X) (F.clamp j)).1 (h.1.trans (by have := col.1; unfold Frame.clamp; omega))
          omega
        simp [le, no]
      · rw [next.covers i j hj hi ha (by omega)]; simp [le]
    have old : ∀ b ∈ bs, (F.ceil (c + F.X) ≤ b.c0 ∧ -F.U ≤ b.c0 ∧ b.c0 ≤ F.U) ∧ (b.r0 = none → a = none) ∧
        ∀ x ∈ b.r0, a = some x ∨ ((∀ y ∈ a, y < x) ∧ Edge F D x) := fun b hb =>
      ⟨⟨mono.trans (next.each b hb).1.1, (next.each b hb).1.2⟩, (next.each b hb).2⟩
    cases hb : F.strip a c m.1 u v with
    | none =>
      rw [hb] at cov
      exact ⟨fun i j hj hi ha hc => by simpa using cov i j hj hi ha hc, next.order, old, next.top⟩
    | some b =>
      rw [hb] at cov
      obtain ⟨r1, r2, r3, r4⟩ := strip_row hM (Option.mem_def.2 hb)
      refine ⟨fun i j hj hi ha hc => ?_, List.pairwise_cons.2 ⟨fun b' hb' => r2 _ (next.each b' hb').1.1 (next.each b' hb').1.2.2, next.order⟩, ?_,
        fun b' hb' => (List.mem_cons.1 hb').elim (fun e => e ▸ strip_top (Option.mem_def.2 hb)) (next.top b')⟩
      · rw [cov i j hj hi ha hc]; simp
      · intro b' hb'
        rcases List.mem_cons.1 hb' with rfl | hb'
        · refine ⟨r1, r3, fun x hx => (r4 x hx).imp id ?_⟩
          rintro ⟨p1, p2, p3, p4, p5⟩
          have n1 := key_nonneg hM (F := F) (i := x) (by omega)
          have n2 := key_nonneg hM (F := F) (i := x - 1) (by omega)
          have n3 := key_nonneg hM (F := F) (i := b'.c0) r1.2.1
          have n4 := key_le_top hM (F := F) p2.2
          have n5 := key_le_top hM (F := F) (i := x - 1) (by omega)
          have n6 := key_le_top hM (F := F) r1.2.2
          have St := S' _ p3.1 p3.2
          have v2 : IsV F.X F.Y (F.key (x - 1)) := ⟨by omega, n5⟩
          have tv : IsV F.X F.Y (F.key b'.c0 - F.X) := ⟨by omega, by omega⟩
          exact ⟨p1, p2, _, tv, (St.iff ⟨by omega, n4⟩).2 p4, (G.unit _ _ v2 tv).resolve_right fun h => by have := (St.iff v2).1 h; omega⟩
        · exact old b' hb'

end K9

end DynLIS.CubeBlock
