import RangeLIS.Curve.KSizeHighKept
import RangeLIS.Curve.KBirthList

/-!
# The size of the stored numbers, high cells 5: an adoption of one leg

**Paper:** `sec:formal`, "The size of the numbers".

**`adopt_kept`**: if the runs of all passages of this adoption have at most `ℓ` pieces with values up to `w`, and `r ℓ w ≤ U` for `r` names, the leg keeps its bounds, with one version more.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log rectsA rectsC)

variable {A : Maker} {F : Flank A} {B H U : ℤ} {t : ℕ}

/-- The names of the leg. -/
theorem names_in (F : Flank A) : (∀ i ∈ F.namesT.val, F.n₀ ≤ i ∧ i ≤ F.n₁) ∧ F.namesT.val.length = (F.n₁ + 1 - F.n₀).toNat := by
  have h := countT_spec (F.n₁ + 1 - F.n₀).toNat F.n₀
  exact ⟨fun i hi => by have := (h.2.1 i).1 hi; omega, h.2.2.1⟩

/-- A list of changes: `M` for the places, `w` for the values. -/
def linesIn (M w : ℤ) (V : List Shift) : Prop := ∀ v ∈ V, |v.1| ≤ M ∧ |v.2.1| ≤ M ∧ |v.2.2.1| ≤ M ∧ |v.2.2.2| ≤ w

/-- **The index of the changes of the first leg.** -/
theorem index_one {r₀ r₁ c₀ c₁ w : ℤ} (h : (|r₀| ≤ H ∧ |r₁| ≤ H) ∧ |c₀| ≤ H ∧ |c₁| ≤ H) {V : List Shift} {M : ℤ} (hV : linesIn M w V) :
    Sized (2 * H + 4 * (V.length * w) + 8 * V.length + 5) (indexN (do let R ← rectsA V; rectsT r₀ r₁ c₀ c₁ R).val) := by
  have e : (rectsA V).val.length = V.length := by simp [rectsA]
  have b := weight_le (w := w) (L := (rectsA V).val) fun r hr => by
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ V, ((⟨v.2.1, v.2.2.1, v.1, v.1⟩, v.2.2.2) : Rect) = r := by simpa [rectsA] using hr
    exact (hV v hv).2.2.2
  have k := rects_in h (rectsA V).val
  rw [e] at b k
  simp only [val_bind]
  exact k.mono (by omega)

theorem index_two {r₀ r₁ c₀ c₁ w : ℤ} (h : (|r₀| ≤ H ∧ |r₁| ≤ H) ∧ |c₀| ≤ H ∧ |c₁| ≤ H) {V : List Shift} {M : ℤ} (hV : linesIn M w V) :
    Sized (2 * H + 4 * (V.length * w) + 8 * V.length + 5) (indexN (do let R ← rectsC V; rectsT r₀ r₁ c₀ c₁ R).val) := by
  have e : (rectsC V).val.length = V.length := by simp [rectsC]
  have b := weight_le (w := w) (L := (rectsC V).val) fun r hr => by
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ V, ((⟨v.1, v.1, v.2.1, v.2.2.1⟩, v.2.2.2) : Rect) = r := by simpa [rectsC] using hr
    exact (hV v hv).2.2.2
  have k := rects_in h (rectsC V).val
  rw [e] at b k
  simp only [val_bind]
  exact k.mono (by omega)

/-- The top of a log after a new version. -/
theorem push_top {α : Type} {n : ℕ} {L : Log α} {date : ℕ → ℕ} {ver : ℕ → α} (h : L.Is n date ver) (hs : L.size + 1 ≤ n) (D : ℕ) (x : α) : (L.push D x).val.top.val = some x := by
  obtain ⟨-, -, F, f1, f2⟩ := h
  have p := (((RangeLIS.BelowHalf.Store.tableGood.2 (ℕ × α) n 0 n (by omega) (by omega)).2 L.tab F f1 (L.size + 1 : ℕ) (by omega) (by exact_mod_cast hs)).2 (D, x)).1
  have g := (((RangeLIS.BelowHalf.Store.tableGood.2 (ℕ × α) n 0 n (by omega) (by omega)).2 _ _ p (L.size + 1 : ℕ) (by omega) (by exact_mod_cast hs)).1).1
  rw [if_pos rfl] at g
  have e : (L.push D x).val.top.val = ((L.tab.put (L.size + 1 : ℕ) (D, x)).val.get (L.size + 1 : ℕ)).val.map Prod.snd := rfl
  rw [e, g]; rfl

/-- **An adoption of one leg.** -/
theorem adopt_kept (h : Kept B H U t F) {b D : ℕ} (hD : D ≤ t) {f : ℤ → Piece → Shift} {ix : List Shift → Steps RectIndex} {w M : ℤ} {ℓ : ℕ} {n : ℕ} {dt : ℕ → ℕ} {ver : ℕ → Ver}
    (hL : F.log.Is n dt ver) (hs : F.log.size + 1 ≤ n) (hc : F.c₀ ≤ F.c₁) (hw : 0 ≤ w ∧ 0 ≤ H)
    (pass : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ∀ L ∈ (F.passT b (F.sinceT D).val D i).val, L.length ≤ ℓ ∧ ∀ r ∈ L, |r.2.2| ≤ w)
    (hU : ((F.n₁ + 1 - F.n₀).toNat : ℤ) * (ℓ * w) ≤ U) (hB : 2 * H + 2 * (n * U) + 3 ≤ B) (hM : M ≤ B ∧ w ≤ B)
    (hf : ∀ i (q : Piece), F.n₀ ≤ i → i ≤ F.n₁ → (F.c₀ ≤ q.1 ∧ q.1 ≤ F.c₁) → (F.c₀ ≤ q.2.1 ∧ q.2.1 ≤ F.c₁) → |(f i q).1| ≤ M ∧ |(f i q).2.1| ≤ M ∧ |(f i q).2.2.1| ≤ M ∧ (f i q).2.2.2 = q.2.2)
    (hix : ∀ V : List Shift, V.length ≤ (F.n₁ + 1 - F.n₀).toNat * ℓ → linesIn M w V → Sized B (indexN (ix V).val)) (hi : ∀ r ∈ F.net.roles, (r.id : ℤ) ≤ F.kids.hi) :
    Kept B H U t (F.adoptT b D f ix).val := by
  obtain ⟨v, v1, v2⟩ := h.top
  obtain ⟨n1, n2⟩ := names_in F
  have hp : ∀ i ∈ F.namesT.val, ∀ L ∈ (F.passT b (F.sinceT D).val D i).val, L.length ≤ ℓ ∧ ∀ r ∈ L, |r.2.2| ≤ w := fun i hi => pass i (n1 i hi).1 (n1 i hi).2
  have lw : 0 ≤ (ℓ : ℤ) * w := mul_nonneg (by positivity) hw.1
  have U0 : 0 ≤ U := (mul_nonneg (by positivity) lw).trans hU
  obtain ⟨m1, m2⟩ := moves_in (U := ℓ * w) lw F.namesT.val v.prof (fun i hi L hL => by
    obtain ⟨a, b⟩ := hp i hi L hL
    exact (wsum_le b).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast a) hw.1)) v2
  rw [n2] at m1
  have m1 := m1.mono (show _ ≤ ((F.log.size + 1 : ℕ) : ℤ) * U by push_cast; rw [add_mul, one_mul]; omega)
  obtain ⟨f1, f2⟩ := final_in (F := F) (f := f) (w := w) (ℓ := ℓ) hc (F.movesT b (F.sinceT D).val D F.namesT.val v.prof).val.2 (by
    rw [m2]
    intro x hx L hL
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hp i hi L hL)
  rw [m2, List.length_map, n2] at f2
  have lines : linesIn M w (F.finalT f (F.movesT b (F.sinceT D).val D F.namesT.val v.prof).val.2).val := fun x hx => by
    obtain ⟨y, hy, q, rfl, q1, q2, q3⟩ := f1 x hx
    rw [m2] at hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    obtain ⟨g1, g2, g3, g4⟩ := hf i q (n1 i hi).1 (n1 i hi).2 q1 q2
    exact ⟨g1, g2, g3, by rw [g4]; exact q3⟩
  have small : ((F.log.size + 1 : ℕ) : ℤ) * U ≤ n * U := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) U0
  set x : Ver := ⟨(F.movesT b (F.sinceT D).val D F.namesT.val v.prof).val.1, (F.finalT f (F.movesT b (F.sinceT D).val D F.namesT.val v.prof).val.2).val,
    some (ix (F.finalT f (F.movesT b (F.sinceT D).val D F.namesT.val v.prof).val.2).val).val⟩ with hx
  have vx : verIn B x := by
    refine ⟨m1.imp fun P k X hX => ((k X hX).sized hw.2).mono (by omega), fun y hy => ?_, fun X hX => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := lines y hy
      exact ⟨a1.trans hM.1, a2.trans hM.1, a3.trans hM.1, a4.trans hM.2⟩
    · obtain rfl := Option.mem_some_iff.1 hX
      exact hix _ (by rw [m2]; exact f2) lines
  have ev : ∃ S, (F.adoptT b D f ix).val = { F with log := (F.log.push D x).val, kids := (Flank.exposesT { F with log := (F.log.push D x).val } D S (rolesT F.net []).val F.kids).val } := by
    simp only [Flank.adoptT, val_bind, v1, val_pure]
    exact ⟨_, rfl⟩
  obtain ⟨S, ev⟩ := ev
  rw [ev]
  have rl : (rolesT F.net []).val = F.net.roles := by have := (rolesT_spec F.net []).1; rwa [List.append_nil] at this
  refine ⟨h.src, h.base, h.ways, ?_, h.log.push hD vx, ⟨x, push_top hL hs D x, m1⟩, h.evs⟩
  rw [rl]
  exact exposes_filed D S _ _ h.kids fun r hr => ⟨hr, hi r hr⟩

end RangeLIS.Curve.Size.High
