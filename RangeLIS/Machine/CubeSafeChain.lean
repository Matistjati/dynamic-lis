import RangeLIS.Machine.CubeSafeTree

/-!
# The conditions of the outer layers, 3: the start of `Slow` and of `Space`, for abstract blocks

`Slow.startS` goes through the blocks from left to right and builds each of them; `Space.startS` starts one such chain and orders the next one. Here a block is any structure `O`, and the domain of its operation `build` any predicate `D₂`.

`slowStart_upto`, `spaceStart_upto`: `Safe` holds if all numbers up to an explicit bound fit, and if each block satisfies `BlockStart`: its `build` is asked inside `D₂`, and building it once more costs at most `lim` steps (for the job that is ordered).

NOT said: that `BlockStart` holds. For the blocks of `cubeSpace` it is proved in `CubeStartSafe.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps DynLIS.CubeOuter WaveLIS DirectLIS
open DynLIS.CubeOuter.O7 (bd readS TailOk strip)
open DynLIS.CubeOuter.Slow (Row cellsOf)
open DynLIS.CubeOuter (Price)
open C.DynLIS.CubeOuter C.RangeLIS

variable {σ : Setting} {X : ℕ} {β : Type} {M R : ℕ} {O : O7.Blocks β M R} {ω : Tape (Shared.Scale M) R} {a : DynLIS.Arr} {N B d k : ℕ} {t : Ordnode ℤ}
  {D₀ Dω : Shared.Scale M → Fin R → Prop} {D₁ : ℤ → Prop} {D₂ : ℕ → ℤ → ℤ → Tape (Shared.Scale M) R → (ℤ → Run ℤ) → List Point → Prop} {D₃ : ℤ → Prop} {D₄ : ℕ → ℤ → ℤ → β → (ℤ → Run ℤ) → ℤ → Prop}
  {D₅ : ℕ → ℤ → ℤ → β → ℤ → Prop} {D₆ : (ℤ → Run Bool) → Prop} {D₇ D₈ : ℤ → Prop} {D₉ : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → Prop} {E₀ : ℕ → ℤ → ℤ → β → ℤ → Prop}
  {E₁ : (ℤ → Run Bool) → Prop} {E₂ : ℤ → Prop} {E₃ : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → Point → Bool → Prop}

/-- **What the start needs from block `k`**, if `t` holds the tails before it. -/
structure BlockStart (σ : Setting) (O : O7.Blocks β M R) (ω : Tape (Shared.Scale M) R) (D₂ : ℕ → ℤ → ℤ → Tape (Shared.Scale M) R → (ℤ → Run ℤ) → List Point → Prop) (a : DynLIS.Arr) (N B d k : ℕ)
    (t : Ordnode ℤ) : Prop where
  build : D₂ (N + M + B + 3) (bd N M k) (bd N M (k + 1)) ω (readS t) (strip a (bd N M k) (bd N M (k + 1)))
  cost : ∀ row, Row.Is d row (k * M) (cellsOf a ((k + 1) * M)) → (Slow.makeS O ω N B k row t).cost ≤ σ.lim

/-- All numbers that the chain makes at the start are at most `X`. -/
structure ChainRoom (σ : Setting) (X : ℕ) (a : DynLIS.Arr) (N M B d : ℕ) : Prop where
  upto : σ.Upto X
  size : 4 * (N + M) + B + 2 ^ d + 4 ≤ X
  len : a.length = N
  pos : 1 ≤ M
  deep : M ≤ 2 ^ d

namespace ChainRoom

variable (S : ChainRoom σ X a N M B d)
include S

theorem room : 4 * (N + M) + B + 4 ≤ X ∧ 4 * (N + M) + B + 2 ^ d + 4 ≤ X ∧ 0 < 2 ^ d := ⟨by have := S.size; have := Nat.two_pow_pos d; omega, S.size, Nat.two_pow_pos d⟩

omit S in
theorem cell (hk : k ≤ N / M) : k * M ≤ N := (Nat.mul_le_mul_right M hk).trans (Nat.div_mul_le_self N M)

omit S in
theorem cell' (hk : k ≤ N / M) : (k + 1) * M ≤ N + M := by have := cell hk; rw [add_one_mul]; omega

theorem num (hk : k ≤ N / M) : k ≤ N := (Nat.le_mul_of_pos_right k S.pos).trans (cell hk)

theorem block (hk : k ≤ N / M) : O7.blockOf.Safe σ β M R O N B k D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ := by
  have h := S.upto; have s := S.room; have h1 := cell hk; have h2 := cell' hk; have h3 := S.num hk
  exact ⟨h.nat (by omega), h.nat (by omega), h.nat (by omega), bd_upto h (by omega), h.nat (by omega), bd_upto h (by omega)⟩

theorem read (ht : TailOk a (bd N M k) t) (i : ℤ) : O7.readS.Safe σ t i := by
  have := ht.size; have := S.room; have := S.len
  exact TreeSafe.rankS_safe (N := N) ((show 4 * N + 4 ≤ X by omega).trans S.upto) i ht.valid.sz (by omega)

theorem list (hk : k ≤ N / M) {row : Row} (hr : Row.Is d row (k * M) (cellsOf a ((k + 1) * M))) : Slow.listS.Safe σ row (k * M) [] :=
  listS_upto S.upto hr (by have := S.room; have := cell hk; omega)

theorem points {row : Row} (hr : Row.Is d row (k * M) (cellsOf a ((k + 1) * M))) : (Slow.listS row (k * M) []).val = strip a (bd N M k) (bd N M (k + 1)) := by
  rw [Slow.row_points S.deep hr, S.len]

/-- The job that builds block `k` again. -/
theorem order (hD : ∀ x y, D₀ x y → Dω x y) (hk : k ≤ N / M) (ht : TailOk a (bd N M k) t) (hb : BlockStart σ O ω D₂ a N B d k t) {row : Row} (hr : Row.Is d row (k * M) (cellsOf a ((k + 1) * M))) :
    Slow.orderS.Safe σ β M R O ω N B k row t D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ Dω := by
  refine ⟨⟨S.upto.nat ?_, S.list hk hr, S.block hk, hD, fun _ _ _ x _ => S.read ht x, ?_⟩, hb.cost row hr⟩
  · have := S.room; have := cell hk; omega
  · rintro _ rfl
    rw [S.points hr]; exact hb.build

theorem next (ht : TailOk a (bd N M k) t) : TailOk a (bd N M (k + 1)) (SqrtAlg.replayS ((strip a (bd N M k) (bd N M (k + 1))).map Prod.snd) t []).val.1 := by
  have hl := O7.strip_length (a := a) (M := M) (k := k)
  rw [S.len] at hl
  exact (O7.replay_ok' (n := N) ht (O7.bd_step N M k).1 hl S.len.le).1

theorem blocks (hD : ∀ x y, D₀ x y → Dω x y) (hb : ∀ k ≤ N / M, ∀ t, TailOk a (bd N M k) t → BlockStart σ O ω D₂ a N B d k t) {cnt : ℕ} (hk : k + cnt ≤ N / M + 1) (ht : TailOk a (bd N M k) t) :
    Slow.blocksS.Safe σ β M R O ω B d (2 ^ d) a.toArray cnt k t D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ Dω := by
  refine ⟨fun B' d' w cells cnt k t => B' = B ∧ d' = d ∧ w = 2 ^ d ∧ cells = a.toArray ∧ k + cnt ≤ N / M + 1 ∧ TailOk a (bd N M k) t, ⟨rfl, rfl, rfl, rfl, hk, ht⟩, ?_⟩
  rintro B' d' _ _ cnt k t ⟨e1, e2, rfl, rfl, hk, ht⟩
  subst e1 e2
  have h := S.upto; have s := S.room
  have e : a.toArray.size = N := by simpa using S.len
  have hr := (Slow.rowS_ok a ((k + 1) * M) d' (k * M)).1
  have le : ∀ {x}, cnt = x + 1 → k ≤ N / M := by omega
  have f1 : ∀ {x}, cnt = x + 1 → k * M ≤ N ∧ (k + 1) * M ≤ N + M ∧ k ≤ N := fun e => ⟨cell (le e), cell' (le e), S.num (le e)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ q; have := f1 q; exact h.nat (by omega)
  · intro _ q; have := f1 q; exact h.nat (by omega)
  · intro _ q; have := f1 q; exact h.nat (by omega)
  · intro _ q; have := f1 q; exact rowS_upto h (by omega)
  · intro _ q; have := f1 q; exact h.nat (by omega)
  · rintro _ q _ rfl; exact S.list (le q) hr
  · intro _ q; rw [e]; exact S.block (le q)
  · intro _ _; exact hD
  · intro _ _ _ _ _ x _; exact S.read ht x
  · rintro _ q _ rfl _ rfl; rw [e, S.points hr]; exact (hb k (le q) t ht).build
  · rintro _ _ _ rfl _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro _ _ _ rfl _ rfl _ rfl
    rw [S.points hr, val_mapL]
    have h1 := ht.size
    have h2 := O7.strip_length (a := a) (M := M) (k := k)
    have h3 := S.len
    rw [h3] at h2
    exact TreeSafe.replayS_safe (N := N + M) ((show 4 * (N + M) + 4 ≤ X by omega).trans h) ht.valid (by rw [List.length_map]; omega)
  · rintro _ q _ rfl _ rfl _ rfl _ rfl
    rw [S.points hr, val_mapL]
    exact ⟨rfl, rfl, rfl, rfl, by omega, S.next ht⟩
  · intro _ q; have := f1 q; exact h.nat (by omega)
  · rintro _ q _ rfl; rw [e]; exact S.order hD (le q) ht (hb k (le q) t ht) hr

end ChainRoom

/-- **The start of `Slow`.** -/
theorem slowStart_upto (S : ChainRoom σ X a N M B (Nat.log 2 M + 1)) {K : Price} {c : ℕ} (hK : 1 ≤ K.c) (hE : K.c * (Nat.log 2 (N + M + B + 3 + 2) + 1) ^ K.e * ((R + 1) * (R + 1) * (c + 1)) ≤ X)
    (hD : ∀ x y, D₀ x y → Dω x y) (hb : ∀ k ≤ N / M, ∀ t, TailOk a (bd N M k) t → BlockStart σ O ω D₂ a N B (Nat.log 2 M + 1) k t) :
    Slow.startS.Safe σ β M R O K c B ω a D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ Dω := by
  have h := S.upto; have s := S.room
  have e : (toArrayL a).val.size = N := by simpa using S.len
  have l1 : Nat.log 2 M ≤ M := Nat.log_le_self _ _
  have l2 : N / M ≤ N := Nat.div_le_self _ _
  have l3 : Nat.log 2 (N + M + B + 3 + 2) < N + M + B + 3 + 2 := Nat.log_lt_self 2 (by omega)
  have l4 : 1 ≤ 2 ^ (Nat.log 2 M + 1) := Nat.one_le_two_pow
  have pos := S.pos
  have hl := (SqrtAlg.log2S_spec M).1
  refine ⟨?_, ?_, ?_, ?_, log2S_upto h (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; rw [e]; exact h.nat (by omega)
  · rintro _ rfl; rw [e]; exact h.nat (by omega)
  · rintro _ rfl; rw [e]; exact h.nat (by omega)
  · rintro _ rfl; rw [e]; exact slowBudget_upto h hK (by omega) (by omega) hE
  · rintro _ rfl; rw [hl]; exact h.nat (by omega)
  · rintro _ rfl; rw [hl]; exact powS_upto h (by norm_num) (by omega)
  · rintro _ rfl; rw [hl]; exact h.nat (by omega)
  · rintro _ rfl; rw [e]; exact h.nat (by omega)
  · rintro _ rfl _ rfl _ rfl
    rw [e, hl, (Slow.powS_ok _ _).1]
    exact S.blocks hD hb (by omega) (O7.tailOk_nil (by rw [O7.bd_zero]; norm_num))
  · intros; exact mapL_safe σ fun _ _ => trivial
  · intros; exact mapL_safe σ fun _ _ => trivial

/-! ### The outer job -/

theorem cells_upto (h : σ.Upto X) {A : Array (Option ℤ)} {i cnt : ℕ} (hi : i + cnt ≤ X) : Renew.cells.Safe σ A i cnt :=
  ⟨fun _ i cnt => i + cnt ≤ X, hi, fun _ i cnt hi => ⟨fun _ e => by omega, fun _ e => h.nat (by omega)⟩⟩

/-- **The start of `Space`**, for any chain `O` below it: the chain is started on the array, and once more by the job that is ordered, on the same array. -/
theorem spaceStart_upto {γ : Type} {O : ChainOps γ M R} {F₀ F₂ Fω : Shared.Scale M → Fin R → Prop} {F₁ : ℕ → Tape (Shared.Scale M) R → DynLIS.Arr → Prop} {F₃ : Tape (Shared.Scale M) R → γ → Op → Prop}
    (h : σ.Upto X) {Q : Price} {c : ℕ} (hQ : 1 ≤ Q.c) (hn : 2 * (a.length + M) + B + 5 ≤ X)
    (hE : (Q.c * (Nat.log 2 (a.length + M + B + 3 + 2) + 1) ^ Q.e * ((R + 1) * (c + 1)) + 4) * (a.length / M + 2) ≤ X) (hF : ∀ x y, F₀ x y → Fω x y) (start : F₁ B ω a)
    (cost : (Space.renewS O ω B a []).cost ≤ σ.lim) : Space.startS.Safe σ γ M R O Q c B ω a F₀ F₁ F₂ F₃ Fω := by
  have l3 : Nat.log 2 (a.length + M + B + 3 + 2) < a.length + M + B + 3 + 2 := Nat.log_lt_self 2 (by omega)
  refine ⟨lenL_safe σ ((show a.length ≤ X by omega).trans h), ?_, hF, start, h.nat (by omega), ⟨?_, hF, ?_⟩, cost⟩
  · rintro _ rfl; exact spaceBudget_upto h hQ (by rw [val_lenL]; omega) (by rw [val_lenL]; omega) (by rw [val_lenL]; exact hE)
  · rintro _ rfl _ rfl
    exact cells_upto h (by simp [Space.writesS]; omega)
  · rintro _ rfl _ rfl _ rfl
    have : (Space.writesS [] (toArrayL a).val).val = a.toArray := rfl
    rw [this, RangeLIS.Renew.cells_all]
    exact start

end RangeLIS.Machine
