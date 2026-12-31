import RangeLIS.Machine.CubeSafeChain
import RangeLIS.Machine.CubeJobs
import RangeLIS.CubeOuter.SizeAsk
import RangeLIS.Machine.BlocksSafeStore

/-!
# The conditions of the outer layers, 5: what an assignment of `Slow` needs from its blocks

A block is any structure `O`, and the domains of its operations are any predicates (`D₂` build, `D₉` external, `E₃` event; `D₅`, `E₀`: where the search asks its test).

`BlocksSafe.Chain`: every operation of a block may be called where the chain calls it. `F` is the invariant of the size theorems (`Words.Clocked`), so this holds or fails for every tape.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps DynLIS.CubeOuter WaveLIS DirectLIS
open DynLIS.CubeOuter.O7 (bd readS findS TailOk strip)
open DynLIS.CubeOuter.Words (Clocked Okay Tails)
open DynLIS.CubeOuter.Slow (Row cellsOf Job Item Stage JobOk)
open DynLIS.CubeOuter.Words (JobFine ItemFine)
open C.DynLIS.CubeOuter C.RangeLIS

/-- **What the chain needs from its blocks**, for `N` cells, values up to `b`, at most `T` changes of a copy. -/
structure BlocksSafe.Chain (σ : Setting) {β : Type} {M R : ℕ} (O : O7.Blocks β M R) (ω : Tape (Shared.Scale M) R) (T N b : ℕ) (F : ℕ → Grid → ℕ → β → Prop)
    (D₂ : ℕ → ℤ → ℤ → Tape (Shared.Scale M) R → (ℤ → Run ℤ) → List Point → Prop) (D₅ : ℕ → ℤ → ℤ → β → ℤ → Prop) (D₉ : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → Prop)
    (E₀ : ℕ → ℤ → ℤ → β → ℤ → Prop) (E₃ : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → Point → Bool → Prop) : Prop where
  clocked : Clocked O T N b F
  test₁ : ∀ n l r s (i : ℤ), |i| ≤ b → D₅ n l r s i
  test₂ : ∀ n l r s (i : ℤ), |i| ≤ b → E₀ n l r s i
  build : ∀ k (a : DynLIS.Arr) t, Okay N b a → Tails b t → D₂ (N + M + b + 3) (bd N M k) (bd N M (k + 1)) ω (readS t) (strip a (bd N M k) (bd N M (k + 1)))
  external : ∀ {k X j s} t t' I, F k X j s → j ≤ T → Tails b t → Tails b t' → Words.jump b I → D₉ (N + M + b + 3) (bd N M k) (bd N M (k + 1)) s (findS b) (readS t) (readS t') I
  event : ∀ {k X X' j s} t (z : Point) add, F k X j s → j < T → Tails b t → |z.2| ≤ b → Edit add X X' z (bd N M k) (bd N M (k + 1)) →
    E₃ (N + M + b + 3) (bd N M k) (bd N M (k + 1)) s (findS b) (readS t) z add

variable {σ : Setting} {X : ℕ} {β : Type} {M R : ℕ} {O : O7.Blocks β M R} {ω : Tape (Shared.Scale M) R} {a : DynLIS.Arr} {T N b d k : ℕ} {t t' : Ordnode ℤ} {F : ℕ → Grid → ℕ → β → Prop}
  {D₀ Dω : Shared.Scale M → Fin R → Prop} {D₁ : ℤ → Prop} {D₂ : ℕ → ℤ → ℤ → Tape (Shared.Scale M) R → (ℤ → Run ℤ) → List Point → Prop} {D₃ : ℤ → Prop} {D₄ : ℕ → ℤ → ℤ → β → (ℤ → Run ℤ) → ℤ → Prop}
  {D₅ : ℕ → ℤ → ℤ → β → ℤ → Prop} {D₆ : (ℤ → Run Bool) → Prop} {D₇ D₈ : ℤ → Prop} {D₉ : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → Prop} {E₀ : ℕ → ℤ → ℤ → β → ℤ → Prop}
  {E₁ : (ℤ → Run Bool) → Prop} {E₂ : ℤ → Prop} {E₃ : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → Point → Bool → Prop}

/-- All numbers that the chain makes in an assignment are at most `X`. -/
structure ChainStep (σ : Setting) (X : ℕ) (a : DynLIS.Arr) (N M b d T : ℕ) : Prop extends ChainRoom σ X a N M b d where
  more : 8 * b + T + 2 * M + 8 ≤ X
  ht : 4 ≤ T

theorem ChainStep.move (S : ChainStep σ X a N M b d T) {a' : DynLIS.Arr} (h : a'.length = N) : ChainStep σ X a' N M b d T := ⟨⟨S.upto, S.size, h, S.pos, S.deep⟩, S.more, S.ht⟩

theorem look_safe (h : σ.Upto X) (hb : 2 * b + 1 ≤ X) {p : ℤ → Run Bool} {D : ℤ → Prop} (hD : ∀ i : ℤ, |i| ≤ b → D i) : O7.findS.Safe σ b p D := by
  have h1 : 2 * b + 1 ≤ 2 ^ (σ.L - 1) := hb.trans h
  exact BlocksSafe.first_safe (B := (b : ℤ)) (by unfold BlocksSafe.Top; exact_mod_cast h1) (by simp) (by simp) fun i h1 h2 => hD i (abs_le.2 ⟨h1, h2⟩)

namespace ChainStep

variable (S : ChainStep σ X a N M b d T) (C : BlocksSafe.Chain σ O ω T N b F D₂ D₅ D₉ E₀ E₃)
include S

theorem tree : 4 * (2 * b + 1) + 4 ≤ 2 ^ (σ.L - 1) := (show 4 * (2 * b + 1) + 4 ≤ X by have := S.more; omega).trans S.upto

theorem reader (ht : Tails b t) (i : ℤ) : O7.readS.Safe σ t i := TreeSafe.rankS_safe (N := 2 * b + 1) S.tree i ht.valid.sz ht.size

include C

/-! ### One event at one copy -/

theorem apply_inner (hk : k ≤ N / M) {Y Y' : Grid} {j : ℕ} {s : β} (h : F k Y j s) (hj : j < T) (ht : Tails b t) {x : ℕ} {v : ℤ} (hv : |v| ≤ b) {add : Bool} (st : Edit add Y Y' ((x : ℤ), v) (bd N M k) (bd N M (k + 1))) :
    Slow.applyS.Safe σ β M R O N b k (.inner t x v add) s D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ := by
  have more := S.more
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; exact S.block hk
  · intros; exact look_safe S.upto (by omega) fun i hi => C.test₂ _ _ _ _ _ hi
  · rintro _ _ _ _ e _ _ _ i _; cases e; exact S.reader ht i
  · rintro _ _ _ _ e; cases e; exact C.event t _ _ h hj ht hv st
  all_goals (intro _ _ _ _ e; cases e)

theorem apply_outer (hk : k ≤ N / M) {Y : Grid} {j : ℕ} {s : β} (h : F k Y j s) (hj : j ≤ T) (ht : Tails b t) (ht' : Tails b t') {I : Jump} (hI : Words.jump b I) {add : Bool} :
    Slow.applyS.Safe σ β M R O N b k (.outer t t' I add) s D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ := by
  have more := S.more
  have hi : Tails b (if add then t' else t) := by split_ifs; exacts [ht', ht]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4 (intro _ _ _ _ e; cases e)
  · intros; exact S.block hk
  · intros; exact look_safe S.upto (by omega) fun i hi => C.test₁ _ _ _ _ _ hi
  · rintro _ _ _ _ e _ _ _ i _; cases e; exact S.reader hi i
  · rintro _ _ _ _ e _ _ _ i _; cases e; exact S.reader ht' i
  · rintro _ _ _ _ e; cases e; exact C.external _ _ _ h hj hi ht' hI

/-! ### The rounds of a job -/

variable {P : β → Prop} {U E u j : ℕ} {Y : Grid} {J : Job β}

/-- One round. `U` is the price of a unit, and the job needs at most `u` units more. -/
theorem round_safe (hk : k ≤ N / M) (hj : j ≤ T) (h : JobFine (F k) N b (bd N M k) (bd N M (k + 1)) Y j J) (q : JobOk O T N b k U P J u) (hU : 2 ≤ U) (hu : u * U ≤ σ.lim) (hE : E ≤ σ.lim) :
    Slow.roundS.Safe σ β M R O N b k E J D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ := by
  have now : ∀ {x : Stage β}, J.now.take? = some x → J.now.result = x := fun {x} e => by
    unfold RangeLIS.Corridor.Later.take? at e
    split_ifs at e
    exact Option.some.inj e
  refine ⟨?_, ?_, hE⟩
  · intro x _ _ e es hb
    exact (Jobs.flip_cheap hU q hb x.st).trans hu
  · intro x hx e es hr
    refine ⟨?_, (Jobs.item_cheap q hx hr).trans hu⟩
    obtain ⟨⟨Y₀, j₀, h1, h2⟩, h3⟩ := h
    rw [now hx] at h1 h2 h3
    rw [hr] at h2 h3
    have he := h3 e (Or.inl List.mem_cons_self)
    cases e with
    | inner t x v add =>
      obtain ⟨hv, Y₁, st, p⟩ := h2
      have := p.le
      exact S.apply_inner C hk h1 (by omega) he.1 hv st
    | outer t t' I add =>
      have p : Words.Path b _ _ (es ++ J.back.reverse) Y₀ j₀ Y j := h2
      exact S.apply_outer C hk h1 (p.le.trans hj) he.1 he.2.1 he.2.2

theorem rounds_safe (hk : k ≤ N / M) (hj : j ≤ T) (h : JobFine (F k) N b (bd N M k) (bd N M (k + 1)) Y j J) (q : JobOk O T N b k U P J u) (hU : 2 ≤ U) (hu : u * U ≤ σ.lim) (hE : E ≤ σ.lim) (m : ℕ) :
    Slow.roundsS.Safe σ β M R O N b k E m J D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ := by
  refine ⟨fun N' b' k' E' _ J => N' = N ∧ b' = b ∧ k' = k ∧ E' = E ∧ JobFine (F k) N b (bd N M k) (bd N M (k + 1)) Y j J ∧ JobOk O T N b k U P J u, ⟨rfl, rfl, rfl, rfl, h, q⟩, ?_⟩
  rintro _ _ _ _ m J ⟨rfl, rfl, rfl, rfl, h, q⟩
  refine ⟨fun _ _ => S.round_safe C hk hj h q hU hu hE, ?_⟩
  rintro _ _ _ rfl
  exact ⟨rfl, rfl, rfl, rfl, Words.round_fine C.clocked hj h, Jobs.round_keeps (by have := S.ht; omega) hU q⟩

end ChainStep

end RangeLIS.Machine
