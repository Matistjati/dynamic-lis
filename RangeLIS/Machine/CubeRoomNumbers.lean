import RangeLIS.Machine.CubeRoomRun

/-!
# How large the constant of the space bound is

`CubeRoom.cube_play` says that there **is** a constant `c`, which depends on the two programs only, with space `need c N t₀ t`. Here `c` is any number from `spaceC I` on (`cube_play_at`), and
`spaceC I ≤ 10 ^ 9` for the programs of the second theorem (`space_small`). `init_pairs`, `prog_pairs`: each of the two programs has at most `10 ^ 9` pairs. The kernel counts the pairs; this is quick
although there are 7 million in each program, because equal parts are counted only once.

`room_at`, `room_play_at`, `cube_play_at` have the proofs of `room`, `room_play`, `cube_play`; only the constant is not hidden.

What it does NOT say: that `10 ^ 9` is near the space that is really used. The conditions `StartSafe`, `Along` are still hypotheses here.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeRoom

open V State Space Steps
open DynLIS.CubeOuter (side)
open DirectLIS (repetitions)
open Final (Heap Event Within Play Run cell listOf)
open Final.Word
open Sim

/-! ### The programs have few pairs -/

/-- `V.pairs` by the recursor, so that the kernel can compute it for the programs. -/
noncomputable def pairsK (v : V) : ℕ := V.rec (fun _ => 0) (fun _ _ x y => Nat.add (Nat.add x y) 1) v

theorem pairsK_eq : ∀ v : V, pairsK v = v.pairs
  | int _ => rfl
  | pair a b => by
    change Nat.add (Nat.add (pairsK a) (pairsK b)) 1 = _
    rw [pairsK_eq a, pairsK_eq b]; rfl

theorem val_pairs : ∀ t : Final.Tree, t.val.pairs = t.pairs
  | .num _ => rfl
  | .pair a b => by simp only [Final.Tree.val, V.pairs, Final.Tree.pairs, val_pairs a, val_pairs b]

theorem initU_pairs : initU.pairs ≤ 8 * 10 ^ 6 := by rw [← pairsK_eq]; decide +kernel
theorem progV_pairs : progV.pairs ≤ 8 * 10 ^ 6 := by rw [← pairsK_eq]; decide +kernel
theorem slow_pairs : (C.DynLIS.CubeOuter.cubeSlow.code (lK := clK)).pairs ≤ 8 * 10 ^ 6 := by rw [← pairsK_eq]; decide +kernel
theorem table_pairs : tableC.pairs ≤ 10 ^ 5 := by rw [← pairsK_eq]; decide +kernel
theorem go_pairs : (LaterRule.goC dlK).pairs ≤ 10 ^ 5 := by rw [← pairsK_eq]; decide +kernel
theorem order_pairs : (C.DynLIS.CubeOuter.Space.orderRenew.code (lK := dlK)).pairs ≤ 10 ^ 5 := by rw [← pairsK_eq]; decide +kernel
theorem renew_pairs : C.DynLIS.CubeOuter.Space.renewS.code.pairs ≤ 8 * 10 ^ 6 := by rw [← pairsK_eq]; decide +kernel

/-- The constant of the space bound, for the first program `I`. The second one is `progV`. -/
noncomputable def spaceC (I : Final.Tree) : ℕ := 3 * I.pairs + 7 * progV.pairs + 14 * fixedPart + 1041

theorem fixed_small : fixedPart ≤ 17 * 10 ^ 6 := by
  have h1 := slow_pairs
  have h2 := table_pairs
  have h3 := go_pairs
  have h4 := order_pairs
  have h5 := renew_pairs
  unfold fixedPart sizes
  omega

theorem space_small {I : Final.Tree} (hI : I.val = initU) : spaceC I ≤ 10 ^ 9 := by
  have h1 := initU_pairs
  have h2 := progV_pairs
  have h3 := fixed_small
  rw [← hI, val_pairs] at h1
  unfold spaceC
  omega

/-! ### The run with this constant -/

-- the programs are large terms, and nothing here looks into them
attribute [local irreducible] initU progV

/-- `room` (`CubeRoom.lean`) with its constant. -/
theorem room_at {I P : Final.Tree} (hI : I.val = initU) (hP : P.val = progV) {c : ℕ} (hc : 2 * I.pairs + 3 * (P.pairs + progV.pairs) + 14 * fixedPart + 1036 ≤ c) (q : ℕ) (σ : Setting)
    (M : Final.Machine) (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room topQ) (a₀ : DynLIS.Arr) (N B s t₀ t : ℕ) (words : ℕ → ℕ) (policy : List ℤ → Final.Op)
    (hN : a₀.length = N) (hA : ∀ y, some y ∈ a₀ → σ.fits y) (hB : σ.fits B) (prep : Prep σ N q) :
    let T := side (N + 3); let R := repetitions (N + 3) q
    OnTape σ R words → StartSafe σ T R B (table words T R) a₀ → (startTop q words a₀ B).cost ≤ σ.lim → Along σ words T R policy s (startTop q words a₀ B).val.2.2 [] →
    let (h, i) := I.load #[]
    let (h, p) := P.load h
    let (h, x) := (Final.Tree.pair (listOf (a₀.map cell)) (.pair (.num B) (.num q))).load h
    ∀ (h' : Heap) (d : Final.Word) (es : List Event), RunsT M t₀ h i x h' d → RunT M p policy s h' d [] es → (∀ e ∈ es, e.time ≤ t) →
      RunB M p policy (c * (N + T ^ 2 + t₀ + T ^ 2 * (t + 1) + 1)) t s h' d [] es := by
  intro T R tape safe le along h' d es r r' ht
  obtain ⟨S₀, eS⟩ : ∃ S₀, S₀ = (I.pairs + (P.pairs + progV.pairs) + (2 * N + 2) + 3 * t₀) + (4 * N + 12 * T ^ 2 + 20 + (fixedPart + 18 * t)) := ⟨_, rfl⟩
  have en : Enough N (side (N + 3)) t S₀ (2 * (fixedPart + 18 * t) + 20) := ⟨by rw [extra_eq, eS]; exact Nat.le_add_left _ _, by rw [extra_eq]⟩
  obtain ⟨k, rp⟩ := keep_start (G := 2 * (fixedPart + 18 * t) + 20) (S₀ := S₀) ag whole slow room hI hP hN hA hB prep tape safe le (by omega) r
  refine RunB.more (le_trans ?_ (Nat.mul_le_mul_right _ hc)) (keep_run ag whole slow room prep tape en s along k rp r' ht)
  have T2 : 1 ≤ T ^ 2 := Nat.one_le_pow _ _ (by have : 5 ≤ side (N + 3) := DynLIS.CubeOuter.O8.side_five _; exact Nat.lt_of_lt_of_le (by norm_num) this)
  have h1 := sum_le (i := I.pairs) (p := P.pairs + progV.pairs) (e := fixedPart) (N := N) (m := T ^ 2) (t := t) (t₀ := t₀)
  have h2 : t + 1 ≤ T ^ 2 * (t + 1) := Nat.le_mul_of_pos_left _ T2
  have h3 : ∀ c X : ℕ, (c + 1036) * X = (c + 1000) * X + 36 * X := fun c X => by ring
  simp only at h1
  rw [← eS] at h1
  rw [h3]
  change progV.pairs + (2 * S₀ + 6 * T ^ 2 * _ + 2 * N + 16 * T ^ 2 + 20) ≤ _
  omega

/-- `room_play` (`CubeRoomPlay.lean`) with its constant. -/
theorem room_play_at {I P : Final.Tree} (hI : I.val = initU) (hP : P.val = progV) {c : ℕ} (hc : spaceC I ≤ c) (q : ℕ) (σ : Setting) (L : ℕ) (tape : List ℕ) (ag : Matches σ ⟨L, tape⟩)
    (whole : σ.W = σ.L) (slow : σ.Slow 2) (roomy : σ.Room topQ) (A : List (Option ℤ)) (N B s t₀ t S : ℕ) (words : ℕ → ℕ) (policy : List ℤ → Final.Op) (es : List Event)
    (hN : A.length = N) (hA : ∀ y, some y ∈ A → σ.fits y) (hB : σ.fits B) (prep : Prep σ N q) :
    let T := side (N + 3); let R := repetitions (N + 3) q
    OnTape σ R words → StartSafe σ T R B (table words T R) A → (startTop q words A B).cost ≤ σ.lim → Along σ words T R policy s (startTop q words A B).val.2.2 [] →
    EvPlay L σ σ I P (.pair (.num B) (.num q)) A policy t₀ s es → (∀ e ∈ es, e.time ≤ t) → need c N t₀ t ≤ S → Play L tape tape I P (.pair (.num B) (.num q)) A policy t₀ S s es := by
  intro T R onTape safe le along play ht hS
  have hPp : P.pairs = progV.pairs := by rw [← val_pairs, hP]
  obtain ⟨c₀, rfl⟩ : ∃ c₀, c = c₀ + (I.pairs + P.pairs) + 5 := ⟨c - (I.pairs + P.pairs) - 5, by unfold spaceC at hc; omega⟩
  have hc₀ : 2 * I.pairs + 3 * (P.pairs + progV.pairs) + 14 * fixedPart + 1036 ≤ c₀ := by unfold spaceC at hc; omega
  obtain ⟨f1, f2, f3, h', d, r, r'⟩ := play.heap ag ag
  have between := room_at hI hP hc₀ q σ _ ag whole slow roomy A N B s t₀ t words policy hN hA hB prep onTape safe le along h' d es r r' ht
  have w0 : Within #[] [] 0 := within_iff.2 ⟨∅, by simp, by simp, fun a ha => by simp at ha⟩
  have w := within_load (Final.Tree.pair (listOf (A.map cell)) (.pair (.num B) (.num q))) (within_load P (within_load I w0))
  have r₀ := (r.within (w.mono (ds' := [_, _]) (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto) le_rfl)).1
  unfold need at hS
  have split : ∀ X : ℕ, (c₀ + (I.pairs + P.pairs) + 5) * (X + 1) = c₀ * (X + 1) + (I.pairs + P.pairs) * (X + 1) + 5 * X + 5 := fun X => by ring
  have more : ∀ X : ℕ, I.pairs + P.pairs ≤ (I.pairs + P.pairs) * (X + 1) := fun X => Nat.le_mul_of_pos_right _ (by omega)
  rw [split] at hS
  have m := more (N + T ^ 2 + t₀ + T ^ 2 * (t + 1))
  change c₀ * (N + T ^ 2 + t₀ + T ^ 2 * (t + 1) + 1) + (I.pairs + P.pairs) * (N + T ^ 2 + t₀ + T ^ 2 * (t + 1) + 1) + 5 * (N + T ^ 2 + t₀ + T ^ 2 * (t + 1)) + 5 + 3 * t + 4 ≤ S at hS
  have start : 0 + I.pairs + P.pairs + (Final.Tree.pair (listOf (A.map cell)) (.pair (.num B) (.num q))).pairs + 3 * t₀ ≤ S := by
    have := input_pairs A
    simp only [Final.Tree.pairs]
    omega
  have same : c₀ * (N + T ^ 2 + t₀ + T ^ 2 * (t + 1) + 1) = c₀ * (N + side (N + 3) ^ 2 + t₀ + side (N + 3) ^ 2 * (t + 1) + 1) := rfl
  exact ⟨f1, f2, f3, h', d, ⟨r₀.1, fun i hi s e => (r₀.2 i hi s e).mono (fun _ => id) start⟩, run_more (by omega) s (between.run s)⟩

/-- **The run of the two programs with its space**, `cube_play` (`CubeRoomRun.lean`) with its constant. -/
theorem cube_play_at {I P : Final.Tree} (hI : I.val = initU) (hP : P.val = progV) {c : ℕ} (hc : spaceC I ≤ c) (q : ℕ) (σ : Setting) (L : ℕ) (tape : List ℕ) (ag : Matches σ ⟨L, tape⟩)
    (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room topQ) (f1 : I.Fits L) (f2 : P.Fits L) (A : List (Option ℤ)) (N B s t S : ℕ) (words : ℕ → ℕ) (policy : List ℤ → Final.Op)
    (hN : A.length = N) (hA : ∀ y, some y ∈ A → σ.fits y) (hB : σ.fits B) (prep : Prep σ N q) :
    let T := side (N + 3); let R := repetitions (N + 3) q; let t₀ := startTime σ (startTop q words A B).cost
    OnTape σ R words → StartSafe σ T R B (table words T R) A → (startTop q words A B).cost ≤ σ.lim → Along σ words T R policy s (startTop q words A B).val.2.2 [] →
    (∀ es, Trace σ words T R policy s (startTop q words A B).val.2.2 [] es → ∀ e ∈ es, e.time ≤ t) → need c N t₀ t ≤ S →
    ∃ es, Play L tape tape I P (.pair (.num B) (.num q)) A policy t₀ S s es ∧ Trace σ words T R policy s (startTop q words A B).val.2.2 [] es := by
  intro T R t₀ onTape safe le along ht hS
  obtain ⟨u, h1, h2⟩ := start_ev q whole slow room (input_code (σ := σ) A hA) hB (hN ▸ prep) (hN ▸ onTape) (by rw [hN]; exact safe) le
  rw [start_params q words A B hN] at h1
  obtain ⟨es, h3, h4⟩ := run_along whole slow room prep onTape s along h1
  refine ⟨es, room_play_at hI hP hc q σ L tape ag whole slow room A N B s t₀ t S words policy es hN hA hB prep onTape safe le along ⟨f1, f2, ?_, u, ?_, ?_⟩ (ht es h4) hS, h4⟩
  · exact ⟨ag.fits _ hB, ag.fits _ (prep_q prep)⟩
  · rw [hI]; exact h2
  · rw [hP]; exact h3

end RangeLIS.Machine.CubeRoom
