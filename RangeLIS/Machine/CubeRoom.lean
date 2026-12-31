import RangeLIS.Machine.CubeRoomKeep

/-!
# The space clause of `WholeLIS` for the machine programs of `cubeSpace`

`room : RoomStmt` (`CubeRoomDefs.lean`): before every assignment at most `c (N + M + t₀ + M (t + 1))` pairs can be reached from the program and the state; `N`: length of the array, `M = side (N + 3) ^ 2`, `t₀`, `t`:
machine steps of preprocessing and of one assignment. The number of assignments does not occur. `room_play` puts the space inside the operations on top (three pairs for each step) and gives `Final.Play`.

Proof: after preprocessing everything is bounded by its time (`keep_start`); an assignment keeps the bounds (`keep_step`); so they hold after any number of them (`keep_run`).

What it does NOT say:
* that the conditions `StartSafe`, `Along` can hold. They are the conditions of `start_machine` and `step_machine`, for the assignments that are really made; they and the bounds `t₀`, `t` have to come from the tapes that
  `WholeLIS` calls good.
* that reachable pairs are the memory of a word RAM (dead pairs must be used again for that); how large `c` is (it contains the sizes of the programs).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeRoom

open V State Space Steps
open DynLIS.CubeOuter (side)
open DirectLIS (repetitions)
open Final (Heap Op Event Within cell listOf)
open Final.Word
open Sim

variable {σ : Setting} {M : Final.Machine} {h h' : Heap} {d d' : Final.Word} {t t₀ T R N q S₀ G B : ℕ} {W : CubeState} {a₀ : DynLIS.Arr}

/-! ### The input -/

theorem input_pairs : ∀ A : List (Option ℤ), (listOf (A.map cell)).pairs ≤ 2 * A.length
  | [] => le_rfl
  | v :: A => by
    have h := input_pairs A
    have h' : (cell v).pairs ≤ 1 := by cases v <;> simp [cell, Final.Tree.pairs]
    simp only [List.map_cons, listOf, Final.Tree.pairs, List.length_cons]
    omega

/-- The input as `Statement.lean` writes it is the code of the array. -/
theorem input_code : ∀ A : List (Option ℤ), (∀ y, some y ∈ A → σ.fits y) → ArrayR σ A (listOf (A.map cell)).val
  | [], _ => rfl
  | none :: A, h => ⟨_, _, rfl, rfl, input_code A fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
  | some y :: A, h => ⟨_, _, rfl, ⟨_, rfl, rfl, h y List.mem_cons_self⟩, input_code A fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-! ### Preprocessing -/

-- the programs are large terms, and nothing here looks into them
attribute [local irreducible] initU progV

theorem tree_le {y : V} {S S' : ℕ} {w : Final.Word} (i : (Pr.tree y S).P h w) (le : S ≤ S') : (Pr.reach S').P h w := i.2.le le

/-- What is reached from the data, if this is known for the whole only. -/
theorem Keep.of_rch {S : ℕ} (s : Shape N (T ^ 2) W) {u : V} (rd : Rep h d u) (hu : DataR σ (T, R, W) u) (r : Rch h d S) (le : S ≤ S₀) : Keep σ T R N S₀ G W h d := by
  refine ⟨s, ⟨u, rd, hu⟩, ?_⟩
  obtain ⟨_, _, rfl, _, _, w, rfl, _, hW⟩ := hu
  obtain ⟨vs, vn, vl, vr, rfl, _, _, _, hn⟩ := state_trees s hW
  have any : ∀ (h : Heap) (w : Final.Word) (y : V), (Pr.tree y S).P h w → Pr.any.P h w := fun _ _ _ => to_any
  refine pair_mono (fun _ _ => any _ _ _) (fun _ _ i => ?_) (split ⟨rd, r⟩)
  refine pair_mono (fun _ _ => any _ _ _) (fun _ _ i => ?_) (split i)
  refine pair_mono (fun _ _ => any _ _ _) (fun _ _ i => ?_) (split i)
  refine pair_mono (fun _ _ => any _ _ _) (fun _ _ i => ?_) (split i)
  refine pair_mono (fun _ _ i => tree_le i (le.trans (Nat.le_add_right _ _))) (fun _ _ i => ?_) (split i)
  refine pair_mono (fun _ _ i => ?_) (fun _ _ => any _ _ _) (split i)
  rcases hn with ⟨_, vj, va, vb, rfl, _⟩ | ⟨_, vg, va, rfl, _⟩
  all_goals
    refine pair_mono (fun _ _ => any _ _ _) (fun _ _ i => ?_) (split i)
    exact pair_mono (fun _ _ i => tree_le i (le.trans (Nat.le_add_right _ _))) (fun _ _ => any _ _ _) (split i)

/-- The numbers are variables here, so that nobody computes with them. -/
theorem start_any (T m R : ℕ) (ω : DirectLIS.Tape (DirectLIS.Shared.Scale m) R) (hm : 1 ≤ m) (a₀ : DynLIS.Arr) (B : ℕ) : Shape a₀.length m ((DynLIS.CubeOuter.cubeSpace T m R).start B ω a₀).val :=
  Shape.start (O := DynLIS.CubeOuter.cubeSlow T m R) (ω := ω) hm DynLIS.CubeOuter.startPrice 1 B rfl

theorem start_shape (q : ℕ) (words : ℕ → ℕ) (a₀ : DynLIS.Arr) (B : ℕ) (hN : a₀.length = N) : Shape N (side (N + 3) ^ 2) (startTop q words a₀ B).val.2.2 := by
  subst hN
  have T2 : 1 ≤ side (a₀.length + 3) ^ 2 := Nat.one_le_pow _ _ (by have := DynLIS.CubeOuter.O8.side_five (a₀.length + 3); omega)
  have key := start_any (side (a₀.length + 3)) _ (repetitions (a₀.length + 3) q) (table words (side (a₀.length + 3)) (repetitions (a₀.length + 3) q)) T2 a₀ B
  rw [(startTop_val q words a₀ B).1]
  exact key

theorem start_params (q : ℕ) (words : ℕ → ℕ) (a₀ : DynLIS.Arr) (B : ℕ) (hN : a₀.length = N) :
    (startTop q words a₀ B).val = (side (N + 3), repetitions (N + 3) q, (startTop q words a₀ B).val.2.2) := by
  subst hN
  rw [(startTop_val q words a₀ B).1]

/-- **After preprocessing.** `I.pairs + P.pairs + (2 N + 1)`: the programs and the input. -/
theorem keep_start (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room topQ) {I P : Final.Tree} (hI : I.val = initU) (hP : P.val = progV) (hN : a₀.length = N)
    (hA : ∀ y, some y ∈ a₀ → σ.fits y) (hB : σ.fits B) {words : ℕ → ℕ} (prep : Prep σ N q) (tape : OnTape σ (repetitions (N + 3) q) words)
    (safe : StartSafe σ (side (N + 3)) (repetitions (N + 3) q) B (table words (side (N + 3)) (repetitions (N + 3) q)) a₀) (le : (startTop q words a₀ B).cost ≤ σ.lim)
    (h1 : I.pairs + P.pairs + (2 * N + 2) + 3 * t₀ ≤ S₀) :
    let (h, i) := I.load #[]
    let (h, p) := P.load h
    let (h, x) := (Final.Tree.pair (listOf (a₀.map cell)) (.pair (.num B) (.num q))).load h
    RunsT M t₀ h i x h' d → Keep σ (side (N + 3)) (repetitions (N + 3) q) N S₀ G (startTop q words a₀ B).val.2.2 h' d ∧ Rep h' p progV := by
  intro r
  obtain ⟨r1, e1, _⟩ := load_spec I #[]
  obtain ⟨r2, e2, _⟩ := load_spec P (I.load #[]).1
  obtain ⟨r3, e3, _⟩ := load_spec (Final.Tree.pair (listOf (a₀.map cell)) (.pair (.num B) (.num q))) (P.load (I.load #[]).1).1
  rw [hI] at r1
  rw [hP] at r2
  obtain ⟨u, k1, k2⟩ := start_ev q whole slow room (input_code (σ := σ) a₀ hA) hB (hN ▸ prep) (hN ▸ tape) (by rw [hN]; exact safe) le
  have sh := start_shape q words a₀ B hN
  rw [start_params q words a₀ B hN] at k1
  generalize (startTop q words a₀ B).val.2.2 = W at k1 sh ⊢
  obtain ⟨h'', v, r', k3, e4, _⟩ := k2.heap ag (r1.mono (e2.trans e3)) r3
  have r₂ := r
  obtain ⟨c₁, z₁, q₁⟩ := r
  obtain ⟨c₂, z₂, q₂⟩ := r'
  cases steps_det q₁ q₂
  have w0 : Within #[] [] 0 := within_iff.2 ⟨∅, by simp, by simp, fun a ha => by simp at ha⟩
  have w1 := within_load (Final.Tree.pair (listOf (a₀.map cell)) (.pair (.num B) (.num q))) (within_load P (within_load I w0))
  have w2 := (r₂.within (w1.mono (ds' := [_, _]) (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto) le_rfl)).2
  refine ⟨Keep.of_rch sh k3 k1 (Rch.of_within w2 (by simp) k3) ?_, r2.mono (e3.trans e4)⟩
  have := input_pairs a₀
  simp only [Final.Tree.pairs]
  omega

/-! ### All assignments -/

/-- **Any number of assignments.** -/
theorem keep_run (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room topQ) {words : ℕ → ℕ} (prep : Prep σ N q) (tape : OnTape σ R words)
    (en : Enough N (side (N + 3)) t S₀ G) {policy : List ℤ → Op} {p : Final.Word} :
    ∀ (m : ℕ) {W : CubeState} {seen : List ℤ} {h : Heap} {d : Final.Word} {es : List Event}, Along σ words (side (N + 3)) R policy m W seen → Keep σ (side (N + 3)) R N S₀ G W h d →
      Rep h p progV → RunT M p policy m h d seen es → (∀ e ∈ es, e.time ≤ t) →
      RunB M p policy (progV.pairs + (2 * S₀ + 6 * side (N + 3) ^ 2 * G + 2 * N + 16 * side (N + 3) ^ 2 + 20)) t m h d seen es
  | 0, _, _, _, _, _, _, _, _, r, _ => r
  | m + 1, W, seen, h, d, es, ⟨x, v, e0, hx, hv, safe, le, rest⟩, k, rp, ⟨t', h', u, d', z, es', r, h1, h2, h3⟩, ht => by
    subst h2
    have ht' := ht _ (List.mem_cons_self ..)
    refine ⟨(Rch.tree rp).within k.rch, t', h', u, d', z, es', ht', r, h1, rfl, ?_⟩
    rw [e0] at r
    obtain ⟨k1, rfl, e1⟩ := keep_step ag whole slow room prep tape en hx hv safe le rp k r ht' h1
    exact keep_run ag whole slow room prep tape en m rest k1 (rp.mono e1) h3 fun e he => ht e (List.mem_cons_of_mem _ he)

/-- The constants that `extra` contains. -/
noncomputable def fixedPart : ℕ := (C.DynLIS.CubeOuter.cubeSlow.code (lK := clK)).pairs + tableC.pairs + sizes dlK + 2

theorem extra_eq (t : ℕ) : extra t = fixedPart + 18 * t := by unfold extra recS tabS fixedPart; ring

/-- The sum. -/
theorem sum_le {i p e N m t t₀ : ℕ} :
    let S₀ := (i + p + (2 * N + 2) + 3 * t₀) + (4 * N + 12 * m + 20 + (e + 18 * t))
    p + (2 * S₀ + 6 * m * (2 * (e + 18 * t) + 20) + 2 * N + 16 * m + 20) ≤ (2 * i + 3 * p + 14 * e + 1000) * (N + m + t₀ + m * (t + 1) + 1) + 36 * t := by
  intro S₀
  have e1 : (2 * i + 3 * p + 14 * e + 1000) * (N + m + t₀ + m * (t + 1) + 1) =
      (2 * i + 3 * p + 14 * e) * (N + m + t₀ + m * (t + 1)) + (2 * i + 3 * p + 14 * e) + 1000 * N + 1000 * m + 1000 * t₀ + 1000 * (m * t) + 1000 * m + 1000 := by ring
  have e2 : 6 * m * (2 * (e + 18 * t) + 20) = 12 * (e * m) + 216 * (m * t) + 120 * m := by ring
  have e3 : 14 * (e * m) ≤ (2 * i + 3 * p + 14 * e) * (N + m + t₀ + m * (t + 1)) := by
    calc 14 * (e * m) = 14 * e * m := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  rw [e1, e2]
  omega

theorem RunB.more {p : Final.Word} {policy : List ℤ → Op} {S S' T : ℕ} (le : S ≤ S') : ∀ {m : ℕ} {h : Heap} {d : Final.Word} {seen : List ℤ} {es : List Event},
    RunB M p policy S T m h d seen es → RunB M p policy S' T m h d seen es
  | 0, _, _, _, _, r => r
  | _ + 1, _, _, _, _, ⟨w, t, h', v, d', z, es', h1, h2, h3, h4, h5⟩ => ⟨w.mono (fun _ => id) le, t, h', v, d', z, es', h1, h2, h3, h4, RunB.more le h5⟩

/-- **The space between two assignments.** -/
theorem room : RoomStmt := by
  intro I P hI hP
  refine ⟨2 * I.pairs + 3 * (P.pairs + progV.pairs) + 14 * fixedPart + 1036, ?_⟩
  intro q σ M ag whole slow room a₀ N B s t₀ t words policy hN hA hB prep T R tape safe le along h' d es r r' ht
  obtain ⟨S₀, eS⟩ : ∃ S₀, S₀ = (I.pairs + (P.pairs + progV.pairs) + (2 * N + 2) + 3 * t₀) + (4 * N + 12 * T ^ 2 + 20 + (fixedPart + 18 * t)) := ⟨_, rfl⟩
  have en : Enough N (side (N + 3)) t S₀ (2 * (fixedPart + 18 * t) + 20) := ⟨by rw [extra_eq, eS]; exact Nat.le_add_left _ _, by rw [extra_eq]⟩
  obtain ⟨k, rp⟩ := keep_start (G := 2 * (fixedPart + 18 * t) + 20) (S₀ := S₀) ag whole slow room hI hP hN hA hB prep tape safe le (by omega) r
  refine RunB.more ?_ (keep_run ag whole slow room prep tape en s along k rp r' ht)
  have T2 : 1 ≤ T ^ 2 := Nat.one_le_pow _ _ (by have : 5 ≤ side (N + 3) := DynLIS.CubeOuter.O8.side_five _; exact Nat.lt_of_lt_of_le (by norm_num) this)
  have h1 := sum_le (i := I.pairs) (p := P.pairs + progV.pairs) (e := fixedPart) (N := N) (m := T ^ 2) (t := t) (t₀ := t₀)
  have h2 : t + 1 ≤ T ^ 2 * (t + 1) := Nat.le_mul_of_pos_left _ T2
  have h3 : ∀ c X : ℕ, (c + 1036) * X = (c + 1000) * X + 36 * X := fun c X => by ring
  simp only at h1
  rw [← eS] at h1
  rw [h3]
  change progV.pairs + (2 * S₀ + 6 * T ^ 2 * _ + 2 * N + 16 * T ^ 2 + 20) ≤ _
  omega

end RangeLIS.Machine.CubeRoom
