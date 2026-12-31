module

public import RangeLIS.Headline.BelowHalf
public import Tests.Lib.BelowFrameToy
public meta import RangeLIS.Headline.BelowHalf
public meta import Tests.Lib.BelowFrameToy

/-!
# The statement of `RangeLIS/Headline/BelowHalf.lean`: tests, first half (used by `Tests/BelowHead.lean`)

1. The definitions in it against brute force that shares nothing with them.
2. **What it accepts though it is worthless:** `free_ok`, brute force that counts nothing; and a service with the toy `Parts`. So the statement cannot replace a look at the program.
3. **What it refuses**, proved: a program that ignores assignments (`deaf`), leaves out the last cell (`short`), or allows equal values (`weak`); one that is right on half of the tapes
   (`coin`); brute force that counts its work in the queries (`slowAsk`) or in the assignments (`slowSet`); a table of all answers, made in preprocessing (`table`).
1, and the slow programs of 3, are in `Tests/BelowHead.lean`. All programs in 2 and 3 keep the array as a list.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.HeadTests

open Steps RangeLIS.Headline
open Odds (tapes numBits numBits_le mem_tapes)

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError s!"FAILED: {msg}"

/-! ### 1. The definitions -/
/-- By a table: for each cell of `l … r` the longest increasing subsequence that ends there. -/
def table1 (A : Array ℤ) (l r : ℕ) : ℕ := Id.run do
  let mut best := Array.replicate A.size 0; let mut top := 0
  for j in List.range A.size do
    if l ≤ j ∧ j ≤ r then
      let mut m := 0
      for i in List.range j do
        if l ≤ i ∧ A[i]! < A[j]! then m := max m best[i]!
      best := best.set! j (m + 1)
      top := max top (m + 1)
  return top

def arrays (k : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (arrays k n).flatMap fun A => (List.range k).map fun x => (x : ℤ) :: A

/-- A list of requests as a policy that does not look at the replies; it stops at the end. -/
def fixed (qs : List Req) : Policy := fun seen => qs[seen.length]?

/-- The right transcript, by an array that is written in place. -/
def script (A : List ℤ) (qs : List Req) : List (Req × Reply) := Id.run do
  let mut M := A.toArray; let mut out := #[]
  for q in qs do
    match q with
    | .assign p v => M := M.set! p v; out := out.push (q, .ack)
    | .ask l r => out := out.push (q, .len (table1 M l r))
  return out.toList

/-- All lists of `k` bits. -/
def words (k : ℕ) : List (List Bool) := k.repeat (fun W => W.flatMap fun l => [true :: l, false :: l]) [[]]

def rnd (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def pick (s k : ℕ) : ℕ := s / 2 ^ 24 % k
/-! ### Programs that keep the array as a list -/
/-- `st`: preprocessing; `up`: an assignment; `an`: a query. The tape is kept too. -/
def naive (st : List ℤ → Steps Unit) (up : List ℤ → ℕ → ℤ → Steps (List ℤ)) (an : List Bool → List ℤ → ℕ → ℕ → Steps ℕ) : Service (List Bool) where
  State := List Bool × List ℤ
  start bits A := do st A; return (bits, A)
  assign σ p v := do let A ← up σ.2 p v; return (σ.1, A)
  ask σ l r := an σ.1 σ.2 l r

def truth (A : List ℤ) (l r : ℕ) : ℕ := rangeLis (A.map some) l r
/-- **Brute force that counts nothing.** -/
def free : Service (List Bool) := naive (fun _ => return ()) (fun A p v => return A.set p v) fun _ A l r => return truth A l r

/-! ### 2. Accepted -/
theorem free_run (π : Policy) : ∀ (s : ℕ) (bits : List Bool) (A : List ℤ) (seen : List Reply),
    (free.run π s (bits, A) seen).map Event.said = ideal π s A seen ∧ ∀ e ∈ free.run π s (bits, A) seen, e.steps = 0
  | 0, _, _, _ => ⟨rfl, by simp [Service.run]⟩
  | s + 1, bits, A, seen => by
    simp only [Service.run, ideal]
    cases π seen with
    | none => simp
    | some q =>
      cases q with
      | assign p v =>
        obtain ⟨h1, h2⟩ := free_run π s bits (A.set p v) (.ack :: seen)
        exact ⟨congrArg (_ :: ·) h1, by rintro e (_ | ⟨_, he⟩); exacts [rfl, h2 e he]⟩
      | ask l r =>
        obtain ⟨h1, h2⟩ := free_run π s bits A (.len (truth A l r) :: seen)
        exact ⟨congrArg (_ :: ·) h1, by rintro e (_ | ⟨_, he⟩); exacts [rfl, h2 e he]⟩

theorem prob_one {Ω : Type} {space : Finset Ω} (ne : space.Nonempty) {q : Ω → Prop} (h : ∀ ω, q ω) : prob space q = 1 := by
  classical
  unfold prob
  rw [Finset.filter_true_of_mem fun ω _ => h ω]
  exact div_self (by exact_mod_cast ne.card_pos.ne')

theorem below_zero {U : ℝ} (hU : 0 ≤ U) {L : List Event} (h : ∀ e ∈ L, e.steps = 0) : Below U L := by
  refine ⟨fun i => ?_, fun x hx => ?_⟩
  · have : updSteps (L.take i) = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact h e (List.mem_of_mem_take (List.mem_filter.1 he).1)
    rw [this, Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) hU
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rw [h e (List.mem_filter.1 he).1]; exact_mod_cast hU

/-- **The statement accepts it.** The memory is left out, since it is stated for a program with an index. -/
theorem free_ok (a c : ℕ) : BelowHalfFor a c free fun _ _ _ _ _ => True := by
  refine ⟨128 * (2 * a + c + 12), 2, fun n A hn _ => ⟨numBits_le a c n, fun bits => ⟨Nat.zero_le _, fun π _ s => ?_⟩, fun π _ => ?_, fun Γ coins ne π _ => ?_⟩⟩
  · exact ⟨below_zero (by positivity) (free_run π s bits A []).2, below_zero (by positivity) (free_run π s bits A []).2, trivial⟩
  · rw [prob_one (Odds.tapes_nonempty _) fun bits => show ∀ s ≤ n ^ a, Exact A π s (free.play bits A π s) from fun s _ => (free_run π s bits A []).1]
    exact sub_le_self _ (by positivity)
  · rw [prob_one (ne.product (Odds.tapes_nonempty _)) fun z => show ∀ s ≤ n ^ a, Exact A (π z.1) s (free.play z.2 A (π z.1) s) from fun s _ => (free_run (π z.1) s z.2 A []).1]
    exact sub_le_self _ (by positivity)

/-- The theorem with the toy, whose terms work without counting. -/
example (a c : ℕ) : let P := Frame.toy a c
    BelowHalfFor a c P.service (Stores P.epoch P.lim (P.e + 3) a c) := BelowHalf_parts (Frame.toy a c)

/-! ### 3. Refused: wrong answers -/
variable {a c : ℕ} {S : Service (List Bool)} {stores : List Bool → List ℤ → Policy → ℕ → ℕ → Prop}

theorem prob_mono {Ω : Type} (space : Finset Ω) {q r : Ω → Prop} (h : ∀ ω, q ω → r ω) : prob space q ≤ prob space r := by
  classical
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun ω _ => h ω)) (Nat.cast_nonneg _)

/-- Wrong on half of the tapes for one policy and one array, for any `n ≥ 1`, `a`, `c`. -/
theorem not_wrong {n : ℕ} (hn : 1 ≤ n) (A : List ℤ) (hA : A.length = n) (π : Policy) (hπ : π.Valid n) (s : ℕ) (hs : s ≤ n ^ a)
    (h : prob (tapes (numBits a c n)) (fun bits => Exact A π s (S.play bits A π s)) ≤ 1 / 2) : ¬ BelowHalfFor a c S stores := by
  rintro ⟨C, p, H⟩
  have := ((H n A hn hA).2.2.1 π hπ).trans ((prob_mono _ fun bits hb => hb s hs).trans h)
  have g : (64 : ℝ) ≤ 64 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have g' : (64 : ℝ) ≤ (64 * ((n : ℝ) + 2)) ^ (c + 1) := g.trans (le_self_pow₀ (by linarith) (by omega))
  have := one_div_le_one_div_of_le (by norm_num) g'
  linarith

theorem prob_zero {Ω : Type} (space : Finset Ω) {q : Ω → Prop} (h : ∀ ω, ¬ q ω) : prob space q = 0 := by simp [prob, h]

theorem fixed_valid {n : ℕ} {qs : List Req} (h : ∀ q ∈ qs, q.Valid n) : (fixed qs).Valid n := fun _ q hq => h q (List.mem_of_getElem? hq)

/-- Ignores assignments. -/
def deaf : Service (List Bool) := naive (fun _ => return ()) (fun A _ _ => return A) fun _ A l r => return truth A l r
/-- Leaves out the last cell. -/
def short : Service (List Bool) := naive (fun _ => return ()) (fun A p v => return A.set p v) fun _ A l r => return truth (A.take r) l r
/-- Equal values may follow each other. -/
def lisWeak (l : List ℤ) : ℕ := ((l.sublists.filter fun s => decide (s.Pairwise (· ≤ ·))).map List.length).foldr max 0
def weak : Service (List Bool) := naive (fun _ => return ()) (fun A p v => return A.set p v) fun _ A l r => return lisWeak ((A.take (r + 1)).drop l)

/-- These do not look at the tape. -/
theorem blind_no {an : List ℤ → ℕ → ℕ → Steps ℕ} {up : List ℤ → ℕ → ℤ → Steps (List ℤ)} {n : ℕ} (hn : 1 ≤ n) (A : List ℤ) (hA : A.length = n) (qs : List Req)
    (hq : ∀ q ∈ qs, q.Valid n) (h3 : qs.length ≤ n ^ a) (h : ¬ Exact A (fixed qs) qs.length ((naive (fun _ => return ()) up fun _ => an).play [] A (fixed qs) qs.length)) :
    ¬ BelowHalfFor a c (naive (fun _ => return ()) up fun _ => an) stores := by
  have key : ∀ (π : Policy) (s : ℕ) (b b' : List Bool) (A : List ℤ) (seen : List Reply), (naive (fun _ => return ()) up fun _ => an).run π s (b, A) seen =
      (naive (fun _ => return ()) up fun _ => an).run π s (b', A) seen := by
    intro π s
    induction s with
    | zero => intros; rfl
    | succ s ih =>
      intro b b' A seen
      simp only [Service.run]
      cases π seen with
      | none => rfl
      | some q => cases q with
        | assign p v => exact congrArg (_ :: ·) (ih b b' _ _)
        | ask l r => exact congrArg (_ :: ·) (ih b b' _ _)
  refine not_wrong hn A hA (fixed qs) (fixed_valid hq) _ h3 ?_
  rw [prob_zero _ fun bits hb => h ?_]; · norm_num
  · unfold Exact Service.play at hb ⊢
    exact (congrArg (List.map Event.said) (key _ _ [] bits A [])).trans hb

theorem deaf_no : ¬ BelowHalfFor 1 1 deaf stores := blind_no (n := 3) (by norm_num) [0, 0, 0] rfl [.assign 1 1, .ask 0 2] (by simp [Req.Valid]) (by simp) (by decide)
theorem short_no : ¬ BelowHalfFor 1 1 short stores := blind_no (n := 3) (by norm_num) [0, 1, 2] rfl [.ask 0 2] (by simp [Req.Valid]) (by simp) (by decide)
/-- The statement says something also for one cell, one request (`a = 0`) and `c = 0`. -/
theorem short_one : ¬ BelowHalfFor 0 0 short stores := blind_no (n := 1) le_rfl [0] rfl [.ask 0 0] (by simp [Req.Valid]) (by simp) (by decide)
theorem weak_no : ¬ BelowHalfFor 1 1 weak stores := blind_no (n := 3) (by norm_num) [0, 0, 0] rfl [.ask 0 2] (by simp [Req.Valid]) (by simp) (by decide)

/-- Right exactly if the first bit is `true`. -/
def coin : Service (List Bool) := naive (fun _ => return ()) (fun A p v => return A.set p v) fun bits A l r => return if bits.headD false then truth A l r else truth A l r + 1

theorem half {k : ℕ} (hk : 0 < k) {q : List Bool → Prop} (h : ∀ l, ¬ q (false :: l)) : prob (tapes k) q ≤ 1 / 2 := by
  classical
  have c : ((tapes k).filter q).card ≤ ((tapes k).filter fun l => ¬ q l).card := by
    refine Finset.card_le_card_of_injOn (fun l => false :: l.tail) (fun l hl => ?_) fun l hl m hm e => ?_
    · have h1 := mem_tapes.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hl)).1
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_tapes.2 (by simp only [List.length_cons, List.length_tail]; omega), h _⟩)
    · have t : ∀ l ∈ ((tapes k).filter q : Finset (List Bool)), l = true :: l.tail := fun l hl => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
        rw [mem_tapes] at h1
        match l, h1, h2 with
        | [], h1, _ => simp at h1; omega
        | false :: l, _, h2 => exact absurd h2 (h l)
        | true :: l, _, _ => rfl
      rw [t l hl, t m hm, (List.cons.inj e).2]
  have s := Finset.card_filter_add_card_filter_not (s := tapes k) q
  have p : (0 : ℝ) < (tapes k).card := by exact_mod_cast (Odds.tapes_nonempty k).card_pos
  have e : prob (tapes k) q = (((tapes k).filter q).card : ℝ) / (tapes k).card := by unfold prob; congr!
  rw [e, div_le_iff₀ p]
  have : (2 * ((tapes k).filter q).card : ℝ) ≤ (tapes k).card := by exact_mod_cast (by omega : 2 * ((tapes k).filter q).card ≤ (tapes k).card)
  linarith

theorem coin_no : ¬ BelowHalfFor 1 1 coin stores := by
  refine not_wrong (n := 3) (by norm_num) [0, 0, 0] rfl (fixed [.ask 0 2]) (fixed_valid (by simp [Req.Valid])) 1 (by norm_num) (half ?_ fun l h => ?_)
  · exact Nat.mul_pos (Odds.numDraws_pos ..) (Nat.clog_pos (by norm_num) (by unfold Odds.gridN; omega))
  · exact absurd (show Exact [0, 0, 0] (fixed [.ask 0 2]) 1 (coin.play [false] [0, 0, 0] (fixed [.ask 0 2]) 1) from h) (by decide)

end RangeLIS.BelowHalf.HeadTests
