module

public import RangeLIS.BelowHalf.FileService
public meta import RangeLIS.BelowHalf.FileService

/-!
# Tests of `FileService.lean`

* `mirror`: an index that copies the slots and looks at the whole grid for every query. Its queries do **uncharged** work, so its bounds mean nothing.
  It is here because it satisfies all hypotheses (`mirror_right`, `mirror_cheap`): these do not contradict each other, and `mirror_exact`,
  `mirror_within` are `service_exact`, `service_within` without hypotheses about an index.
* The service is run against a policy that looks at the answers, and compared with `ideal`. Two wrong indices must be noticed: one that ignores
  erasing, and one that ignores
  every phase in a slot with number 3 modulo 4.
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf RangeLIS.Gap Steps
open PivotAlg (lg)

def mirror (use : Phase → Bool) : Index Unit where
  State := Array (Option ℕ)
  build _ _ M := do tick; return M
  push M z := if use z then mirS M z else do tick; return M
  ask M i j := do tick; return (WaveLIS.score (gridOf M.toList) (0, i) (wide M.toList, j)).toNat

def good : Index Unit := mirror fun _ => true

theorem good_push (zs : List Phase) : ∀ M : Array (Option ℕ), Array.toList (good.pushS M zs).val = after M.toList zs := by
  induction zs with
  | nil => intro M; rfl
  | cons z zs ih =>
    intro M
    have e : (good.pushS M (z :: zs)).val = (good.pushS (mirS M z).val zs).val := rfl
    rw [e, ih, (mirS_spec M z).1]; rfl

theorem mirror_right (A : List ℤ) (as : List (ℕ × ℤ)) (has : ∀ a ∈ as, a.1 < A.length) : good.RightAt () A as := by
  intro pre hpre l r _ _
  have h := file_run A pre fun a ha => has a (hpre.subset ha)
  have e : Array.toList (good.stateAt () A pre) = (fileRun (buildS A).val pre).slots := (good_push _ _).trans h.2.2
  have h1 := file_answer h.1 l r
  change (((WaveLIS.score (gridOf (Array.toList (good.stateAt () A pre))) (0, ((2 * l : ℕ) : ℤ))
    (wide (Array.toList (good.stateAt () A pre)), ((2 * r + 2 : ℕ) : ℤ))).toNat : ℕ) : ℤ) = _
  rw [e]
  push_cast
  rw [← h1]; simp

theorem mirror_cheap (n : ℕ) : good.Cheap () n 1 1 (fun f M => Array.toList M = f) (fun _ => 0) where
  build M _ _ := ⟨rfl, rfl⟩
  push f M z h _ _ := ⟨by rw [← h]; exact (mirS_spec M z).1, le_rfl⟩
  ask f M l r _ _ _ := le_rfl

theorem updates_valid {n : ℕ} {qs : List Req} (h : ∀ q ∈ qs, q.Valid n) : ∀ a ∈ updates qs, a.1 < n := by
  intro a ha
  obtain ⟨q, hq, e⟩ := List.mem_filterMap.1 ha
  cases q with
  | assign p v => obtain rfl := Option.some.inj e; exact h _ hq
  | ask l r => cases e

theorem mirror_exact (A : List ℤ) (π : Policy) (hπ : π.Valid A.length) (s : ℕ) : Exact A π s ((service good).play () A π s) :=
  service_exact good () A π hπ s (mirror_right A _ (updates_valid (valid_ideal hπ s A [])))

theorem mirror_within (A : List ℤ) (π : Policy) (hπ : π.Valid A.length) (s : ℕ) :
    Within (20 * lg A.length ^ 2 * 2 + 240 * lg A.length ^ 2 + 1) 2 ((service good).play () A π s) :=
  service_within good () A (mirror_cheap A.length) π hπ s

def rnd (s : ℕ) : ℕ := ((s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64) / 4096

def policy (n s : ℕ) : Policy := fun seen =>
  let code := seen.foldl (fun c r => match r with | .ack => (3 * c + 1) % 1009 | .len k => (3 * c + 5 + 7 * k) % 1009) s
  if 10 < seen.length && code % 11 = 7 then none
  else if code % 3 = 0 then some (.ask (rnd code % (n + 1)) (rnd (code + 1) % n))
  else some (.assign (rnd (code + 2) % n) (rnd (code + 3) % 4 : ℕ))

#eval show IO Unit from do
  let mut ok := 0; let mut asks := 0; let mut b1 := 0; let mut b2 := 0
  for s in List.range 150 do
    let n := 1 + s % 5
    let A : List ℤ := (List.range n).map fun i => ((rnd (s + 50 * i) % 4 : ℕ) : ℤ)
    let L := (service good).play () A (policy n s) 25
    if Exact A (policy n s) 25 L then ok := ok + 1
    asks := asks + (askSteps L).length
    let L' := (List.range 26).map fun i => L.take i
    unless L'.all fun P => updSteps P ≤ numUpd P * (280 * lg n ^ 2 + 1) do throw <| IO.userError "account"
    if !decide (Exact A (policy n s) 25 ((service (mirror fun z => z.fill)).play () A (policy n s) 25)) then b1 := b1 + 1
    if !decide (Exact A (policy n s) 25 ((service (mirror fun z => z.slot % 4 ≠ 3)).play () A (policy n s) 25)) then b2 := b2 + 1
  IO.println s!"services: {ok} of 150 exact, {asks} queries; wrong indices noticed: no erasing {b1}, slots ignored {b2}"
  unless ok = 150 && 100 ≤ asks && 5 ≤ b1 && 5 ≤ b2 do throw <| IO.userError "services"

#eval IO.println "BELOW Service OK"
