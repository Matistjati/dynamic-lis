import RangeLIS.BelowHalf.StoreArr
import RangeLIS.CubeBlock.SelRun

/-!
# B1, chronological versions

**Paper:** `sec:versions`.

Source: B1: "Store the touched terms and their generation and clock versions by local event indices. For an incident subprogram, bisection on its event log locates the last state as of a requested date."

`Log α`: the versions `0 … size` of a thing with their dates; version `0` is that of the birth.  `find s`: the number of the last version whose date is at most `s`.  An array with sharing, so every old log stays.
`peek s` is the same version without a price.  Only the statements use it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps
open RangeLIS.BelowHalf.Store (Table tableGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (last Cheap)
open DynLIS.CubeBlock.K5 (last_does)

variable {α : Type}

structure Log (α : Type) where
  size : ℕ
  tab : Table (ℕ × α)

namespace Log

/-- The birth at the date `s₀`; at most `n` later versions. -/
def start (n s₀ : ℕ) (x : α) : Steps (Log α) := do
  let T ← Table.start 0 n
  let T' ← T.put 0 (s₀, x)
  return ⟨0, T'⟩

/-- A new version at the date `s`. -/
def push (L : Log α) (s : ℕ) (x : α) : Steps (Log α) := do
  tick
  let T ← L.tab.put (L.size + 1) (s, x)
  return ⟨L.size + 1, T⟩

/-- Version number `i` with its date. -/
def get (L : Log α) (i : ℕ) : Steps (Option (ℕ × α)) := L.tab.get i

/-- The number of the last version at or before the date `s`. -/
def find (L : Log α) (s : ℕ) : Steps ℕ := do
  let r ← last 0 L.size fun i => do
    let v ← L.tab.get i
    return decide ((v.map Prod.fst).getD 0 ≤ s)
  return r.toNat

/-- The version as of the date `s`. -/
def at_ (L : Log α) (s : ℕ) : Steps (Option α) := do
  let i ← L.find s
  let v ← L.get i
  return v.map Prod.snd

/-- The last version. -/
def top (L : Log α) : Steps (Option α) := do
  let v ← L.get L.size
  return v.map Prod.snd

/-- The version as of the date `s`, as a value. -/
def peek (L : Log α) (s : ℕ) : Option α := (L.at_ s).val

/-- `k` versions from number `i` on. -/
def seg (L : Log α) : ℕ → ℕ → Steps (List α)
  | 0, _ => do tick; return []
  | k + 1, i => do
    tick
    let v ← L.get i
    let r ← L.seg k (i + 1)
    match v with
    | none => return r
    | some v => return v.2 :: r

/-- The versions after the date `u` and up to `s`. -/
def between (L : Log α) (u s : ℕ) : Steps (List α) := do
  let i ← L.find u
  let j ← L.find s
  L.seg (j - i) (i + 1)

/-- **`L` has the versions `ver 0 … ver L.size` with the dates `date 0 < date 1 < …`.** -/
structure Is (n : ℕ) (L : Log α) (date : ℕ → ℕ) (ver : ℕ → α) : Prop where
  few : L.size ≤ n
  mono : StrictMono date
  tab : ∃ F, Table.Is 0 n L.tab F ∧ ∀ i ≤ L.size, F i = some (date i, ver i)

/-- The price of a log. -/
def price : {P : Price // ∀ (α : Type) (n : ℕ), (∀ (s₀ : ℕ) (x : α) (date : ℕ → ℕ) (ver : ℕ → α), StrictMono date → date 0 = s₀ → ver 0 = x →
      (start n s₀ x).val.Is n date ver ∧ (start n s₀ x).val.size = 0 ∧ (start n s₀ x).cost ≤ P.unit n 0) ∧
    ∀ (L : Log α) (date : ℕ → ℕ) (ver : ℕ → α), L.Is n date ver →
      (∀ s x, L.size < n → date (L.size + 1) = s → ver (L.size + 1) = x → (L.push s x).val.Is n date ver ∧ (L.push s x).val.size = L.size + 1 ∧ (L.push s x).cost ≤ P.unit n 0) ∧
      (∀ i ≤ L.size, (L.get i).val = some (date i, ver i) ∧ (L.get i).cost ≤ P.unit n 0) ∧
      ∀ s, date 0 ≤ s → ((L.find s).val ≤ L.size ∧ date (L.find s).val ≤ s ∧ (L.find s).val = Nat.findGreatest (fun i => date i ≤ s) L.size) ∧ (L.find s).cost ≤ P.unit n 0} := by
  obtain ⟨P, hP⟩ := tableGood
  obtain ⟨Q, hQ⟩ : Cheap fun n κ => 2 * P.unit n κ + (lg n * (P.unit n κ + 1) + 1) + 1 := by cheap
  refine ⟨Q, fun α n => ?_⟩
  have le := hQ n 0
  beta_reduce at le
  have good := hP (ℕ × α) n 0 n (Int.natCast_nonneg n) (by omega)
  refine ⟨fun s₀ x date ver mono h0 h1 => ?_, fun L date ver H => ?_⟩
  · obtain ⟨⟨a1, a2⟩, g⟩ := good
    obtain ⟨-, p⟩ := g _ _ a1 0 le_rfl (Int.natCast_nonneg n)
    obtain ⟨p1, p2⟩ := p (s₀, x)
    refine ⟨⟨Nat.zero_le _, mono, _, p1, fun i hi => ?_⟩, rfl, ?_⟩
    · have : i = 0 := Nat.le_zero.1 hi
      subst this; simp [h0, h1]
    · simp only [start, cost_bind, cost_pure]; omega
  · obtain ⟨F, T, hF⟩ := H.tab
    have g := fun (i : ℕ) (hi : i ≤ n) => good.2 _ _ T (i : ℤ) (Int.natCast_nonneg i) (by omega)
    have get : ∀ i ≤ L.size, (L.get i).val = some (date i, ver i) ∧ (L.get i).cost ≤ P.unit n 0 := fun i hi => by
      obtain ⟨g1, -⟩ := g i (hi.trans H.few)
      exact ⟨g1.1.trans (hF i hi), g1.2⟩
    refine ⟨fun s x hs hd hv => ?_, fun i hi => ⟨(get i hi).1, (get i hi).2.trans (by omega)⟩, fun s hs => ?_⟩
    · obtain ⟨-, p⟩ := g (L.size + 1) hs
      obtain ⟨p1, p2⟩ := p (s, x)
      refine ⟨⟨hs, H.mono, _, p1, fun i hi => ?_⟩, rfl, ?_⟩
      · beta_reduce
        by_cases e : i = L.size + 1
        · subst e; simp [hd, hv]
        · have hi' : i ≤ L.size + 1 := hi
          rw [if_neg (by push_cast; omega)]; exact hF i (by omega)
      · simp only [push, cost_bind, cost_tick, cost_pure]
        push_cast at p2; omega
    · have srch := last_does (p := fun i : ℤ => (do let v ← L.tab.get i; return decide ((v.map Prod.fst).getD 0 ≤ s) : Steps Bool)) (lo := 0) (hi := L.size) (κ := P.unit n 0) (N := n)
        (G := fun i => date i.toNat ≤ s) (by have := H.few; omega) (by omega) (fun i h1 h2 => by
          obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
          have := get k (by omega)
          simp only [get, Log.get] at this
          refine ⟨?_, ?_⟩
          · simp only [val_bind, val_pure, decide_eq_true_eq]
            rw [this.1]; simp
          · simp only [cost_bind, cost_pure]; have := this.2; omega) fun i j h1 h2 _ h => le_trans (H.mono.monotone (Int.toNat_le_toNat h2)) h
      obtain ⟨⟨r1, r2, r3⟩, r4⟩ := srch
      have z := (r3 0 le_rfl (Int.natCast_nonneg _)).2 (by simpa using hs)
      simp only [find, val_bind, val_pure, cost_bind, cost_pure]
      set r := (last 0 (L.size : ℤ) fun i : ℤ => (do let v ← L.tab.get i; return decide ((v.map Prod.fst).getD 0 ≤ s) : Steps Bool)).val with hr
      have k1 : r.toNat ≤ L.size := by omega
      have k2 : date r.toNat ≤ s := (r3 r z r2).1 le_rfl
      refine ⟨⟨k1, k2, ?_⟩, by omega⟩
      refine (Nat.findGreatest_eq_iff.2 ⟨k1, fun _ => k2, fun m h1 h2 h3 => ?_⟩).symm
      have := (r3 m (Int.natCast_nonneg m) (by omega)).2 (by simpa using h3)
      omega

end Log

end RangeLIS.Curve.Little
