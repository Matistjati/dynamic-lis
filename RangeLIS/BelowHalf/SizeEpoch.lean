module

public import RangeLIS.BelowHalf.SizeLeaf
public import RangeLIS.BelowHalf.SizeLowMain

/-!
# The size of the numbers in an epoch of `rangeLisS`, on every tape

An epoch is a partition and one state for each term. It is built from the mirror and lives for at most `E` phases.

* **`EpochSize env k G`**: after `k` phases. The partition: coordinates and dividers between 0 and `2 n`, points of the grid, numbers of terms below the number of terms (`PartSize`). Each state is
  a leaf, a low or a high term of the right size (`TermSize`), after at most `k` own phases.
* **`epoch_new`**: from the points of any mirror, for any random words. **`epoch_push`**: one phase of the grid. No certificate and no invariant about answers is used.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS
open PivotAlg (lg)
open Odds (gridN)
open Scale (side)

/-- **A state of a term after at most `k` phases**, in an epoch of `env.E` phases. -/
def TermSize (env : Env) (k : ℕ) : (joinT leafTerms lowTerms highTerms).State → Prop
  | .leaf x => ∃ j ≤ k, LeafSize env env.n j x
  | .low x => ∃ j ≤ k, LowSize env env.E j x
  | .high x => ∃ j ≤ k, HighSize env env.E j x

theorem TermSize.mono {env : Env} {k k' : ℕ} (h : k ≤ k') : ∀ {s : (joinT leafTerms lowTerms highTerms).State}, TermSize env k s → TermSize env k' s
  | .leaf _, ⟨j, a, b⟩ => ⟨j, a.trans h, b⟩
  | .low _, ⟨j, a, b⟩ => ⟨j, a.trans h, b⟩
  | .high _, ⟨j, a, b⟩ => ⟨j, a.trans h, b⟩

/-- What is asked of the parameters. `Env.std` has it (`std_large`). -/
structure Env.Large (env : Env) : Prop where
  wide : env.Wide
  short : env.n + env.E ≤ 2 * leafH env.n + 1

/-- A term with its divider in the grid. -/
structure Seated (env : Env) (e : Entry) : Prop where
  within : Within env e
  mid : (0 ≤ e.term.h ∧ e.term.h ≤ 2 * env.n) ∧ 0 ≤ e.term.v ∧ e.term.v ≤ 2 * env.n
  few : e.pts.length ≤ env.n

theorem grid_leaf (n : ℕ) : 24 * n + 2 ≤ leafH n ∧ gridN n ≤ leafH n := by unfold leafH gridN; omega

theorem term_new {env : Env} (hW : env.Large) {e : Entry} (he : Seated env e) : TermSize env 0 ((joinT leafTerms lowTerms highTerms).build env e).val := by
  have g := grid_leaf env.n
  have x := hW.wide.X
  obtain ⟨s1, s2, s3⟩ := he.within.span
  cases k : e.term.kind with
  | leaf =>
    have q : ((joinT leafTerms lowTerms highTerms).build env e).val = .leaf (leafTerms.build env e).val := by simp only [joinT, k]; rfl
    rw [q]
    refine ⟨0, le_rfl, leaf_new (by omega) (by have := hW.short; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega) (fun z hz => ?_) he.few⟩
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.within.cols z hz
    rw [abs_le, abs_le]; omega
  | low =>
    have q : ((joinT leafTerms lowTerms highTerms).build env e).val = .low (lowTerms.build env e).val := by simp only [joinT, k]; rfl
    rw [q]
    exact ⟨0, le_rfl, low_new hW.wide he.within he.mid.1 env.E⟩
  | high =>
    have q : ((joinT leafTerms lowTerms highTerms).build env e).val = .high (highTerms.build env e).val := by simp only [joinT, k]; rfl
    rw [q]
    exact ⟨0, le_rfl, final_new hW.wide he.within env.E⟩

/-- A point of the grid of `env`. -/
def OnGrid (env : Env) (z : Point) : Prop := (0 < z.1 ∧ z.1 ≤ env.X) ∧ 0 < z.2 ∧ z.2 ≤ 2 * env.n

theorem term_push {env : Env} (hW : env.Large) {k : ℕ} (hk : k + 1 ≤ env.E) {z : Point} (hz : OnGrid env z) (up : Bool) : ∀ {s : (joinT leafTerms lowTerms highTerms).State},
    TermSize env k s → TermSize env (k + 1) ((joinT leafTerms lowTerms highTerms).edit env s z up).val := by
  have g := grid_leaf env.n
  have x := hW.wide.X
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
  intro s h
  match s, h with
  | .leaf y, ⟨j, a, b⟩ =>
    exact ⟨j + 1, by omega, leaf_push (by omega) (by have := hW.short; omega) b ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩ up⟩
  | .low y, ⟨j, a, b⟩ => exact ⟨j + 1, by omega, low_push b (by omega) ⟨a3, a4⟩ (by rw [abs_le]; omega) up⟩
  | .high y, ⟨j, a, b⟩ => exact ⟨j + 1, by omega, final_push hW.wide b (by omega) ⟨a3, a4⟩ up⟩

/-! ### The partition -/

theorem divs_in {Z : List Point} {x₀ x₁ : ℤ} {B S P Q : ℕ} {a b : ℤ} {p : Part} (h : IsPart Z x₀ x₁ B S P Q a b p) : ∀ c ∈ p.divs, a ≤ c ∧ c ≤ b := by
  induction h with
  | leaf => intro c hc; simp [Part.divs] at hc
  | node h1 h2 h3 h4 h5 h6 h7 ih1 ih2 =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · rcases List.mem_append.1 hc with hc | hc
      · have := ih1 c hc; omega
      · have := ih2 c hc; omega

/-- **The partition.** `shape` and `nums` are what a phase needs to find its terms. -/
structure PartSize (env : Env) (p : Part) : Prop where
  shape : ∃ Z Q, IsPart Z 0 env.X env.B env.S env.P Q 0 (2 * env.n) p
  nums : p.entries.map Entry.id = List.range' 0 p.entries.length
  count : p.entries.length ≤ 1 + 6 * (2 * env.n + 1) * env.n ^ 2
  entries : ∀ e ∈ p.entries, Seated env e
  divs : ∀ c ∈ p.divs, 0 ≤ c ∧ c ≤ 2 * env.n

theorem seated_of {env : Env} {Z : List Point} (hs : Sorted Z) (hZ : ∀ z ∈ Z, OnGrid env z) (hn : Z.length ≤ env.n) {H : ℤ → ℤ → ℤ} {B S P : ℕ} {e : Entry}
    (h : TermOk H B S P 0 (2 * env.n) Z e) : Seated env e := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.bounds
  exact ⟨within_ok h hs hZ, by omega, by rw [h.pts]; exact (List.length_filter_le _ _).trans hn⟩

theorem part_new {env : Env} (hB : 2 ≤ env.B) (hS : 0 < env.S) {Z : List Point} (hs : Sorted Z) (hZ : ∀ z ∈ Z, OnGrid env z) (hn : Z.length ≤ env.n) :
    PartSize env (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1 := by
  have full : band Z 0 (2 * env.n) = Z := List.filter_eq_self.2 fun z hz => decide_eq_true (hZ z hz).2
  have sp := partS_spec (B := env.B) (S := env.S) (P := env.P) hB hS hs (x₀ := 0) (x₁ := env.X) (by positivity) (fun z hz => (hZ z hz).1) hn (2 * env.n + 1) 0 (2 * env.n) 0 (by positivity) (by omega)
  obtain ⟨i1, i2⟩ := next_eq env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 (band Z 0 (2 * env.n))
  have c := (part_size (H := 2 * env.n) env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z (by omega) (by omega) fun z hz => by have := (hZ z hz).2; rw [abs_le]; omega).2.1
  rw [full] at sp i1 i2
  refine ⟨⟨Z, _, sp⟩, i1, ?_, fun e he => seated_of hs hZ hn (sp.entry e he), divs_in sp⟩
  have := Nat.mul_le_mul_left (6 * (2 * env.n + 1)) (Nat.pow_le_pow_left hn 2)
  omega

/-! ### The epoch -/

/-- **An epoch after `k` phases.** -/
structure EpochSize (env : Env) (k : ℕ) (G : epochS.State) : Prop where
  part : PartSize env G.part
  size : G.terms.size = G.part.entries.length
  terms : ∀ (i : ℕ) s, G.terms.getD i none = some s → TermSize env k s

/-- **A new epoch.** -/
theorem epoch_new {env : Env} (hW : env.Large) (hB : 2 ≤ env.B) (hS : 0 < env.S) {Z : List Point} (hs : Sorted Z) (hZ : ∀ z ∈ Z, OnGrid env z) (hn : Z.length ≤ env.n) :
    EpochSize env 0 (epochS.opn env Z).val := by
  have p := part_new hB hS hs hZ hn
  have l := (listS_spec (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1 []).1
  rw [List.append_nil] at l
  simp only [epochS, epochOps, val_bind, val_pure, val_traverseL, val_toArrayL, l]
  refine ⟨p, by simp, fun i s h => ?_⟩
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at h
  cases he : (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1.entries[i]? with
  | none => rw [he] at h; simp at h
  | some e =>
    rw [he] at h
    obtain rfl : _ = s := by simpa using h
    exact term_new hW (p.entries e (List.mem_of_getElem? he))

/-- The terms of a list with different numbers get one phase each. -/
theorem editAll_size {env : Env} (hW : env.Large) {k : ℕ} (hk : k + 1 ≤ env.E) {z : Point} (hz : OnGrid env z) (up : Bool) : ∀ (es : List Entry) (A : Array (Option (joinT leafTerms lowTerms highTerms).State)),
    (es.map Entry.id).Nodup → (∀ (i : ℕ) s, A.getD i none = some s → TermSize env (k + 1) s ∧ (i ∈ es.map Entry.id → TermSize env k s)) →
      let r := (editAll (joinT leafTerms lowTerms highTerms) env z up es A).val; r.size = A.size ∧ ∀ (i : ℕ) s, r.getD i none = some s → TermSize env (k + 1) s
  | [], A, _, h => ⟨rfl, fun i s e => (h i s e).1⟩
  | e :: es, A, nd, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [editAll]
    simp only [val_bind]
    cases ha : A.getD e.id none with
    | none => exact editAll_size hW hk hz up es A n2 fun i s q => ⟨(h i s q).1, fun m => (h i s q).2 (List.mem_cons_of_mem _ m)⟩
    | some s =>
      simp only [val_bind, val_writeA]
      have new := term_push hW hk hz up ((h _ s ha).2 (by simp))
      obtain ⟨a, b⟩ := editAll_size hW hk hz up es (A.setIfInBounds e.id (some ((joinT leafTerms lowTerms highTerms).edit env s z up).val)) n2 fun i s' q => by
        by_cases hi : e.id = i
        · subst hi
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_pos rfl] at q
          split_ifs at q
          · obtain rfl : _ = s' := by simpa using q
            exact ⟨new, fun m => absurd m n1⟩
          · simp at q
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_neg hi, ← Array.getD_eq_getD_getElem?] at q
          exact ⟨(h i s' q).1, fun m => (h i s' q).2 (List.mem_cons_of_mem _ m)⟩
      exact ⟨a.trans (by simp), b⟩

/-- **One phase.** -/
theorem epoch_push {env : Env} (hW : env.Large) {k : ℕ} (hk : k + 1 ≤ env.E) {z : Point} (hz : OnGrid env z) (up : Bool) {G : epochS.State} (h : EpochSize env k G) :
    EpochSize env (k + 1) (epochS.push env G z up).val := by
  obtain ⟨Z, Q, sp⟩ := h.part.shape
  have i := (incidentS_spec sp z.2 (Account.heights_lt env.n)).1
  have nd : ((incidentS z.2 G.part).val.map Entry.id).Nodup := by
    rw [i]
    exact (List.filter_sublist.map Entry.id).nodup (by rw [h.part.nums]; exact List.nodup_range')
  obtain ⟨a, b⟩ := editAll_size hW hk hz up (incidentS z.2 G.part).val G.terms nd fun i s q => ⟨(h.terms i s q).mono (Nat.le_succ k), fun _ => h.terms i s q⟩
  exact ⟨h.part, a.trans h.size, b⟩

end RangeLIS.BelowHalf.Frame
