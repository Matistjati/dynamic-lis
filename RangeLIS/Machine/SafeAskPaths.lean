import RangeLIS.Machine.SafeAskConv

/-!
# Word-size conditions of a query (3): bisection

`LvlSafe n c S V d₀ d₁ d₂`: the three steps `V` of a level are safe (`d₀`, `d₁`, `d₂` are their conditions) on the blocks that `S` describes, for the arguments that the contract of
the level allows (`SweepGood`, `OldGood`, `CertsGood` in `AlgSpec.lean`), with values at most `n`, and with a cost at most `c`. The cost is in the contract because the lengths of lists
are bounded by it.

`paths_safe`: then `paths` is safe for ordered asks. The numbers: ends of spans, below the number of asks, and their sums. That the level is asked only for legal midpoints is `V3.Inv`, the
invariant of the proof that `paths` is right.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n c : ℕ} {C : Type}

/-- The steps of a level are safe under their contracts. -/
structure LvlSafe (n c : ℕ) (S : Block C → Alg.View → Prop) (V : Lvl C) (d₀ : Block C → Bool → List Mid → Prop) (d₁ : Block C → Bool → Ask → Prop)
    (d₂ : Block C → Bool → List (List ℕ × List ℕ) → Prop) : Prop where
  sweep : ∀ b v, S b v → ∀ rev ms, V3.Legal n b v rev ms → (∀ m ∈ ms, Light n m.ask.job.runs) → (V.sweep b rev ms).cost ≤ c → d₀ b rev ms
  old : ∀ b v, S b v → ∀ rev a, AskOK n b rev a → Light n a.job.runs → (V.old b rev a).cost ≤ c → d₁ b rev a
  certs : ∀ b v, S b v → ∀ rev (ps : List (List ℕ × List ℕ)), (∀ p ∈ ps, PairOK n v p) → ps.Pairwise (fun p p' => ∀ t ≤ v.k, bdF p.2 t ≤ bdF p'.1 t) →
    (V.certs b rev ps).cost ≤ c → d₂ b rev ps

/-- One call of a `traverseL` costs at most what all cost. -/
theorem cost_mem {α β : Type} (f : α → Steps β) {l : List α} {x : α} (h : x ∈ l) : (f x).cost + l.length + 1 ≤ (traverseL f l).cost := by
  rw [cost_traverseL]
  have := List.single_le_sum (l := l.map fun x => (f x).cost) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)
  omega

variable {N : ℕ}

/-! ### Spans -/

/-- The spans lie below `N`. -/
def Below (N : ℕ) (L : List (ℕ × ℕ)) : Prop := ∀ s ∈ L, s.1 ≤ s.2 ∧ s.2 < N

theorem spanMid_safe (hN : 2 * N ≤ 2 ^ (σ.L - 1)) {s : ℕ × ℕ} (h : s.1 ≤ s.2 ∧ s.2 < N) : spanMid.Safe σ s := Setting.nat (by omega)

theorem midOf_safe (hN : 2 * N ≤ 2 ^ (σ.L - 1)) {A : Array Ask} {res : Array Alg.Path} {s : ℕ × ℕ} (h : s.1 ≤ s.2 ∧ s.2 < N) : midOf.Safe σ A res s :=
  ⟨spanMid_safe hN h, Setting.nat (by omega), fun _ => Setting.nat (by omega)⟩

theorem writeMids_safe (hN : 2 * N ≤ 2 ^ (σ.L - 1)) {L : List (ℕ × ℕ)} (h : Below N L) (ps : List Alg.Path) (res : Array Alg.Path) : writeMids.Safe σ L ps res := by
  refine ⟨fun L _ _ => Below N L, h, fun L ps res h => ⟨?_, ?_⟩⟩
  · rintro s L rfl _ _ rfl; exact spanMid_safe hN (h s List.mem_cons_self)
  · rintro s L rfl _ _ rfl _ _; exact fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem nextSpans_safe (hN : 2 * N ≤ 2 ^ (σ.L - 1)) {L : List (ℕ × ℕ)} (h : Below N L) : nextSpans.Safe σ L := by
  refine ⟨Below N, h, fun L h => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> rintro s L rfl
  · exact fun s hs => h s (List.mem_cons_of_mem _ hs)
  · exact spanMid_safe hN (h s List.mem_cons_self)
  · exact fun _ => spanMid_safe hN (h s List.mem_cons_self)
  · intro h1; have := h s List.mem_cons_self; exact Setting.nat (by omega)
  · exact spanMid_safe hN (h s List.mem_cons_self)
  · exact fun _ => spanMid_safe hN (h s List.mem_cons_self)

/-! ### Bisection -/

variable {S : Block C → Alg.View → Prop} {V : Lvl C} {d₀ : Block C → Bool → List Mid → Prop} {d₁ : Block C → Bool → Ask → Prop}
  {d₂ : Block C → Bool → List (List ℕ × List ℕ) → Prop} {b : Block C} {v : Alg.View} {rev : Bool} {asks : List Ask}

theorem pathGo_safe (hB : Ample σ n c) (hV : LvlGood n S V) (H : LvlSafe n c S V d₀ d₁ d₂) (hb : S b v) (h1 : ∀ a ∈ asks, AskOK n b rev a) (h2 : asks.Pairwise Ask.Le)
    (h3 : ∀ a ∈ asks, Light n a.job.runs) (hl : asks.length ≤ c) {fuel : ℕ} {L : List (ℕ × ℕ)} {res : Array Alg.Path} {solved : ℕ → Prop} (I : V3.Inv n v rev asks solved L res)
    (hc : (pathGo V b rev asks.toArray fuel L res).cost ≤ c) : pathGo.Safe σ C V b rev asks.toArray fuel L res d₀ d₁ d₂ := by
  have F := V3.facts_of factsStmt (hV.frame b v hb) rev
  have hN : 2 * asks.length ≤ 2 ^ (σ.L - 1) := by have := hB.len; omega
  refine ⟨fun b' rev' A fuel L res => b' = b ∧ rev' = rev ∧ A = asks.toArray ∧ (∃ solved, V3.Inv n v rev asks solved L res) ∧ (pathGo V b rev A fuel L res).cost ≤ c,
    ⟨rfl, rfl, rfl, ⟨_, I⟩, hc⟩, ?_⟩
  clear I hc
  rintro b' rev' _ fuel L res ⟨rfl, rfl, rfl, ⟨solved, I⟩, hc⟩
  have hL : Below asks.length L := I.gap.1
  have leg := I.legal F h1 h2
  have ce : ∀ k, fuel = k + 1 → ¬L.isEmpty = true → (V.sweep b' rev' (L.map (midOf asks.toArray res))).cost ≤ c ∧
      (pathGo V b' rev' asks.toArray k (nextSpans L).val (writeMids L (V.sweep b' rev' (L.map (midOf asks.toArray res))).val res).val).cost ≤ c := by
    rintro k rfl h
    simp only [pathGo, h, cost_bind, cost_tick, cost_mapL, val_mapL, Bool.false_eq_true, ite_false] at hc
    constructor <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intros; exact mapL_safe σ fun s hs => midOf_safe hN (hL s hs)
  · rintro k rfl h _ rfl
    refine H.sweep b' v hb rev' _ leg (fun m hm => ?_) (ce k rfl h).1
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (show m ∈ L.map (midOf asks.toArray res) from hm)
    have h4 := hL s hs
    have h5 : Corridor.spanMid s < asks.length := by unfold Corridor.spanMid; omega
    rw [V3.midOf_ask, V3.askAt_eq h5]
    exact h3 _ (List.getElem_mem h5)
  · intros; exact writeMids_safe hN hL _ _
  · intros; exact nextSpans_safe hN hL
  · rintro k rfl h _ rfl _ rfl _ rfl _ rfl
    refine ⟨rfl, rfl, rfl, ⟨fun i => solved i ∨ ∃ s ∈ L, i = Corridor.spanMid s, ?_⟩, (ce k rfl h).2⟩
    rw [V3.nextSpans_val]
    exact I.next (hV.sweep b' v hb rev' _ leg.1 leg.2)

/-- **`paths` is safe** if the steps of the level are. -/
theorem paths_safe (hB : Ample σ n c) (hV : LvlGood n S V) (H : LvlSafe n c S V d₀ d₁ d₂) (hb : S b v) (h1 : ∀ a ∈ asks, AskOK n b rev a) (h2 : asks.Pairwise Ask.Le)
    (h3 : ∀ a ∈ asks, Light n a.job.runs) (hc : (paths V b rev asks).cost ≤ c) : paths.Safe σ C V b rev asks d₀ d₁ d₂ := by
  have key : ¬asks.isEmpty = true → 1 ≤ asks.length ∧ asks.length ≤ c ∧ (pathGo V b rev asks.toArray ((log2S asks.toArray.size).val + 1) [(0, asks.toArray.size - 1)]
      (List.replicate asks.toArray.size (default : Alg.Path)).toArray).cost ≤ c := by
    intro h
    have hN : 1 ≤ asks.length := List.length_pos_iff.2 fun e => h (by rw [e]; rfl)
    simp only [paths, h, cost_bind, cost_tick, cost_toArrayL, val_toArrayL, cost_replicateL, val_replicateL, Bool.false_eq_true, ite_false] at hc
    exact ⟨hN, by omega, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro h _ rfl
    exact (hB.log2 (by rw [val_toArrayL, List.size_toArray]; exact (key h).2.1)).1
  · rintro h _ rfl _ rfl
    exact Setting.down_nat (hB.log2 (x := (toArrayL asks).val.size) (by rw [val_toArrayL, List.size_toArray]; exact (key h).2.1)).2 (by omega)
  · rintro h _ rfl _ rfl _ rfl _ rfl
    obtain ⟨k1, k2, k3⟩ := key h
    refine pathGo_safe hB hV H hb h1 h2 h3 k2 (solved := fun _ => False) ?_ k3
    exact V3.Inv.start k1 (by simp)

end RangeLIS.Machine
