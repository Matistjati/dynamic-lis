import RangeLIS.Machine.SafeAskTest

/-!
# Word-size conditions of a query (5): screening a batch by its hulls

`screenWith_safe`: for ordered good boxes, `screenWith` is safe if its test is (`dom`) on every list of ordered good boxes that it can pay for, and answers every box. The new numbers are ends of
spans, below the number of boxes. `nodeScreen_safe`: with the test of a level.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n c N : ℕ}

/-! ### Passes over the spans -/

theorem writeSpan_safe {α : Type} (x : α) {cnt i : ℕ} (h : i + cnt ≤ 2 ^ (σ.L - 1)) (A : Array α) : writeSpan.Safe σ α x cnt i A := by
  refine ⟨fun _ cnt i _ => i + cnt ≤ 2 ^ (σ.L - 1), h, fun _ cnt i _ h => ⟨?_, ?_⟩⟩
  · rintro k rfl _ _; omega
  · rintro k rfl; exact Setting.nat (by omega)

theorem writeSpans_safe (hN : 2 * N ≤ 2 ^ (σ.L - 1)) {sv : List ((ℕ × ℕ) × Option ℤ)} (h : ∀ t ∈ sv, t.1.1 ≤ t.1.2 ∧ t.1.2 < N) (A : Array (Option ℤ)) : writeSpans.Safe σ sv A := by
  refine ⟨fun sv _ => ∀ t ∈ sv, t.1.1 ≤ t.1.2 ∧ t.1.2 < N, h, fun sv A h => ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro _ sv rfl s v rfl _; exact fun t ht => h t (List.mem_cons_of_mem _ ht)
  · rintro _ sv rfl s v rfl c rfl
    have := h _ List.mem_cons_self
    exact Setting.nat (by dsimp only at this; omega)
  · rintro _ sv rfl s v rfl c rfl
    have := h _ List.mem_cons_self
    exact writeSpan_safe _ (by dsimp only at this; omega) _
  · rintro _ sv rfl s v rfl c rfl _ _; exact fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem halves_safe (hN : 2 * N ≤ 2 ^ (σ.L - 1)) {sv : List ((ℕ × ℕ) × Option ℤ)} (h : ∀ t ∈ sv, t.1.1 ≤ t.1.2 ∧ t.1.2 < N) : halves.Safe σ sv := by
  refine ⟨fun sv => ∀ t ∈ sv, t.1.1 ≤ t.1.2 ∧ t.1.2 < N, h, fun sv h => ⟨?_, ?_, ?_, ?_⟩⟩ <;> rintro _ sv rfl s v rfl
  · exact fun t ht => h t (List.mem_cons_of_mem _ ht)
  · exact fun _ => spanMid_safe hN (h _ List.mem_cons_self)
  · exact fun _ => spanMid_safe hN (h _ List.mem_cons_self)
  · intro h1
    have := h _ List.mem_cons_self
    exact Setting.nat (by unfold Alg.spanMid; dsimp only at this; omega)

/-! ### The bisection -/

variable {tst : List Box → Steps (List (Option ℤ))} {dom : List Box → Prop} {qs : List Box}

theorem screenGo_safe (hB : Ample σ n c) (hq : V8.Batch n qs) (hl : qs.length ≤ c) (hd : ∀ hs, V8.Batch n hs → (tst hs).cost ≤ c → dom hs)
    (ha : ∀ hs, V8.Batch n hs → (tst hs).val.length = hs.length) {fuel : ℕ} {L : List (ℕ × ℕ)} (hL : V8.SpansOK qs.length L) {ans : Array (Option ℤ)}
    (hc : (screenGo tst qs.toArray fuel L ans).cost ≤ c) : screenGo.Safe σ tst qs.toArray fuel L ans dom := by
  have hN : 2 * qs.length ≤ 2 ^ (σ.L - 1) := by have := hB.len; omega
  refine ⟨fun A fuel L ans => A = qs.toArray ∧ V8.SpansOK qs.length L ∧ (screenGo tst A fuel L ans).cost ≤ c, ⟨rfl, hL, hc⟩, ?_⟩
  clear hL hc
  rintro _ fuel L ans ⟨rfl, hL, hc⟩
  have hH := hq.hull hL
  have e : (zipL L (tst (L.map (hullOf qs.toArray))).val).val.map Prod.fst = L := by rw [V8.val_zipL]; exact V8.answered_fst (ha _ hH)
  have hz : ∀ t ∈ (zipL L (tst (L.map (hullOf qs.toArray))).val).val, t.1.1 ≤ t.1.2 ∧ t.1.2 < qs.length := fun t ht => hL.1 t.1 (e ▸ List.mem_map_of_mem ht)
  have ce : ∀ k, fuel = k + 1 → ¬L.isEmpty = true → (tst (L.map (hullOf qs.toArray))).cost ≤ c ∧
      (screenGo tst qs.toArray k (halves (zipL L (tst (L.map (hullOf qs.toArray))).val).val).val (writeSpans (zipL L (tst (L.map (hullOf qs.toArray))).val).val ans).val).cost ≤ c := by
    rintro k rfl h
    simp only [screenGo, h, cost_bind, cost_tick, val_mapL, Bool.false_eq_true, ite_false] at hc
    constructor <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intros; exact mapL_safe σ fun _ _ => trivial
  · rintro k rfl h _ rfl; exact hd _ hH (ce k rfl h).1
  · rintro k rfl h _ rfl _ rfl _ rfl; exact writeSpans_safe hN hz _
  · rintro k rfl h _ rfl _ rfl _ rfl; exact halves_safe hN hz
  · rintro k rfl h _ rfl _ rfl _ rfl _ rfl _ rfl
    exact ⟨rfl, V8.SpansOK.next (by rw [val_mapL, e]; exact hL), (ce k rfl h).2⟩

/-- **Screening is safe** if the test is. -/
theorem screenWith_safe (hB : Ample σ n c) (hq : V8.Batch n qs) {d : ℕ} (hd : ∀ hs, V8.Batch n hs → (tst hs).cost ≤ c → dom hs)
    (ha : ∀ hs, V8.Batch n hs → (tst hs).val.length = hs.length) (hc : (screenWith tst d qs).cost ≤ c) : screenWith.Safe σ tst d qs dom := by
  have key : ¬(d = 0 ∨ qs.isEmpty = true) → 1 ≤ qs.length ∧ qs.length ≤ c ∧ (screenGo tst qs.toArray ((log2S qs.toArray.size).val + 2) [(0, qs.toArray.size - 1)]
      (List.replicate qs.toArray.size (none : Option ℤ)).toArray).cost ≤ c := by
    intro h
    have hN : 1 ≤ qs.length := List.length_pos_iff.2 fun e => h (.inr (by rw [e]; rfl))
    simp only [screenWith, h, cost_bind, cost_tick, cost_toArrayL, val_toArrayL, cost_replicateL, val_replicateL, ite_false] at hc
    exact ⟨hN, by omega, by omega⟩
  have l2 : ¬(d = 0 ∨ qs.isEmpty = true) → log2S.Safe σ (toArrayL qs).val.size ∧ σ.fits ↑((log2S (toArrayL qs).val.size).val + 2) := fun h =>
    hB.log2 (by rw [val_toArrayL, List.size_toArray]; exact (key h).2.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _; exact mapL_safe σ fun _ _ => trivial
  · rintro h _ rfl; exact (l2 h).1
  · rintro h _ rfl _ rfl; exact (l2 h).2
  · rintro h _ rfl _ rfl _ rfl _ rfl
    obtain ⟨k1, k2, k3⟩ := key h
    refine screenGo_safe hB hq k2 hd ha ⟨fun s hs => ?_, List.pairwise_singleton _ _⟩ k3
    rw [List.mem_singleton.1 hs]
    exact ⟨Nat.zero_le _, by rw [val_toArrayL, List.size_toArray]; dsimp only; omega⟩

/-! ### At a node -/

/-- The screening of a height is safe under its contract. -/
def ScreenSafe {B : Type} (n c : ℕ) (S : B → Alg.View → Prop) (scr : B → Bool → List Box → Steps (List (Option ℤ))) (d : B → Bool → List Box → Prop) : Prop :=
  ∀ b v, S b v → ∀ rev (qs : List Box), (∀ q ∈ qs, q.Good ∧ q.z1 ≤ n) → qs.Pairwise Box.Before → (scr b rev qs).cost ≤ c → d b rev qs

theorem nodeScreen_safe {B : Type} {S : Node B → Alg.View → Prop} {V : Lvl (List B)} {d₀ : Node B → Bool → List Mid → Prop} {d₁ : Node B → Bool → Ask → Prop}
    {d₂ : Node B → Bool → List (List ℕ × List ℕ) → Prop} (hB : Ample σ n c) (hV : LvlGood n S V) (H : LvlSafe n c S V d₀ d₁ d₂) :
    ScreenSafe n c S (nodeScreen V) (fun b rev qs => nodeScreen.Safe σ B V b rev qs d₀ d₁ d₂) := by
  intro b v hb rev qs h1 h2 hc
  exact screenWith_safe hB ⟨h1, h2⟩ (fun hs hh hc => test_safe hB hV H hb hh hc)
    (fun hs hh => (V8.test_length factsStmt canonOptStmt (agreeStmt factsStmt) hV (bisectStmt factsStmt _ n S V hV) hb rev hh).1) hc

end RangeLIS.Machine
