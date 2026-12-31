import RangeLIS.Machine.BelowSafeLowMask
import RangeLIS.BelowHalf.SizeLayers

/-!
# The conditions of an assignment, n^(4/9) structure: one event in a piece of the lower level

`piece_event`: one point comes to a small piece or goes (`Piece.edit innerK`): each term that sees it gets one event in its short index or in its leg indices, the reports become masks, and the table of the present indices gets the new ones.
For any spot, so for the leaves (`BelowSafeLowLeaf.lean`) and for the pieces of the low and high terms (`kitS`).

* `Low σ H k q s g`: what the event needs: the room of the machine, and invariants of the size theorems (`LeafSize`, `VerG`, `TktG` have `Near`, `Slim`, `Aged`; `SizeLayers.lean` has `Layered`, the number of layers of a term).
  `Words.state` is not enough: the indices need `K9.Short`, `K9.Leg` (in `Aged`), and lengths of arrays are not in `Words`.
* `Low.next`: the state after the event has it for `k + 1`.

NOT said here: that a state of the program has `Low`. Names, waves, marks, patches and replay of the upper level are not touched. Nothing is said about steps or right answers.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Store Steps WaveLIS BlocksSafe
open Piece (innerK span)
open DynLIS.CubeBlock.Nums (pt)
open BelowStart (wd_fit TabOk table_put table_put_ok table_get)

variable {σ : Setting} {H k : ℕ} {q : Piece.Spot} {s : Piece.Inst ShortI LegI} {g : Piece.Geo ShortI LegI}

/-- **What one event in a small piece needs**: coordinates up to `H`, and at most `k` events before. -/
structure Low (σ : Setting) (H k : ℕ) (q : Piece.Spot) (s : Piece.Inst ShortI LegI) (g : Piece.Geo ShortI LegI) : Prop where
  room : Room σ (DynLIS.CubeBlock.K9.cap (span H q.n) (2 * H + 1)) (DynLIS.CubeBlock.K9.grown (span H q.n) (2 * H + 1) (k + 1))
  strip : DynLIS.CubeBlock.K9.Room (span H q.n) q.n q.x₀ q.x₁
  near : Piece.Near (2 * H + 2) s
  slim : g.Slim (2 * H + 2)
  aged : Piece.Aged H q.n k s g
  layers : ∃ d : ℕ, (d : ℤ) ≤ Far σ ∧ Piece.Layered d s

/-- The state after the event, if there is room for one more. -/
theorem Low.next (h : Low σ H k q s g) (R : Room σ (DynLIS.CubeBlock.K9.cap (span H q.n) (2 * H + 1)) (DynLIS.CubeBlock.K9.grown (span H q.n) (2 * H + 1) (k + 2))) (z : Point) (up : Bool) :
    Low σ H (k + 1) q s (Piece.edit innerK q s g z up).val.1 :=
  ⟨R, h.strip, h.near, Piece.edit_slim h.slim z up, (Piece.edit_aged h.aged z up).1, h.layers⟩

/-! ### Bounds -/

/-- **All bounds of a piece**, against the half of a word. -/
theorem Low.lin (h : Low σ H k q s g) : span H q.n = 2 * H + 2 + q.n ∧ span H q.n ≤ DynLIS.CubeBlock.K9.cap (span H q.n) (2 * H + 1) ∧ 6 * (2 * (H : ℤ) + 2) ^ 3 + 2 ≤ DynLIS.CubeBlock.K9.cap (span H q.n) (2 * H + 1) ∧
    2 ^ 20 * (DynLIS.CubeBlock.K9.cap (span H q.n) (2 * H + 1) + 1) ≤ Far σ := by
  have e : span H q.n = 2 * H + 2 + q.n := rfl
  have R := h.room
  have p : (2 : ℤ) * H + 2 ≤ span H q.n := by rw [e]; omega
  have p2 : (2 : ℤ) ≤ span H q.n := by omega
  have H0 : (0 : ℤ) ≤ H := Int.natCast_nonneg H
  generalize span H q.n = P at *
  have c : DynLIS.CubeBlock.K9.cap P (2 * H + 1) = 280 * (2 * (H : ℤ) + 2) * P ^ 2 := by unfold DynLIS.CubeBlock.K9.cap; push_cast; ring
  have sq : (2 * (H : ℤ) + 2) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by omega) p 2
  have far := R.far
  have one := R.one
  have c1 : P ≤ DynLIS.CubeBlock.K9.cap P (2 * H + 1) := by rw [c]; nlinarith
  have c2 : 6 * (2 * (H : ℤ) + 2) ^ 3 + 2 ≤ DynLIS.CubeBlock.K9.cap P (2 * H + 1) := by
    have : (2 * (H : ℤ) + 2) * (2 * (H : ℤ) + 2) ^ 2 ≤ (2 * (H : ℤ) + 2) * P ^ 2 := mul_le_mul_of_nonneg_left sq (by omega)
    have e : (2 * (H : ℤ) + 2) ^ 3 = (2 * (H : ℤ) + 2) * (2 * (H : ℤ) + 2) ^ 2 := by ring
    have : (8 : ℤ) ≤ (2 * (H : ℤ) + 2) ^ 3 := by
      calc (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ (2 * (H : ℤ) + 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by omega) 3
    rw [c]; nlinarith
  refine ⟨e, c1, c2, le_trans ?_ far⟩
  generalize DynLIS.CubeBlock.K9.cap P (2 * H + 1) = B at *
  have g0 := R.sums
  have b1 : B + 1 ≤ (B + 1) ^ 4 := le_self_pow₀ (by omega) (by norm_num)
  calc 2 ^ 20 * (B + 1) ≤ 2 ^ 20 * (B + 1) ^ 4 * 1 := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by positivity)

/-- The room of a table. -/
theorem Low.table (h : Low σ H k q s g) {α : Type} {T : Table α} (ht : T.Slim (2 * H + 2)) : TabOk σ T := by
  obtain ⟨-, -, c, f⟩ := h.lin
  obtain ⟨a, b, -⟩ := ht
  have far := far_pos (σ := σ)
  refine ⟨?_, ?_⟩ <;> unfold BelowStart.Wd
  · rw [a, abs_zero]; omega
  · rw [abs_le] at *; omega

/-- The frame of the indices. -/
theorem Low.setup (h : Low σ H k q s g) : σ.fits (q.x₁ - q.x₀) = true ∧ σ.fits ((q.n : ℤ) + 1) = true := by
  obtain ⟨-, c, -, f⟩ := h.lin
  have far := far_pos (σ := σ)
  exact ⟨wd_fit (h.strip.wide.trans (by omega)), wd_fit (by have := h.strip.num; rw [abs_le]; omega)⟩

/-! ### One term -/

variable {z : Point} {up : Bool}

/-- **One layer**: its leg index gets the event, and the changed leg its mask. -/
theorem layer_event (h : Low σ H k q s g) (hz : pt (span H q.n) z) {t : Term} (ht : t.In (2 * H + 2)) {L : Option Piece.LayerSt} {i : Option LegI} (hL : ∀ x, L = some x → x.In (2 * H + 2))
    (hi : ∀ x, i = some x → DynLIS.CubeBlock.K9.Leg (span H q.n) (2 * H + 1) k x) :
    C.RangeLIS.BelowHalf.Piece.editLeg.Safe σ _ _ innerK q t z up L i (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ) := by
  obtain ⟨e, c, c', f⟩ := h.lin
  have far := far_pos (σ := σ)
  refine ⟨fun _ _ _ _ => h.setup, fun _ _ x ex => leg_event (T := q.T) h.room h.strip (hi x ex) hz up, ?_⟩
  rintro x ex y ey _ rfl
  have len := leg_event_length (T := q.T) (n := q.n) (l := q.x₀) (r := q.x₁) (hi y ey) z up
  have near := leg_event_near (T := q.T) h.strip (hi y ey) z up
  have m := hL x ex
  push_cast at len
  refine leg_edit_safe (Y := 2 * H + 2) (V := 2 * H + 2 + q.n + 1) (A := 3 * DynLIS.CubeBlock.K9.cap (span H q.n) (2 * H + 1)) ht (by omega) le_rfl (by omega) (by omega) m.size ?_ (fun i => ?_) fun o ho b eb => (near o ho).1 b eb
  · exact le_trans len (by omega)
  · rw [Array.getD_eq_getD_getElem?]
    cases ei : x.ps[i]? with
    | none => simp only [Option.getD_none, abs_zero]; omega
    | some p => exact (m.marks p (Array.mem_of_getElem? ei)).2.trans (by omega)

/-- **One term that sees the point.** -/
theorem term_event (h : Low σ H k q s g) (hz : pt (span H q.n) z) {t : Term} (ht : t.In (2 * H + 2)) {B : Piece.TermSt × Piece.TermGeo ShortI LegI} (hB : Piece.BirthNear (2 * H + 2) B) (hl : ∀ Ls, B.1 = .high Ls → (Ls.size : ℤ) ≤ Far σ)
    {G : Piece.TermGeo ShortI LegI} (hG : Piece.IndexSize H q.n k G) :
    C.RangeLIS.BelowHalf.Piece.editTerm.Safe σ _ _ innerK q t z up B.1 G (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ) := by
  obtain ⟨e, c, c', f⟩ := h.lin
  have far := far_pos (σ := σ)
  refine ⟨fun _ _ _ _ => h.setup, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => mapL_safe σ fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => mapL_safe σ fun _ _ _ _ => trivial⟩
  · rintro _ _ x rfl; exact short_event h.room h.strip hG hz up
  · rintro _ _ x rfl _ rfl
    obtain ⟨l, b⟩ := short_event_near h.strip hG z up
    exact short_rects (A := 3 * DynLIS.CubeBlock.K9.cap (span H q.n) (2 * H + 1)) ⟨ht.1.trans (by omega), ht.2.1.trans (by omega), ht.2.2.1.trans (by omega), ht.2.2.2.trans (by omega)⟩ (by omega)
      (hz.2.trans (by omega)) (l.trans (by omega)) b
  · rintro _ _ x rfl _ rfl _ rfl
    have r := Piece.rectOf_in ht (V := 2 * H + 2 + q.n + 1) (by omega) z.2 (((innerK.shorts q).event x z up).val.2.2) 0
    obtain ⟨t1, t2, t3, t4⟩ := ht
    exact mask_safe (V := 2 * H + 2 + q.n + 1) (by omega) (by omega) (by omega) (by rw [abs_le] at *; omega) (by omega) (by rw [abs_le] at *; omega) r
  · rintro Ls hLs Gs rfl
    have n := hl Ls hLs
    refine ⟨fun a b => a + b = Ls.size, Nat.zero_add _, ?_⟩
    intro a b ab
    refine ⟨?_, ?_, ?_⟩ <;> rintro b' rfl
    · exact layer_event h hz ht (fun x ex => hB.high Ls hLs a x ex) fun x ex => hG a x ex
    · omega
    · exact wd_fit (by rw [abs_le]; omega)

/-! ### The event -/

/-- **One event in a small piece.** -/
theorem piece_event (h : Low σ H k q s g) (hz : pt (span H q.n) z) (up : Bool) : Own.pieceEdit σ q s g z up := by
  refine ⟨?_, ?_⟩
  · rintro _ rfl; exact filterL_safe σ fun _ _ => trivial
  rintro _ rfl
  have mem : ∀ e ∈ (incidentS z.2 s.p).val, e ∈ s.p.entries := fun e he => Piece.near_entries z.2 s.p e (by
    simp only [incidentS, val_bind, val_filterL] at he; exact List.mem_of_mem_filter he)
  have T := h.table h.near.tab
  have T' := h.table h.slim
  refine ⟨fun q' s' g' z' up' es a => (q' = q ∧ s' = s ∧ g' = g ∧ z' = z ∧ up' = up) ∧ (∀ e ∈ es, e ∈ s.p.entries) ∧ TabOk σ a, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, mem, T'⟩, ?_⟩
  rintro q' s' g' z' up' es a ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, m, ok⟩
  have tail : ∀ {x : Entry} {xs : List Entry}, es = x :: xs → ∀ e ∈ xs, e ∈ s'.p.entries := fun e' e he => m e (e' ▸ List.mem_cons_of_mem _ he)
  refine ⟨fun x _ _ => ⟨table_get T' _, table_get T _, fun _ _ _ _ => trivial⟩, fun _ _ _ => table_get T _, fun _ _ e => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, tail e, ok⟩, fun _ _ e _ _ _ _ => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, tail e, ok⟩, ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => table_put ok _ _, ?_⟩
  · rintro x xs e _ rfl _ rfl G hG B hB
    exact term_event h hz (h.near.term x (m x (e ▸ List.mem_cons_self))) (h.near.birth _ B hB) (fun Ls e' => by obtain ⟨d, d1, d2⟩ := h.layers; exact le_trans (by exact_mod_cast d2 _ B hB Ls e') d1) (h.aged.at _ G hG)
  · rintro x xs e _ _ _ _ _ _ _ _ _ _ _ rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, tail e, table_put_ok ok _ _⟩

end RangeLIS.Machine.BelowSafe
