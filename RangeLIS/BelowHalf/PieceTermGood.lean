module

public import RangeLIS.BelowHalf.PieceTermMain

/-!
# Part 7: `termGood`, the contract of a term

From the contract of a cell (`CellGood`) that of a term (`TermGood`), for short and high terms. Here are only the prices and the two cases.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Meet (Shape Mat)
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3

/-- The price of a loop over `d` layers. -/
theorem layers_price {d u U : ℕ} (h : 3 * u + 20 ≤ U) : u ≤ U * (d + 1) ^ 2 ∧ d * (3 * u + 2) + d + 2 ≤ U * (d + 1) ^ 2 ∧
    d * (2 * u + 2) + 1 + 3 * (d + 1) + (d * (2 * d + 4) + 2) ≤ U * (d + 1) ^ 2 := by
  have a : (3 * u + 20) * (d + 1) ^ 2 ≤ U * (d + 1) ^ 2 := Nat.mul_le_mul_right _ h
  have e : (3 * u + 20) * (d + 1) ^ 2 = 3 * (d * d * u) + 6 * (d * u) + 3 * u + 20 * (d * d) + 40 * d + 20 := by ring
  have e1 : d * (3 * u + 2) = 3 * (d * u) + 2 * d := by ring
  have e2 : d * (2 * u + 2) = 2 * (d * u) + 2 * d := by ring
  have e3 : d * (2 * d + 4) = 2 * (d * d) + 4 * d := by ring
  omega

/-- **One name in one term, from the contract of a cell.** -/
def termGood {Q P : Price} (hP : CellGood Q P) : {P' : Price // TermGood Q P'} := by
  obtain ⟨P', hP'⟩ : Cheap fun n κ => 3 * P.unit n κ + 20 := by cheap
  refine ⟨P', ?_⟩
  intro σs σl K q I W t κ₀ κ Z₀ Ms B hq ht hlen hk hF i h1 h2 hi u Q' S
  obtain ⟨S₀, G₀⟩ := B
  have hu : 3 * P.unit q.n κ + 20 ≤ P'.unit q.n κ := hP' q.n κ
  obtain ⟨p1, p2, p3⟩ := layers_price (d := q.ws.length) hu
  have eu : u = P'.unit q.n κ * (q.ws.length + 1) ^ 2 := rfl
  cases S₀ with
  | short T =>
    obtain ⟨hkind, H⟩ : t.kind ≠ .high ∧ (ctxS K q I t G₀ T).Good q.n κ₀ κ (W.on q t) (q.matS Z₀ t) W.lo (max t.v) := hF
    refine ⟨fun c => ?_, fun Z b N G hZ hN hE => ?_⟩
    · obtain ⟨a1, C, a2, V, a3⟩ := short_make hP H hq ht h1 h2 hi c
      simp only [makeTerm, val_bind, cost_bind, val_pure, cost_pure]
      refine ⟨by omega, .short C, by rw [a2]; rfl, V, a3⟩
    · cases N with
      | high Cs => exact hN.elim
      | short C =>
        obtain ⟨U, A⟩ : ∃ V, CellAt (ctxS K q I t G₀ T) q.n (Q.unit q.n κ) (max t.v) ((W.on q t).ok i) (q.matS Z t) b V C := hN
        have hE : MatReads (G.eyeS K q) κ (q.matS Z t) := hE
        refine ⟨fun V x _ hV hx => ?_, fun up c d => ?_, fun up Z' G' D hZ' hE' hD => ?_⟩
        · obtain ⟨a1, l, g, a2, a3⟩ := short_ask hP H hq ht h1 h2 A hE hV hx
          simp only [askTerm, val_bind, cost_bind, val_pure, cost_pure]
          exact ⟨by omega, l, g, a2, a3⟩
        · obtain ⟨a1, a2, -⟩ := cellAt_weight (N := q.matS Z t) hP H (inS ht) rfl A hE up c d
          simp only [weightTerm, val_bind, cost_bind, val_pure, cost_pure]
          exact ⟨by omega, _, a2⟩
        · cases D with
          | high Ds => exact hD.2.elim
          | short D =>
            obtain ⟨a1, a2, a3⟩ := short_turn hP H hq ht h1 h2 A hE hZ' hE' hD.2
            simp only [repair, val_bind, cost_bind, val_pure, cost_pure]
            exact ⟨by omega, a2, fun V V' _ _ hV hV' => a3 V V' hV hV'⟩
  | high Ls =>
    obtain ⟨hs, H⟩ := hF
    have hkind : t.kind = .high := hk.2 ⟨Ls, rfl⟩
    have hd : Ls.size = q.ws.length := hs.trans hlen
    obtain ⟨p1, p2, p3⟩ := layers_price (d := Ls.size) hu
    have eu : u = P'.unit q.n κ * (Ls.size + 1) ^ 2 := by rw [hd, eu]
    have hf : ∀ k L, Ls.getD k none = some L → LayerFixed K q I W t G₀ κ₀ κ Z₀ k L := fun k L e => (fixed_high H e).2
    have hl : Laid q Ls Ms := laid hs H
    refine ⟨fun c => ?_, fun Z b N G hZ hN hE => ?_⟩
    · obtain ⟨a1, a2⟩ := high_make hP ht hf h1 h2 c
      simp only [makeTerm, val_bind, cost_bind, val_pure, cost_pure]
      refine ⟨?_, _, rfl, a2⟩
      have : Ls.size * (2 * P.unit q.n κ + 2) ≤ Ls.size * (3 * P.unit q.n κ + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
    · cases N with
      | short C => exact hN.elim
      | high Cs =>
        have A : HighAt K q I W t G₀ (Q.unit q.n κ) Z i b Ls Cs := hN
        refine ⟨fun V x hc hV hx => ?_, fun up c d => ?_, fun up Z' G' D hZ' hE' hD => ?_⟩
        · obtain ⟨a1, a2⟩ := high_ask hP ht hf A hE (x := x) (Int.lt_add_one_iff.1 hx.2)
          have hc := hc hkind
          have ho := honest (W := W) (t := t) hl hZ hq h1 h2
          obtain ⟨l, g, e, e'⟩ := sums_top hV hx a2 (fun v z ⟨k, w, h, e⟩ => by
              obtain ⟨L, eL, -⟩ := id h
              have := ho ⟨k, lt_size eL⟩ z x w h
              exact ⟨this.1, by rw [e]; linarith [this.2]⟩) fun z f => by
              classical
              have s := sure hl hq h1 h2 hc z x f
              obtain ⟨k, hk⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero fun e => by rw [e] at s; omega)
              exact ⟨k, _, (Finset.mem_filter.1 hk).2, rfl⟩
          exact ⟨(a1.trans p2).trans_eq eu.symm, l, g, e, e'⟩
        · obtain ⟨a1, a2⟩ := high_weight hP ht hf A hE up c d
          simp only [weightTerm, val_bind, cost_bind, val_pure, cost_pure]
          refine ⟨?_, a2⟩
          have : Ls.size * (2 * P.unit q.n κ + 2) ≤ Ls.size * (3 * P.unit q.n κ + 2) := Nat.mul_le_mul_left _ (by omega)
          omega
        · cases D with
          | short D => exact hD.2.elim
          | high Ds =>
            obtain ⟨a1, ⟨Cs', a2, a3⟩, a4⟩ := high_turn hP ht hf A hE hZ' hE' hD.2 hs hl hq h1 h2 hi hZ hD.1
            refine ⟨(a1.trans p3).trans_eq eu.symm, ?_, fun V V' hc hc' hV hV' => a4 V V' (hc hkind) (hc' hkind) hV hV'⟩
            have e : (repair K q I t (.high Ls, G₀) G G' (.high Cs) up (.high Ds)).val.1 = .high Cs' := a2
            rw [e]; exact a3

end RangeLIS.BelowHalf.Piece
