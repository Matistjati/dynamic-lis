import RangeLIS.Short.SweepBlock

/-!
# Short proof: a group as the sweep sees it, the statement

**Paper:** `lem:sweep`, *Line 1* and *Reading*.

`block_good`: `blockT` makes the numbered items of a group in `≲ 1 + ψ_f` steps, and they are a `Block.Good` of the library: what the sweep of a row of groups (`groupsGood`) needs.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (TermOps Ver Block)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (Price lg)
open Pass (Term Placed Tree)

/-- The price of one list of items. -/
def listPrice (ω m : ℕ) : ℕ := ω + (ω * ω * (ω + m + ω + 3) + 1)

/-- **Line 1 of the sweep, one group.** -/
theorem block_good : ∃ P : Price, ∀ (b : ℕ) (W : Truth) (I : Place) (u D ω κ cφ cρ n₁ : ℕ) (fin : Prop) (V : GView) (src : List PaperText.Below.Pt) (i₀ : ℤ), W.Ok b → I.Ok W → 1 ≤ ω → W.n ≤ n₁ → V.Good W I u D ω κ cφ cρ fin (Pairs I) src i₀ →
    let r := blockT W.n (2 * L W.n) (lg W.n) V
    r.cost ≤ (4 * ω + 2 * L W.n + 7) * (1 + V.psi) ∧ ∃ s, Numbered W.n (2 * L W.n) (lg W.n) V V.all.val r.val.2 s ∧
      r.val.1.Good (blockI W I u V s) (blockCand W I u V s) (transAt W I u) I.d I.e (P.unit n₁ ω + listPrice ω (2 * L W.n)) (ω * ω * ω) (blockR W V s) W.n ∧
      (∀ k j τ q, IsItem W V s k j τ q → k < r.val.1.N ∧ (r.val.1.term k).x₀ = τ.box.X₀) ∧
      r.val.1.N ≤ ω * V.psi ∧ r.val.1.weight (blockR W V s) ≤ (1 + ω) * V.psi := by
  obtain ⟨P, hP⟩ := item_good
  refine ⟨P, fun b W I u D ω κ cφ cρ n₁ fin V src i₀ hW hI hω hn hV => ?_⟩
  have cor := view_corners hI hV
  have wt := fun j => (hV.term j).1
  have empty : Numbered W.n (2 * L W.n) (lg W.n) V [] ⟨#[], .nil⟩ fun _ => 0 := ⟨by simp, by simp, by simp, by simp⟩
  obtain ⟨⟨s, h⟩, hc⟩ := items_spec (d := lg W.n) cor wt V.all.val [] _ _ (by simp) hV.all.1 empty
  rw [List.nil_append] at h
  intro r
  obtain ⟨A, hA⟩ : ∃ A, A = (itemsT W.n (2 * L W.n) (lg W.n) V V.all.val ⟨#[], .nil⟩).val := ⟨_, rfl⟩
  rw [← hA] at h
  have rv : r.val = (blockOf W.n (2 * L W.n) V A, A) := by rw [hA]; rfl
  have rc : r.cost = V.all.cost + ((itemsT W.n (2 * L W.n) (lg W.n) V V.all.val ⟨#[], .nil⟩).cost + 0) := rfl
  have len : ∀ j τ, (V.term j).val = some τ → (τ.items (lg W.n)).length ≤ ω := fun j τ e => (item_weight ((hV.term j).2.2 τ e) hω).2
  have ne : ∀ j ∈ V.all.val, ∃ τ, (V.term j).val = some τ := fun j hj => Option.ne_none_iff_exists'.1 ((hV.term j).2.1.1 hj)
  have few : V.all.val.length ≤ V.psi := by
    unfold GView.psi
    have : ∀ l : List ℕ, (∀ j ∈ l, j ∈ V.all.val) → l.length ≤ (l.map fun j => (((V.term j).val.map TermView.count).getD 0)).sum := fun l => by
      induction l with
      | nil => simp
      | cons j l ih =>
        intro hl
        obtain ⟨τ, e⟩ := ne j (hl j List.mem_cons_self)
        have := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
        rw [List.length_cons, List.map_cons, List.sum_cons, e]
        have := count_pos τ
        simp only [Option.map_some, Option.getD_some]; omega
    exact this _ fun _ h => h
  refine ⟨?_, s, by rw [rv]; exact h, ?_, ?_, ?_, ?_⟩
  · -- the time
    have p : itemsPrice V (lg W.n) (2 * L W.n) ω V.all.val ≤ (ω + 2 * L W.n + 5 + 2 * ω) * V.all.val.length + 1 := by
      unfold itemsPrice
      refine Nat.succ_le_succ ?_
      have := List.sum_le_card_nsmul (V.all.val.map fun j => ω + 2 * L W.n + 5 + 2 * (((V.term j).val.map fun τ => (τ.items (lg W.n)).length).getD 0)) (ω + 2 * L W.n + 5 + 2 * ω) fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        obtain ⟨τ, e⟩ := ne j hj
        have := len j τ e
        rw [e]; simp only [Option.map_some, Option.getD_some]; omega
      rw [List.length_map, smul_eq_mul, Nat.mul_comm V.all.val.length] at this
      exact this
    have a := hV.all.2
    rw [rc]
    have q := Nat.mul_le_mul_left (ω + 2 * L W.n + 5 + 2 * ω) few
    have q' := Nat.mul_le_mul_left ω few
    nlinarith
  · -- the block
    have O : ∀ {k j τ q}, IsItem W V s k j τ q → ∃ O, (blockOf W.n (2 * L W.n) V A).term k = O ∧ (τ.items (lg W.n))[q]? = some O ∧ k < A.arr.size := fun {k j τ q} ⟨a1, a2, a3, a4⟩ => by
      have := h.item j a1 τ a2 q a3
      refine ⟨_, rfl, ?_, ?_⟩
      · show _ = some (A.arr.getD k _)
        rw [Array.getD_eq_getD_getElem?, a4, this, Option.getD_some, List.getElem?_eq_getElem a3]
      · by_contra hc
        rw [Array.getElem?_eq_none (by omega)] at this; exact absurd this (by simp)
    have onto : ∀ k < A.arr.size, ∃ j τ q, IsItem W V s k j τ q := fun k hk => by
      obtain ⟨j, hj, τ, e, q, hq, r⟩ := h.onto k hk; exact ⟨j, τ, q, hj, e, hq, r⟩
    rw [rv]
    obtain ⟨Pl, tr, pl⟩ := hV.tree
    have ofall : ∀ {j τ}, (V.term j).val = some τ → j ∈ V.all.val := fun {j τ} e => (hV.term j).2.1.2 (by rw [e]; simp)
    -- lists of items from lists of terms
    have lists : ∀ (L₁ : Steps (List ℕ)) (p : Term → Bool) (z : ℤ), L₁.cost ≤ ω → L₁.val.Nodup → (∀ j ∈ L₁.val, ∃ τ, (V.term j).val = some τ ∧ (τ.box.Site z ∨ τ.box.End z)) →
        let r := (do let l ← L₁; numbersT W.n (2 * L W.n) V A.at_ p l : Steps (List ℕ))
        r.val.Nodup ∧ (∀ k, k ∈ r.val ↔ ∃ j ∈ L₁.val, ∃ τ q, p τ.box = true ∧ IsItem W V s k j τ q) ∧ r.val.length ≤ ω * ω * ω ∧ r.cost ≤ listPrice ω (2 * L W.n) := fun L₁ p z h1 h2 h3 => by
      have all : ∀ j ∈ L₁.val, j ∈ V.all.val := fun j hj => by obtain ⟨τ, e, -⟩ := h3 j hj; exact ofall e
      obtain ⟨n1, n2, n3, n4⟩ := numbers_spec h wt len p L₁.val all h2
      have sh : L₁.val.length ≤ ω * ω := names_few tr z h2 fun j hj => by
        obtain ⟨τ, e, sz⟩ := h3 j hj
        have i := tr.inside ⟨j, ofall e⟩
        have pe := pl ⟨j, ofall e⟩ τ e
        have e1 : (Pl ⟨j, ofall e⟩).X₀ = τ.box.X₀ := by rw [← pe]
        have e2 : (Pl ⟨j, ofall e⟩).X₁ = τ.box.X₁ := by rw [← pe]
        have e3 : (Pl ⟨j, ofall e⟩).C₀ = τ.box.C₀ := by rw [← pe]
        have e4 : (Pl ⟨j, ofall e⟩).C₁ = τ.box.C₁ := by rw [← pe]
        refine ⟨ofall e, ?_⟩
        unfold Term.Site Term.End at sz; omega
      refine ⟨n1, fun k => (n2 k).trans ⟨fun ⟨j, hj, τ, e, hp, q, hq, r⟩ => ⟨j, hj, τ, q, hp, all j hj, e, hq, r⟩, fun ⟨j, hj, τ, q, hp, _, e, hq, r⟩ => ⟨j, hj, τ, e, hp, q, hq, r⟩⟩, n3.trans (Nat.mul_le_mul_right _ sh), ?_⟩
      exact Nat.add_le_add h1 (n4.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ sh) 1))
    refine { term := fun k hk => ?_, inside := fun k hk => ?_, ends := fun j h1 h2 => ?_, across := fun x h1 h2 => ?_, offers := fun k hk x j a hc => ?_, covered := fun x j h1 h2 h3 => ?_ }
    · obtain ⟨j, τ, q, a⟩ := onto k hk
      obtain ⟨O, o1, o2, -⟩ := O a
      have g := hP b W I u D ω κ cφ cρ n₁ fin τ hW hI hω hn ((hV.term j).2.2 τ a.2.1) q O o2
      rw [o1, blockR_eq h a]
      have le := Nat.le_add_right (P.unit n₁ ω) (listPrice ω (2 * L W.n))
      exact
        { box := g.box, congr := fun v w w' g1 g2 => (blockI_iff h a).2 (g.congr v w w' ((blockI_iff h a).1 g1) g2)
          start := ⟨(blockI_iff h a).2 g.start.1, g.start.2.trans (Nat.mul_le_mul_right _ le)⟩
          bump := fun v w x g1 g2 g3 => ⟨(blockI_iff h a).2 (g.bump v w x ((blockI_iff h a).1 g1) g2 g3).1, (g.bump v w x ((blockI_iff h a).1 g1) g2 g3).2.trans le⟩
          offer := fun v w j g1 g2 g3 g4 => by
            obtain ⟨c1, c2, c3⟩ := g.offer v w j ((blockI_iff h a).1 g1) g2 g3 g4
            exact ⟨c1.trans le, fun v hv => by obtain ⟨x, c, r1, r2, r3⟩ := c2 v hv; exact ⟨x, c, r1, (blockCand_iff h a).2 r2, r3⟩, fun x c r1 r2 r3 => c3 x c r1 r2 ((blockCand_iff h a).1 r3)⟩ }
    · obtain ⟨j, τ, q, a⟩ := onto k hk
      obtain ⟨O, o1, o2, -⟩ := O a
      obtain ⟨⟨e1, e2⟩, e3, e4⟩ := item_box o2
      obtain ⟨⟨x0, x, x1, c0, c1⟩, c⟩ := ((hV.term j).2.2 τ a.2.1).box
      rw [o1, e1, e2, e3, e4]; exact ⟨⟨x0, x1⟩, c0, c1⟩
    · obtain ⟨e1, e2, e3⟩ := hV.ends j h1 h2
      obtain ⟨-, l2, l3, l4⟩ := lists (V.ends j) (fun _ => true) j e1 e2 fun x hx => by obtain ⟨τ, e, hz⟩ := (e3 x).1 hx; exact ⟨τ, e, Or.inr hz⟩
      refine ⟨fun k => (l2 k).trans ?_, l3, l4.trans (Nat.le_add_left _ _)⟩
      constructor
      · rintro ⟨x, hx, τ, q, -, a⟩
        obtain ⟨O, o1, o2, o3⟩ := O a
        obtain ⟨-, b3, b4⟩ := item_box o2
        obtain ⟨τ', e, hz⟩ := (e3 x).1 hx
        obtain rfl := Option.some.inj (a.2.1.symm.trans e)
        exact ⟨o3, by rw [o1, b3]; exact hz.1, by rw [o1, b4]; exact hz.2⟩
      · rintro ⟨hk, z1, z2⟩
        obtain ⟨x, τ, q, a⟩ := onto k hk
        obtain ⟨O, o1, o2, -⟩ := O a
        obtain ⟨-, b3, b4⟩ := item_box o2
        rw [o1, b3] at z1; rw [o1, b4] at z2
        exact ⟨x, (e3 x).2 ⟨τ, a.2.1, z1, z2⟩, τ, q, rfl, a⟩
    · obtain ⟨e1, e2, e3⟩ := hV.sites x h1.le h2
      obtain ⟨l1, l2, l3, l4⟩ := lists (V.sites x) (fun t => decide (t.X₀ < x)) x e1 e2 fun y hy => by obtain ⟨τ, e, hz⟩ := (e3 y).1 hy; exact ⟨τ, e, Or.inl hz⟩
      refine ⟨l1, fun k => (l2 k).trans ?_, l3, l4.trans (Nat.le_add_left _ _)⟩
      constructor
      · rintro ⟨y, hy, τ, q, hp, a⟩
        obtain ⟨O, o1, o2, o3⟩ := O a
        obtain ⟨⟨b1, b2⟩, -⟩ := item_box o2
        obtain ⟨τ', e, hz⟩ := (e3 y).1 hy
        obtain rfl := Option.some.inj (a.2.1.symm.trans e)
        exact ⟨o3, by rw [o1, b1]; exact of_decide_eq_true hp, by rw [o1, b2]; exact hz.2⟩
      · rintro ⟨hk, z1, z2⟩
        obtain ⟨y, τ, q, a⟩ := onto k hk
        obtain ⟨O, o1, o2, -⟩ := O a
        obtain ⟨⟨b1, b2⟩, -⟩ := item_box o2
        rw [o1, b1] at z1; rw [o1, b2] at z2
        exact ⟨y, (e3 y).2 ⟨τ, a.2.1, z1.le, z2⟩, τ, q, decide_eq_true z1, a⟩
    · obtain ⟨y, τ, q, a, hc⟩ := hc
      obtain ⟨O, o1, o2, -⟩ := O a
      obtain ⟨-, b3, b4⟩ := item_box o2
      obtain ⟨⟨-, hz⟩, r2, r3⟩ := item_offer hW hI ((hV.term y).2.2 τ a.2.1) hc
      exact ⟨⟨by rw [o1, b3]; exact hz.1, by rw [o1, b4]; exact hz.2⟩, r2, r3⟩
    · obtain ⟨y, ⟨τ, e, hx, hz⟩, -⟩ := hV.part x j ⟨h1, h2, h3⟩
      obtain ⟨q, hq, hc⟩ := item_cover hW hI ((hV.term y).2.2 τ e) hx hz h2
      have a : IsItem W V s (s y + q) y τ q := ⟨ofall e, e, hq, rfl⟩
      obtain ⟨O, o1, o2, o3⟩ := O a
      obtain ⟨⟨b1, b2⟩, -⟩ := item_box o2
      exact ⟨_, o3, ⟨by rw [o1, b1]; exact hx.1, by rw [o1, b2]; exact hx.2⟩, (blockCand_iff h a).2 hc⟩
  · rintro k j τ q ⟨a1, a2, a3, a4⟩
    have t := h.item j a1 τ a2 q a3
    rw [rv]
    refine ⟨?_, ?_⟩
    · show k < A.arr.size
      by_contra hc
      rw [Array.getElem?_eq_none (by omega)] at t; exact absurd t (by simp)
    · show (A.arr.getD k _).x₀ = _
      rw [Array.getD_eq_getD_getElem?, a4, t, Option.getD_some]
      exact (item_box (List.getElem?_eq_getElem a3)).1.1
  · rw [rv]
    show A.arr.size ≤ _
    have := sum_items h hV (fun _ => 1) ω fun j _ τ e => by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      exact (len j τ e).trans (Nat.le_mul_of_pos_right _ (count_pos τ))
    simpa using this
  · rw [rv]
    refine sum_items h hV (fun k => blockR W V s k + 1) (1 + ω) fun j hj τ e => ?_
    refine le_trans (Finset.sum_le_sum fun q hq => ?_) (item_weight ((hV.term j).2.2 τ e) hω).1
    rw [blockR_eq h ⟨hj, e, Finset.mem_range.1 hq, rfl⟩]

end RangeLIS.Short
