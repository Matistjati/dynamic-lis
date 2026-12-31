module

public import RangeLIS.Corridor.SizeBuild

/-!
# The size of the numbers in the blocks that a query makes

A query makes new blocks from the root to the changed leaves. `edited_small`: all their numbers, the kernels of the new leaves included, are at most `2 n + 2`, and so are those of the edits (`mkChgs_small`:
leaf, position, height that comes). `put_small`: the same for one block of any height, with any list of small edits; nothing is assumed about their order.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor.Alg

open Steps W8

variable {B n : ℕ} {C : Type} {f : C → Prop}

/-! ### The edits -/

theorem rankS_le (keys : Array Key) (k : Key) : (rankS keys k).val ≤ keys.size := by
  simp only [rankS, val_bind, val_ofPair]; exact bsearch_le _ _ _ _ le_rfl

theorem mkChgs_small (A : Array (Option ℤ)) (keys : Array Key) (hk : 2 * keys.size + 1 ≤ B) : ∀ ch : List (ℕ × Option ℤ), (∀ c ∈ ch, c.1 + 1 ≤ B) →
    (∀ e ∈ (mkChgs A keys ch).val, Words.chg B e) ∧ (mkChgs A keys ch).val.length ≤ 2 * ch.length
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, le_rfl⟩
  | (p, v) :: ch, h => by
    obtain ⟨h1, h2⟩ := mkChgs_small A keys hk ch fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hp : p + 1 ≤ B := h (p, v) List.mem_cons_self
    have key : ∀ y : ℤ, Words.key B (RangeLIS.key (p, y)) := fun y => by
      change |-(p : ℤ)| ≤ B
      rw [abs_neg, Nat.abs_cast]; exact_mod_cast (by omega : p ≤ B)
    have new : ∀ y : ℤ, Words.chg B ⟨2 * (rankS keys (RangeLIS.key (p, y))).val, RangeLIS.key (p, y), some (p + 1)⟩ := fun y =>
      ⟨by have := rankS_le keys (RangeLIS.key (p, y)); omega, key y, fun x hx => by rw [← Option.some.inj hx]; exact hp⟩
    have old : ∀ y : ℤ, Words.chg B ⟨2 * (rankS keys (RangeLIS.key (p, y))).val + 1, RangeLIS.key (p, y), none⟩ := fun y =>
      ⟨by have := rankS_le keys (RangeLIS.key (p, y)); omega, key y, fun x hx => by simp at hx⟩
    rw [List.length_cons]
    simp only [mkChgs, val_bind]
    cases v <;> cases A.getD p none <;> simp only [val_bind, val_pure, List.length_cons, List.forall_mem_cons]
    · exact ⟨h1, by omega⟩
    · exact ⟨⟨old _, h1⟩, by omega⟩
    · exact ⟨⟨new _, h1⟩, by omega⟩
    · exact ⟨⟨old _, new _, h1⟩, by omega⟩

theorem comeS_small {cs : List Chg} (h : ∀ c ∈ cs, Words.chg B c) : Words.word B (comeS cs).val ∧ (comeS cs).val.length ≤ cs.length := by
  rw [V7.val_comeS]
  refine ⟨fun x hx => ?_, V7.come_length_le cs⟩
  obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hx
  exact (h c hc).2.2 x e

theorem cutChgs_sub (e : ℕ) : ∀ cs : List Chg, (cutChgs e cs).val.1.Sublist cs ∧ (cutChgs e cs).val.2.Sublist cs
  | [] => ⟨.slnil, .slnil⟩
  | c :: cs => by
    obtain ⟨h1, h2⟩ := cutChgs_sub e cs
    simp only [cutChgs, val_bind, val_ite, val_pure]
    split_ifs
    · exact ⟨h1.cons_cons c, h2.cons c⟩
    · exact ⟨List.nil_sublist _, List.Sublist.refl _⟩

/-- Edits that a block may be given: small ones, at most `B − 1`. -/
def Few (B : ℕ) (cs : List Chg) : Prop := (∀ c ∈ cs, Words.chg B c) ∧ cs.length + 1 ≤ B

theorem Few.sub {cs cs' : List Chg} (h : Few B cs) (hs : cs'.Sublist cs) : Few B cs' := ⟨fun c hc => h.1 c (hs.subset hc), by have := hs.length_le; have := h.2; omega⟩

/-! ### Blocks with edits -/

theorem putLeaf_small (hn : n + 1 ≤ B) {b : Leaf} (hb : Words.block B (Words.leafBody B) b) {cs : List Chg} (h : Few B cs) : Words.block B (Words.leafBody B) (putLeaf n b cs).val := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := hb
  obtain ⟨c1, c2⟩ := comeS_small h.1
  have h2 := h.2
  simp only [putLeaf, val_bind, val_pure, val_lenL]
  exact ⟨b1, by omega, b3, b4, b5, b6, b7, c1, kerBuild_small c1 (by omega), kerBuild_small (flipS_small hn nil_small) (by rw [length_flipS]; omega)⟩

theorem putKids_small {P : Block C → Prop} {g : Block C → ℕ → List Chg → Steps (Block C)} (hg : ∀ b o cs, P b → Few B cs → P (g b o cs).val) :
    ∀ (bs : List (Block C)) (o : ℕ) (cs : List Chg), (∀ b ∈ bs, P b) → Few B cs → ∀ b ∈ (putKids g bs o cs).val, P b
  | [], _, _, _, _, _, h => absurd h List.not_mem_nil
  | b :: bs, o, cs, hb, hc, x, hx => by
    obtain ⟨s1, s2⟩ := cutChgs_sub (o + b.cnt) cs
    have e : (putKids g (b :: bs) o cs).val = (if (cutChgs (o + b.cnt) cs).val.1.isEmpty then b else (g b o (cutChgs (o + b.cnt) cs).val.1).val) ::
        (putKids g bs (o + b.cnt) (cutChgs (o + b.cnt) cs).val.2).val := by
      simp only [putKids, val_bind]; split_ifs <;> rfl
    rw [e] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · split_ifs
      · exact hb _ List.mem_cons_self
      · exact hg _ _ _ (hb _ List.mem_cons_self) (hc.sub s1)
    · exact putKids_small hg bs _ _ (fun b h => hb b (List.mem_cons_of_mem _ h)) (hc.sub s2) x hx

/-- **A block of any height with edits.** -/
theorem put_small (hn : n + 1 ≤ B) : ∀ (j : ℕ) (b : Blk j) (o : ℕ) (cs : List Chg), Words.blk B j b → Few B cs → Words.blk B j (put n j b o cs).val
  | 0, b, o, cs, hb, hc => by
    have e : (put n 0 b o cs).val = (putLeaf n b cs).val := V7.val_put_zero n b o cs
    rw [e]; exact putLeaf_small hn hb hc
  | j + 1, b, o, cs, hb, hc => by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
    have ih := putKids_small (B := B) (P := Words.blk B j) (put_small hn j) (show List (Blk j) from b.body) o cs b7 hc
    have h2 := hc.2
    exact ⟨b1, by change cs.length ≤ B; omega, b3, b4, b5, b6, ih⟩

/-- **The root with the edits of a query**, for any small snapshot. -/
theorem edited_small {S : Snap} (hS : Words.snap B S) (hn : S.n + 1 ≤ B) (hk : 2 * S.keys.size + 1 ≤ B) {ch : List (ℕ × Option ℤ)} (hc : ∀ c ∈ ch, c.1 + 1 ≤ B)
    (hl : 2 * ch.length + 1 ≤ B) : Words.blk B (S.j + 1) (edited S ch).val := by
  obtain ⟨h1, h2⟩ := mkChgs_small S.arr S.keys hk ch hc
  have hp := msort_perm chgLe (mkChgs S.arr S.keys ch).val.length (mkChgs S.arr S.keys ch).val
  have e : (edited S ch).val = (put S.n (S.j + 1) S.root 0 (msort chgLe (mkChgs S.arr S.keys ch).val.length (mkChgs S.arr S.keys ch).val).1).val := rfl
  rw [e]
  exact put_small hn _ _ _ _ hS.2.2.2 ⟨fun c h => h1 c (hp.mem_iff.1 h), by rw [hp.length_eq]; omega⟩

theorem length_le_of_cells {m : ℕ} {ch : List (ℕ × Option ℤ)} (hd : (ch.map Prod.fst).Nodup) (hc : ∀ c ∈ ch, c.1 < m) : ch.length ≤ m := by
  have h := Finset.card_le_card (s := (ch.map Prod.fst).toFinset) (t := Finset.range m) fun x hx => by
    obtain ⟨c, h, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact Finset.mem_range.2 (hc c h)
  rwa [List.toFinset_card_of_nodup hd, List.length_map, Finset.card_range] at h

/-- **The root with the edits of a query**, for the snapshot of `a`. -/
theorem edited_build_small (a : Arr) (hB : 2 * a.length + 2 ≤ B) {ch : List (ℕ × Option ℤ)} (hd : (ch.map Prod.fst).Nodup) (hc : ∀ c ∈ ch, c.1 < a.length) :
    Words.blk B ((build a).val.j + 1) (edited (build a).val ch).val := by
  have hK : 1 ≤ (fanout a.length).val := by have := V7.two_le_fanout a.length; omega
  obtain ⟨h1, -, h3, -⟩ := V7.buildK_spec hK a
  have hl := length_le_of_cells hd hc
  have hk : (V7.ks a).length ≤ a.length := by
    rw [V7.ks, List.length_map]
    have h : (wordOf a).length ≤ a.length := by
      have := Finset.card_le_card (s := (wordOf a).toFinset) (t := Finset.Icc 1 a.length) fun x hx => Finset.mem_Icc.2 ((V7.grid_wordOf a).2 x (List.mem_toFinset.1 hx))
      rwa [List.toFinset_card_of_nodup (V7.grid_wordOf a).1, Nat.card_Icc, Nat.add_sub_cancel] at this
    rwa [V7.wordOf_srt, List.length_map] at h
  have e : (build a).val = (buildK (fanout a.length).val a).val := rfl
  have hs := build_small a hB
  rw [e] at hs ⊢
  exact edited_small hs (by rw [h1]; omega) (by rw [h3, List.size_toArray]; omega) (fun c h => by have := hc c h; omega) (by omega)

end RangeLIS.Corridor.Alg
