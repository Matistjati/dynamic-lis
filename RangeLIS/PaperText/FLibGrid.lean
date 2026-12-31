import RangeLIS.PaperText.FPiece
import RangeLIS.BelowHalf.CertLayer
import RangeLIS.BelowHalf.PartBuild

/-!
# Translation to the library, first part: points, scores, ranks, layers and good pairs

The library `RangeLIS.BelowHalf` has lists of points sorted by slot and the same coordinates for small pieces.  `pl P` is
the list of the points of `P`.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P P₀ : Finset Pt} {a b x₁ z₂ x z : ℤ} {p : Pt} {X Y : List Pt}

theorem sorted_nodup (h : WaveLIS.Sorted X) : X.Nodup := h.imp fun h e => h.ne (congrArg Prod.fst e)

/-- Two lists sorted by slot with the same points are the same. -/
theorem sorted_ext (h1 : WaveLIS.Sorted X) (h2 : WaveLIS.Sorted Y) (h : ∀ c, c ∈ X ↔ c ∈ Y) : X = Y := by
  have hp : X.Perm Y := (List.perm_ext_iff_of_nodup (sorted_nodup h1) (sorted_nodup h2)).2 h
  exact hp.eq_of_pairwise (fun a b _ _ h h' => absurd (lt_trans h h') (lt_irrefl _)) h1 h2

theorem pl_nodup (P : Finset Pt) : (pl P).Nodup := by
  unfold pl
  exact (Finset.sort_nodup _ _).map ofLex.injective

theorem pl_length (P : Finset Pt) : (pl P).length = P.card := by simp [pl]

theorem btw_inj (hP : SlotInj P) (u v : Pt) : SlotInj (btw P u v) := hP.subset (filter_subset _ _)

/-- Transfers of the text are scores of the library. -/
theorem strip_tr (hP : SlotInj P) (a b x z : ℤ) : BelowHalf.strip (pl P) a b x z = tr P a b x z :=
  (ch_eq_score hP _ _).symm

theorem btw_btw {u v u' v' : Pt} (h1 : u ≤ u') (h2 : v' ≤ v) : btw (btw P u v) u' v' = btw P u' v' := by
  ext c
  simp only [mem_btw]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ⟨h1.1.trans_lt h.2.1.1, h1.2.trans_lt h.2.1.2⟩, h.2.2.trans h2⟩, h.2⟩⟩

/-- A transfer only depends on the points of its box. -/
theorem tr_box {α β : ℤ} (h1 : α ≤ x) (h2 : z ≤ β) : tr (btw P (a, α) (b, β)) a b x z = tr P a b x z := by
  unfold tr ch
  rw [btw_btw (u := (a, α)) (v := (b, β)) (u' := (a, x)) (v' := (b, z)) ⟨le_rfl, h1⟩ ⟨le_rfl, h2⟩]

theorem span_sorted (hP : SlotInj P₀) : WaveLIS.Sorted (pl (span P₀ a b x₁ z₂)) := pl_sorted (btw_inj hP _ _)

theorem pl_chain {C : Finset Pt} (hc : IsCh C) : DynLIS.IsChain (pl C) := by
  refine (pl_sorted hc.slotInj).imp_of_mem ?_
  intro a b ha hb hab
  rcases hc a (mem_pl.1 ha) b (mem_pl.1 hb) (fun e => by rw [e] at hab; exact lt_irrefl _ hab) with h | h
  · exact h
  · exact absurd h.1 (not_lt.2 hab.le)

theorem chain_ch {C : List Pt} (hC : DynLIS.IsChain C) : IsCh C.toFinset ∧ C.toFinset.card = C.length := by
  have hnd : C.Nodup := hC.imp fun {a b} (h : DynLIS.Dom a b) e => by rw [e] at h; exact lt_irrefl _ h.1
  refine ⟨?_, List.toFinset_card_of_nodup hnd⟩
  intro a ha b hb hab
  simp only [List.mem_toFinset] at ha hb
  have := List.Pairwise.forall_of_forall_of_flip (R := fun a b : Pt => a = b ∨ a ≺ b ∨ b ≺ a)
    (fun _ _ => Or.inl rfl) (hC.imp fun h => .inr (.inl h)) (hC.imp fun h => .inr (.inr h)) ha hb
  exact this.resolve_left hab

/-- The longest chain of the span has the length `Λ`. -/
theorem lis_span (hP : SlotInj P₀) : DynLIS.lis ((pl (span P₀ a b x₁ z₂)).map Prod.snd) = tr P₀ a b x₁ z₂ := by
  have h := ch_eq_score hP (a, x₁) (b, z₂)
  unfold WaveLIS.score at h
  have e : (pl P₀).filter (WaveLIS.interior (a, x₁) (b, z₂)) = pl (span P₀ a b x₁ z₂) := by
    refine sorted_ext ((pl_sorted hP).filter _) (pl_sorted (btw_inj hP _ _)) fun c => ?_
    rw [List.mem_filter, mem_pl, mem_pl, span, mem_btw]
    refine and_congr_right fun _ => ?_
    simp only [WaveLIS.interior, decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e] at h
  exact_mod_cast h.symm

/-- The rank of the text is the rank of the library. -/
theorem rank_eq (hP : SlotInj P₀) (hp : p ∈ span P₀ a b x₁ z₂) :
    rank P₀ a b x₁ z₂ p = DynLIS.CubeBlock.rank (pl (span P₀ a b x₁ z₂)) p := by
  have hs : WaveLIS.Sorted (pl (span P₀ a b x₁ z₂)) := span_sorted hP
  apply le_antisymm
  · obtain ⟨C, h1, h2, h3, h4, h5⟩ := exists_rank hp
    have h6 : IsCh (C.erase p) := h2.subset (erase_subset _ _)
    have h7 := DynLIS.CubeBlock.K2.rank_ge (z := p) hs (pl_chain h6) fun c hc => by
      have hc := mem_erase.1 (mem_pl.1 hc)
      refine ⟨mem_pl.2 (h1 hc.2), ?_⟩
      rcases h2 c hc.2 p h3 hc.1 with h | h
      · exact h
      · exact absurd h.1 (not_lt.2 (h4 c hc.2).1)
    rw [pl_length, card_erase_of_mem h3, h5] at h7
    have := card_pos.2 ⟨p, h3⟩
    omega
  · obtain ⟨C, h1, h2, h3⟩ := DynLIS.CubeBlock.K2.rank_ex hs p
    obtain ⟨c1, c2⟩ := chain_ch h1
    have hn : p ∉ C.toFinset := fun h => lt_irrefl _ (h2 p (List.mem_toFinset.1 h)).2.1
    have := le_rank (p := p) (C := insert p C.toFinset) (insert_subset hp fun c hc => mem_pl.1 (h2 c (List.mem_toFinset.1 hc)).1) (by
      intro c hc d hd hne
      rw [mem_insert] at hc hd
      rcases hc with rfl | hc <;> rcases hd with rfl | hd
      · exact absurd rfl hne
      · exact .inr (h2 d (List.mem_toFinset.1 hd)).2
      · exact .inl (h2 c (List.mem_toFinset.1 hc)).2
      · exact c1 c hc d hd hne) (mem_insert_self _ _) (by
      intro c hc
      rw [mem_insert] at hc
      rcases hc with rfl | hc
      · exact le_rfl
      · have := (h2 c (List.mem_toFinset.1 hc)).2
        exact ⟨this.1.le, this.2.le⟩)
    rw [card_insert_of_notMem hn, c2] at this
    rw [← h3]; exact this

/-- A layer of the text has the points of the layer of the library. -/
theorem layer_mem (hP : SlotInj P₀) (ρ : ℕ) :
    p ∈ BelowHalf.layer 256 (tr P₀ a b x₁ z₂) (pl (span P₀ a b x₁ z₂)) ρ ↔ p ∈ layerAt P₀ a b x₁ z₂ ρ := by
  have hs : WaveLIS.Sorted (pl (span P₀ a b x₁ z₂)) := span_sorted hP
  have hm : ∀ q, q ∈ pl (span P₀ a b x₁ z₂) ∧ DynLIS.CubeBlock.rank (pl (span P₀ a b x₁ z₂)) q = ρ ↔
      q ∈ (span P₀ a b x₁ z₂).filter fun q => rank P₀ a b x₁ z₂ q = ρ := fun q => by
    rw [mem_pl, mem_filter]
    exact and_congr_right fun h => by rw [rank_eq hP h]
  have hc : (BelowHalf.level (pl (span P₀ a b x₁ z₂)) ρ).length =
      ((span P₀ a b x₁ z₂).filter fun q => rank P₀ a b x₁ z₂ q = ρ).card := by
    unfold BelowHalf.level
    rw [← List.toFinset_card_of_nodup ((pl_nodup _).filter _)]
    congr 1
    ext q
    rw [List.mem_toFinset, ← hm]
    exact BelowHalf.mem_level
  rw [BelowHalf.mem_layer, hm, hc, pl_length]
  unfold layerAt
  simp only
  split_ifs with h
  · exact ⟨fun k => k.2, fun k => ⟨h, k⟩⟩
  · exact ⟨fun k => absurd k.1 h, fun k => absurd k (notMem_empty _)⟩

/-- A layer attains a pair in the sense of the library if and only if it hits it. -/
theorem attains_iff (hP : SlotInj P) {M : List Pt} {L : Finset Pt} (h : ∀ p, p ∈ M ↔ p ∈ L) :
    BelowHalf.Attains (pl P) a b M x z ↔ Hits P a b L x z := by
  unfold BelowHalf.Attains Hits BelowHalf.through offer
  refine exists_congr fun p => ?_
  rw [h, strip_tr hP, ← ch_eq_score hP, ← ch_eq_score hP]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact_mod_cast Iff.rfl

theorem length_filter_ofFn {Q : ℕ} {β : Type*} (χ : Fin Q → ℕ) (g : ℕ → β) (s : β → Prop) [DecidablePred s] :
    (((List.ofFn χ).map g).filter fun M => decide (s M)).length = (univ.filter fun q => s (g (χ q))).card := by
  rw [List.ofFn_eq_map, List.map_map, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange Q).filter _)]
  congr 1
  ext q
  simp

/-- **More than `3Q/4` layers hit every pair**: the certificate of the library follows from "good" of the text. -/
theorem cert_of_good (h₀ : SlotInj P₀) (hP : SlotInj P) {Q : ℕ} {χ : Fin Q → ℕ} {t : BelowHalf.Term}
    (hg : ∀ x z, t.Has x z → GoodPair χ P₀ P a b t.l t.w x z) :
    BelowHalf.Cert (pl P) a b t (BelowHalf.layersS 256 (List.ofFn χ) (pl (span P₀ a b t.l t.w))).val.2 := by
  intro x z hxz
  have h := hg x z hxz
  rw [(BelowHalf.layersS_spec (span_sorted h₀) _).2, lis_span h₀, List.length_map, List.length_ofFn]
  unfold GoodPair at h
  refine h.trans_le (Nat.mul_le_mul_left _ (le_of_eq ?_))
  rw [length_filter_ofFn χ _ fun M => BelowHalf.Attains (pl P) a b M x z]
  congr 1
  refine filter_congr fun q _ => ?_
  exact (attains_iff hP fun p => layer_mem h₀ _).symm

end RangeLIS.PaperText.Below
