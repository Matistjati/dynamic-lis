import RangeLIS.PaperText.CPlanDefs
import RangeLIS.PaperText.AStatic
import RangeLIS.CubeOuter.CutTails
import RangeLIS.Charges.Static

/-! # The plan of a copy, 2: points as lists, sorting, and the two lengths

The points of a set come as a list by increasing position. Then `T₀(x,z)` is `T_w(x,z)` for the word `w` of the keys (`lem:static` of `A*.lean` reads it), and the rank of a point is
one more than the length of a longest increasing subsequence of the smaller keys before it. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {M Y : ℕ} {L : List (ℕ × ℕ)}

/-- By increasing position. -/
abbrev ByPos (L : List (ℕ × ℕ)) : Prop := L.Pairwise fun a b => a.1 < b.1
/-- By increasing key. -/
abbrev ByKey (L : List (ℕ × ℕ)) : Prop := L.Pairwise fun a b => a.2 < b.2

theorem ByPos.nodup (h : ByPos L) : L.Nodup := h.imp fun h e => by subst e; exact lt_irrefl _ h
theorem ByKey.nodup (h : ByKey L) : L.Nodup := h.imp fun h e => by subst e; exact lt_irrefl _ h

/-- An increasing subsequence of the keys is a chain. -/
theorem chain_of_sub (hL : ByPos L) {s : List ℕ} (hs : s.Sublist (L.map Prod.snd)) (hi : s.Pairwise (· < ·)) :
    ∃ C ⊆ L.toFinset, IsCh C ∧ #C = s.length ∧ ∀ c ∈ C, c.2 ∈ s := by
  obtain ⟨C, hC, rfl⟩ := List.sublist_map_iff.1 hs
  have h1 : C.Pairwise SLt := (hL.sublist hC).and (List.pairwise_map.1 hi)
  refine ⟨C.toFinset, fun c hc => List.mem_toFinset.2 (hC.subset (List.mem_toFinset.1 hc)), fun a ha b hb hab => ?_, ?_, fun c hc => List.mem_map_of_mem (List.mem_toFinset.1 hc)⟩
  · haveI : Std.Symm fun a b : ℕ × ℕ => a ≠ b → SLt a b ∨ SLt b a := ⟨fun a b h e => (h e.symm).symm⟩
    have : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → SLt a b ∨ SLt b a :=
      fun a ha b hb => (List.Pairwise.forall_of_forall (R := fun a b => a ≠ b → SLt a b ∨ SLt b a) (fun _ _ e => absurd rfl e) (h1.imp fun h _ => Or.inl h)) ha hb
    exact this a (List.mem_toFinset.1 ha) b (List.mem_toFinset.1 hb) hab
  · rw [List.toFinset_card_of_nodup (hL.sublist hC).nodup, List.length_map]

/-- The keys of a chain are an increasing subsequence. -/
theorem sub_of_chain (hL : ByPos L) {C : Finset (ℕ × ℕ)} (hC : C ⊆ L.toFinset) (h : IsCh C) :
    ∃ s : List ℕ, s.Sublist (L.map Prod.snd) ∧ s.Pairwise (· < ·) ∧ s.length = #C ∧ ∀ k ∈ s, ∃ c ∈ C, c.2 = k := by
  classical
  have hm : ∀ c, c ∈ L.filter (fun c => decide (c ∈ C)) ↔ c ∈ C := fun c => by
    simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.1 (hC h), h⟩⟩
  refine ⟨(L.filter fun c => decide (c ∈ C)).map Prod.snd, List.filter_sublist.map _, List.pairwise_map.2 ?_, ?_, fun k hk => ?_⟩
  · refine (hL.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab => ?_
    rcases h a ((hm a).1 ha) b ((hm b).1 hb) (fun e => by subst e; exact lt_irrefl _ hab) with h | h
    · exact h.2
    · exact absurd h.1 (by omega)
  · have e : (L.filter fun c => decide (c ∈ C)).toFinset = C := by ext c; rw [List.mem_toFinset, hm]
    rw [List.length_map, ← List.toFinset_card_of_nodup (hL.nodup.filter _), e]
  · obtain ⟨c, hc, e⟩ := List.mem_map.1 hk; exact ⟨c, (hm c).1 hc, e⟩

/-- **`T₀` is the transfer of the word of the keys.** -/
theorem T_transfer_plan {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) (hL : ByPos L) (e : L.toFinset = P) {x z : ℕ} (h : x ≤ z) : T M P x z = transfer (L.map Prod.snd) x z := by
  rw [T_eq_len h]; norm_cast
  apply le_antisymm
  · obtain ⟨C, h1, h2, h3⟩ := exists_len (box P (0, x) (M, z))
    obtain ⟨s, s1, s2, s3, s4⟩ := sub_of_chain hL (C := C) (fun c hc => by rw [e]; exact (mem_box.1 (h1 hc)).1) h2
    rw [← h3, ← s3]
    refine IncSub.length_le ⟨s1, s2, fun k hk => ?_⟩
    obtain ⟨c, hc, rfl⟩ := s4 k hk
    have := mem_box.1 (h1 hc); exact ⟨this.2.1.2, this.2.2.2⟩
  · refine transfer_le fun s hs => ?_
    obtain ⟨C, c1, c2, c3, c4⟩ := chain_of_sub hL hs.sub hs.inc
    rw [← c3]
    refine card_le_len c2 fun c hc => ?_
    have hcP : c ∈ P := by rw [← e]; exact c1 hc
    have := hs.win _ (c4 c hc); have p := hP.pos c hcP
    exact mem_box.2 ⟨hcP, ⟨by dsimp only; omega, this.1⟩, ⟨p.2, this.2⟩⟩

theorem isWord_keys {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) (hL : ByPos L) (e : L.toFinset = P) : IsWord (L.map Prod.snd) ∧ ∀ h ∈ L.map Prod.snd, h ≤ Y := by
  have m : ∀ c ∈ L, c ∈ P := fun c hc => by rw [← e]; exact List.mem_toFinset.2 hc
  refine ⟨⟨(List.nodup_map_iff_inj_on hL.nodup).2 fun a ha b hb h => hP.inj_key a (m a ha) b (m b hb) h, fun h hh => ?_⟩, fun h hh => ?_⟩ <;>
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hh
  · exact (hP.key c (m c hc)).1
  · exact (hP.key c (m c hc)).2

/-- **The rank of a point**: one more than the longest increasing subsequence of the smaller keys before it. -/
theorem rank_lis {pre ps : List (ℕ × ℕ)} {p : ℕ × ℕ} (hL : ByPos (pre ++ p :: ps)) :
    rank (pre ++ p :: ps).toFinset p = DynLIS.lis ((pre.map fun c => (c.2 : ℤ)).filter fun k => decide (k ≤ (p.2 : ℤ) - 1)) + 1 := by
  classical
  obtain ⟨hpre, hps, hx⟩ := List.pairwise_append.1 hL
  have hpos : ∀ b ∈ (pre ++ p :: ps), SLt b p → b ∈ pre := fun b hb h => by
    rcases List.mem_append.1 hb with h1 | h1
    · exact h1
    · rcases List.mem_cons.1 h1 with rfl | h1
      · exact absurd h (SLt.irrefl _)
      · have := (List.pairwise_cons.1 hps).1 b h1; exact absurd h.1 (by omega)
  have hpm : p ∈ (pre ++ p :: ps).toFinset := by simp
  have cast : (pre.map fun c => (c.2 : ℤ)) = (pre.map Prod.snd).map fun k : ℕ => (k : ℤ) := by rw [List.map_map]; rfl
  apply le_antisymm
  · obtain ⟨B, b1, b2, b3, b4, b5⟩ := exists_rank hpm
    rw [← b5, ← card_erase_add_one b3]
    refine Nat.add_le_add_right ?_ 1
    have hb : ∀ b ∈ B.erase p, SLt b p := fun b hb => (b4 b (mem_of_mem_erase hb)).resolve_left (ne_of_mem_erase hb)
    obtain ⟨s, s1, s2, s3, s4⟩ := sub_of_chain hpre (C := B.erase p) (fun b hb' => List.mem_toFinset.2 (hpos b (List.mem_toFinset.1 (b1 (mem_of_mem_erase hb'))) (hb b hb')))
      (b2.mono (erase_subset _ _))
    rw [← s3, ← List.length_map (f := fun k : ℕ => (k : ℤ))]
    refine DynLIS.le_lis (DynLIS.sublist_filter_of (by rw [cast]; exact s1.map _) fun k hk => ?_) (List.pairwise_map.2 (s2.imp fun h => by exact_mod_cast h))
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    obtain ⟨c, hc, rfl⟩ := s4 k' hk'
    have := (hb c hc).2; simp only [decide_eq_true_eq]; omega
  · obtain ⟨s, s1, s2, s3⟩ := DynLIS.exists_lis ((pre.map fun c => (c.2 : ℤ)).filter fun k => decide (k ≤ (p.2 : ℤ) - 1))
    rw [← s3]
    have s4 : ∀ k ∈ s, k ≤ (p.2 : ℤ) - 1 := fun k hk => by simpa using (List.mem_filter.1 (s1.subset hk)).2
    have s6 := s1.trans List.filter_sublist
    rw [cast] at s6
    obtain ⟨s', s5, rfl⟩ := List.sublist_map_iff.1 s6
    obtain ⟨C, c1, c2, c3, c4⟩ := chain_of_sub hpre s5 ((List.pairwise_map.1 s2).imp fun h => by exact_mod_cast h)
    have hC : ∀ c ∈ C, SLt c p := fun c hc =>
      ⟨hx c (List.mem_toFinset.1 (c1 hc)) p (by simp), by have := s4 _ (List.mem_map_of_mem (c4 c hc)); omega⟩
    have hpC : p ∉ C := fun h => SLt.irrefl _ (hC p h)
    rw [List.length_map, ← c3, ← card_insert_of_notMem hpC]
    refine card_le_rank (insert_subset hpm fun c hc => ?_) ?_ (mem_insert_self _ _) fun b hb => ?_
    · have := List.mem_toFinset.1 (c1 hc); simp [this]
    · intro a ha b hb hab
      rcases mem_insert.1 ha with ea | ha' <;> rcases mem_insert.1 hb with eb | hb'
      · exact absurd (ea.trans eb.symm) hab
      · rw [ea]; exact Or.inr (hC b hb')
      · rw [eb]; exact Or.inl (hC a ha')
      · exact c2 a ha' b hb' hab
    · rcases mem_insert.1 hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr (hC b hb)

/-! ### Sorting -/

/-- Sorting by a number that is different for different elements. -/
theorem sort_by {α : Type} (f : α → ℕ) (L : List α) (hf : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) (hn : L.Nodup) {N : ℕ} (hN : L.length ≤ N) :
    let r := Charges.msortS (fun a b => decide (f a ≤ f b)) L.length L
    r.val.Pairwise (fun a b => f a < f b) ∧ (∀ a, a ∈ r.val ↔ a ∈ L) ∧ r.val.length = L.length ∧ r.cost ≤ 12 * DynLIS.CubeOuter.lg N * L.length + 3 := by
  intro r
  have e : r.val = (msort (fun a b => decide (f a ≤ f b)) L.length L).1 := Charges.msortS_val _ _ _
  have hp : r.val.Perm L := by rw [e]; exact msort_perm _ _ _
  have hs : r.val.Pairwise fun a b => decide (f a ≤ f b) = true := by
    rw [e]
    exact KP.msort_pairwise _ (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _ _ le_rfl
  refine ⟨?_, fun a => hp.mem_iff, hp.length_eq, ?_⟩
  · refine (hs.and (hp.nodup_iff.2 hn)).imp_of_mem fun {a b} ha hb h => ?_
    have := of_decide_eq_true h.1
    exact lt_of_le_of_ne this fun e => h.2 (hf a (hp.mem_iff.1 ha) b (hp.mem_iff.1 hb) e)
  · refine (Charges.msortS_cost _ _ _).trans ?_
    have := DynLIS.CubeOuter.O2.msort_steps (fun a b => decide (f a ≤ f b)) L.length L hN
    calc _ ≤ 3 * (4 * DynLIS.CubeOuter.lg N * L.length + 1) := Nat.mul_le_mul_left _ this
      _ = _ := by ring

end RangeLIS.PaperText.Cube
