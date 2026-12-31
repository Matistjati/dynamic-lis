import RangeLIS.PaperText.EEventMask
import RangeLIS.PaperText.EEnds

/-!
# `E*.lean`, part 16: `lem:general` (a section of an earlier version of the text), mathematical part

(a) The pairs whose score changes are a union of `O(S)` products. The text gets this from `lem:strip` (the kernel of a strip). Here a direct proof: at the first column with a changed row, each value of `r₀`
except possibly one is a row where the lower state drops, and each value of `r₁` except one a row where the higher state drops; so there are at most `2Λ + 2` products for a state of length `Λ`.
(b) The changes of a leg form an interval. The time is in `EGeneralTime.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-! ### Lengths -/

theorem ch_le_len (P : Finset Pt) (u v : Pt) : ch P u v ≤ len P := by
  refine Finset.sup_mono (Finset.filter_subset_filter _ (Finset.powerset_mono.2 (Finset.filter_subset _ _)))

theorem len_mono {P Q : Finset Pt} (h : P ⊆ Q) : len P ≤ len Q := Finset.sup_mono (Finset.filter_subset_filter _ (Finset.powerset_mono.2 h))

theorem len_insert (P : Finset Pt) (c : Pt) : len (insert c P) ≤ len P + 1 := by
  refine Finset.sup_le fun C hC => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hC
  have h1 := Finset.mem_powerset.1 h1
  have m : C.erase c ∈ P.powerset.filter IsCh := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun d hd => by
    rcases Finset.mem_insert.1 (h1 (Finset.mem_of_mem_erase hd)) with e | e
    · exact absurd e (Finset.ne_of_mem_erase hd)
    · exact e, fun x hx y hy => h2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
  have := Finset.le_sup (f := Finset.card) m
  have := Finset.pred_card_le_card_erase (s := C) (a := c)
  unfold len; omega

/-- "at most `S` local events in the rectangle follow": `P 0` is the state at the build, `P t` the one after `t` events. "At any time there is at most one point at a position and at most one with a given key." -/
structure History (a b α β : ℤ) (S T : ℕ) (P : ℕ → Finset Pt) : Prop where
  few : T ≤ S
  rect : ∀ t ≤ T, ∀ c ∈ P t, (a < c.1 ∧ c.1 ≤ b) ∧ α < c.2 ∧ c.2 ≤ β
  one : ∀ t ≤ T, OnePer (P t)
  step : ∀ t < T, ∃ c, (c ∉ P t ∧ P (t + 1) = insert c (P t)) ∨ (c ∈ P t ∧ P (t + 1) = (P t).erase c)

variable {a b α β : ℤ} {S T : ℕ} {P : ℕ → Finset Pt}

/-- "of length at most `800S` at the build and `801S` later" -/
theorem History.len_le (h : History a b α β S T P) : ∀ t ≤ T, len (P t) ≤ len (P 0) + t
  | 0, _ => le_rfl
  | t + 1, ht => by
    have ih := h.len_le t (by omega)
    obtain ⟨c, ⟨-, e⟩ | ⟨-, e⟩⟩ := h.step t ht
    · have := len_insert (P t) c; rw [e]; omega
    · have := len_mono (Finset.erase_subset c (P t)); rw [e]; omega

/-- one event: the state `U` with the point and the state `U.erase c` without it -/
theorem History.event (h : History a b α β S T P) {t : ℕ} (ht : t < T) :
    ∃ (U : Finset Pt) (c : Pt), c ∈ U ∧ OnePer U ∧ (∀ d ∈ U, (a < d.1 ∧ d.1 ≤ b) ∧ α < d.2 ∧ d.2 ≤ β) ∧ len U ≤ len (P 0) + S ∧
      ((P (t + 1) = U ∧ P t = U.erase c) ∨ (P t = U ∧ P (t + 1) = U.erase c)) := by
  have few := h.few
  obtain ⟨c, ⟨n, e⟩ | ⟨m, e⟩⟩ := h.step t ht
  · refine ⟨P (t + 1), c, by rw [e]; exact Finset.mem_insert_self _ _, h.one _ ht, h.rect _ ht, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · have := h.len_le (t + 1) ht; omega
    · rw [e, Finset.erase_insert n]
  · refine ⟨P t, c, m, h.one t ht.le, h.rect t ht.le, ?_, Or.inr ⟨rfl, e⟩⟩
    have := h.len_le t ht.le; omega

/-! ### (a) few products -/

/-- pairs of two values that decrease together: at most as many as there are values -/
theorem pairs_le {Z : Finset ℤ} {f g : ℤ → ℤ} (hf : ∀ z z', z ≤ z' → f z' ≤ f z) (hg : ∀ z z', z ≤ z' → g z' ≤ g z) :
    (Z.image fun z => (f z, g z)).card ≤ (Z.image f).card + (Z.image g).card := by
  set U := Z.image f
  set V := Z.image g
  have key : ∀ z ∈ Z, ∀ z' ∈ Z, z ≤ z' → (f z, g z) ≠ (f z', g z') →
      (U.filter (· ≤ f z')).card + (V.filter (· ≤ g z')).card < (U.filter (· ≤ f z)).card + (V.filter (· ≤ g z)).card := by
    intro z hz z' hz' l ne
    have a1 := hf z z' l
    have a2 := hg z z' l
    have s1 : U.filter (· ≤ f z') ⊆ U.filter (· ≤ f z) := Finset.monotone_filter_right U fun _ _ h => h.trans a1
    have s2 : V.filter (· ≤ g z') ⊆ V.filter (· ≤ g z) := Finset.monotone_filter_right V fun _ _ h => h.trans a2
    rcases a1.lt_or_eq with l1 | e1
    · exact add_lt_add_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_of_subset s1 |>.2
        ⟨f z, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f hz, le_rfl⟩, fun h => absurd (Finset.mem_filter.1 h).2 (not_le.2 l1)⟩)) (Finset.card_le_card s2)
    · have l2 : g z' < g z := lt_of_le_of_ne a2 fun e2 => ne (by rw [e1, e2])
      exact add_lt_add_of_le_of_lt (Finset.card_le_card s1) (Finset.card_lt_card (Finset.ssubset_iff_of_subset s2 |>.2
        ⟨g z, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem g hz, le_rfl⟩, fun h => absurd (Finset.mem_filter.1 h).2 (not_le.2 l2)⟩))
  have := Finset.card_le_card_of_injOn (s := Z.image fun z => (f z, g z)) (t := Finset.Icc 1 (U.card + V.card)) (fun q => (U.filter (· ≤ q.1)).card + (V.filter (· ≤ q.2)).card)
    (fun q hq => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
      refine Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨?_, add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)⟩)
      have : 0 < (U.filter (· ≤ f z)).card := Finset.card_pos.2 ⟨f z, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f hz, le_rfl⟩⟩
      exact Nat.add_pos_left this _)
    (fun q hq q' hq' e => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq')
      by_contra ne
      rcases le_total z z' with l | l
      · exact absurd e (key z hz z' hz' l ne).ne'
      · exact absurd e (key z' hz' z hz l (Ne.symm ne)).ne)
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at this

/-- "each piece on which `[r₀,r₁]` is not empty gives one product" -/
theorem products {A : ℤ → ℤ → Prop} {R₀ R₁ C₀ C₁ : ℤ} (hA : InBox A R₀ R₁ C₀ C₁) (hm : Frame.Mask A) {Z : Finset ℤ} (hZ : ∀ z, z ∈ Z ↔ ∃ s, A s z) :
    ∃ L, IsUnion A L ∧ L.length = (Z.image fun z => (endLo A R₁ z, endHi A R₁ z)).card := by
  classical
  set f : ℤ → ℤ × ℤ := fun z => (endLo A R₁ z, endHi A R₁ z)
  have ne : ∀ q ∈ Z.image f, (Z.filter fun z => f z = q).Nonempty := fun q hq => by
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hq
    exact ⟨z, Finset.mem_filter.2 ⟨hz, e⟩⟩
  refine ⟨(Z.image f).attach.toList.map fun q => (q.1, ((Z.filter fun z => f z = q.1).min' (ne q.1 q.2), (Z.filter fun z => f z = q.1).max' (ne q.1 q.2))), fun s z => ?_, by simp⟩
  constructor
  · intro h
    have hz := (hZ z).2 ⟨s, h⟩
    have mq := Finset.mem_image_of_mem f hz
    have mz : z ∈ Z.filter fun y => f y = f z := Finset.mem_filter.2 ⟨hz, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨⟨f z, mq⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), rfl⟩, (slice hA hm s z).1 h, Finset.min'_le _ z mz, Finset.le_max' _ z mz⟩
  · rintro ⟨B, hB, h1, h2, h3⟩
    obtain ⟨⟨q, hq⟩, -, rfl⟩ := List.mem_map.1 hB
    have e1 := (Finset.mem_filter.1 (Finset.min'_mem _ (ne q hq))).2
    have e2 := (Finset.mem_filter.1 (Finset.max'_mem _ (ne q hq))).2
    have l1 := endLo_anti hA h2
    have l2 := endLo_anti hA h3
    have l3 := endHi_anti hA h2
    have l4 := endHi_anti hA h3
    dsimp only at l1 l2 l3 l4
    have a1 := congrArg Prod.fst e1; have a2 := congrArg Prod.snd e1; have a3 := congrArg Prod.fst e2; have a4 := congrArg Prod.snd e2
    dsimp only [f] at a1 a2 a3 a4 h1 l1 l2 l3 l4
    exact (slice hA hm s z).2 ⟨by omega, by omega⟩

end E
end RangeLIS.PaperText
