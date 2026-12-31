import RangeLIS.Short.FixedDefs
import RangeLIS.Short.LeafSide

/-!
# lem:fixed, part 12: a group with a single term

**Paper:** `lem:fixed`: "In each group there is only *one* term, an ordinary leaf with the whole range."

**`one_view`**: the view of such a group is right, if the helper of the transfer and that of the starting legs are.  `void_good`: the profiles of an empty slab.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open Pass (Term Placed Tree)

variable {W : Truth} {I : Place} {u D ω κ cφ cρ m i : ℕ} {fin : Prop} {s l : Side} {src : List PaperText.Below.Pt} {i₀ : ℤ}

theorem seen_all : seen W I u D I.d I.e = (I.own W u D).length := by
  unfold seen
  rw [List.filter_eq_self.2 fun v hv => ?_]
  unfold Place.own at hv
  have := (List.mem_filter.1 hv).2
  rw [decide_eq_true_eq] at this ⊢
  exact this.2.2

/-- **The view of a group with one term.** -/
theorem one_view (hI : I.d ≤ I.e) (hω : 2 ≤ ω) (hm : m ≤ 2 * W.n) (hs : let k := (I.own W u D).length; s.Good (full I.d I.e I.d I.e) (transAt W I u) (transAt W I D) k ω κ (cφ * k) (cρ * k) fin)
    (hl : let k := (I.own W u D).length; l.Good (legShape I src i₀) (legsAt W I src i₀ u) (legsAt W I src i₀ D) k ω κ (cφ * k) (cρ * k) fin) : (oneView I m (I.own W u D).length s l).Good W I u D ω κ cφ cρ fin (Pairs I) src i₀ := by
  obtain ⟨τ, hτ⟩ : ∃ τ : TermView, τ = ⟨⟨I.d, I.e, I.d, I.e⟩, true, .ord s, [], 1, m⟩ := ⟨_, rfl⟩
  have tm : ∀ j τ', ((oneView I m (I.own W u D).length s l).term j).val = some τ' ↔ j = 0 ∧ τ' = τ := fun j τ' => by
    change (if j = 0 then some _ else none) = some τ' ↔ _
    rw [hτ]; split_ifs with h
    · simp [h, eq_comm]
    · simp [h]
  have mem : ∀ j, j ∈ (oneView I m (I.own W u D).length s l).all.val ↔ j = 0 := fun j => List.mem_singleton
  have ex : ∀ (P : TermView → Prop) j, (∃ τ', ((oneView I m (I.own W u D).length s l).term j).val = some τ' ∧ P τ') ↔ j = 0 ∧ P τ := fun P j => by
    constructor
    · rintro ⟨τ', h, p⟩; obtain ⟨h1, rfl⟩ := (tm _ _).1 h; exact ⟨h1, p⟩
    · rintro ⟨h, p⟩; exact ⟨τ, (tm _ _).2 ⟨h, rfl⟩, p⟩
  have box : τ.box = ⟨I.d, I.e, I.d, I.e⟩ := by rw [hτ]
  refine ⟨⟨List.nodup_singleton 0, Nat.zero_le _⟩, fun j => ⟨Nat.zero_le _, ?_, fun τ' h => ?_⟩, fun x z h => ⟨0, (ex _ _).2 ⟨rfl, ?_⟩, fun j h' => ((ex _ _).1 h').1⟩, fun j τ' h x z h1 h2 h3 => ?_, ?_, fun z h1 h2 => ⟨Nat.zero_le _, List.nodup_singleton 0, fun j => ?_⟩,
    fun x h1 h2 => ⟨Nat.zero_le _, List.nodup_singleton 0, fun j => ?_⟩, ⟨Nat.zero_le _, ?_, fun j => ?_⟩, hl⟩
  · rw [mem]
    change _ ↔ (if j = 0 then some _ else none) ≠ none
    split_ifs with h <;> simp [h]
  · obtain ⟨-, rfl⟩ := (tm _ _).1 h
    refine ⟨?_, ?_, fun s' e => ?_, fun ls e => ?_, fun ls e => ?_, ?_⟩
    · rw [box]; exact ⟨⟨le_rfl, hI, le_rfl, le_rfl, le_rfl⟩, hI⟩
    · rw [hτ]; simp
    · rw [hτ] at e; cases e
      rw [box]; dsimp only; rw [seen_all]; exact hs
    · rw [hτ] at e; cases e
    · rw [hτ] at e; cases e
    · rw [hτ]; exact ⟨le_rfl, hm⟩
  · rw [box]; obtain ⟨h1, h2, h3⟩ := h; exact ⟨⟨h1, h2.trans h3⟩, h1.trans h2, h3⟩
  · obtain ⟨-, rfl⟩ := (tm _ _).1 h
    rw [box] at h1 h2; exact ⟨h1.1, h3, h2.2⟩
  · classical
    refine ⟨fun _ => ⟨τ.box, I.d, I.e, 0⟩, ⟨fun _ => ?_, fun _ => by dsimp only; omega, fun _ _ _ => Or.inl rfl, fun q => ?_⟩, fun j τ' h => ?_⟩
    · rw [box]; exact ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
    · refine (Finset.card_le_one.2 fun x _ y _ => ?_).trans (by omega)
      exact Subtype.ext (((mem _).1 x.2).trans ((mem _).1 y.2).symm)
    · obtain ⟨-, rfl⟩ := (tm _ _).1 h; rfl
  · rw [ex, box]; change j ∈ [0] ↔ _
    simp only [List.mem_singleton]; exact ⟨fun h => ⟨h, h1, h2⟩, fun h => h.1⟩
  · rw [ex, box]; change j ∈ [0] ↔ _
    simp only [List.mem_singleton]; exact ⟨fun h => ⟨h, h1, h2⟩, fun h => h.1⟩
  · change (if (I.own W u D).length = 0 then [] else [0] : List ℕ).Nodup; split_ifs <;> simp
  · rw [ex, box]; dsimp only; rw [seen_all]
    change j ∈ (if (I.own W u D).length = 0 then [] else [0] : List ℕ) ↔ _
    split_ifs with h
    · simp only [List.not_mem_nil, false_iff]; omega
    · simp only [List.mem_singleton]; exact ⟨fun h' => ⟨h', by omega⟩, fun h' => h'.1⟩

/-- The profiles of an empty slab never change. -/
theorem void_good {n k φ ρ : ℕ} {S : Shape} {A B : Mat} (hA : ∀ x z, S.Feas x z → A x z = if x ≤ z then 0 else -Om n * (x - z)) (hB : ∀ x z, S.Feas x z → B x z = A x z) (p : Low.Near S k A B) (h1 : 1 ≤ κ) : (voidSide n).Good S A B k ω κ φ ρ fin := by
  have r : (voidEntry n).Reads S A ω := fun x z f => ⟨(hA x z f).symm, Nat.zero_le _⟩
  refine ⟨r, p, Curve.Little.good_mono (zero_good (D := fun _ _ => 0) (fun _ _ => rfl) h1) (fun i z f => by rw [hB i z f]; ring) le_rfl (Nat.zero_le _) (Nat.zero_le _), fun _ x z f => ⟨((hB x z f).trans (hA x z f)).symm, Nat.zero_le _⟩, fun _ b hb => ⟨fun c => ?_, Nat.zero_le _⟩⟩
  change some 0 = some c ↔ _
  constructor
  · intro e x z h; cases e; dsimp only; rw [hB x z (hb.2 x z h)]; ring
  · intro h
    have o : b.Has b.r₁ b.c₁ := ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩
    have := h _ _ o
    dsimp only at this
    rw [hB _ _ (hb.2 _ _ o), sub_self] at this; rw [this]

end RangeLIS.Short.Fixed
