import RangeLIS.Short.CellsScore

/-!
# Short proof: the rows of a rectangle, and the program for one rectangle

**Paper:** lem:cold-desk (the sites whose upper neighbour is the height of a point), eq:pivots, eq:quota.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.PaperText.Below (tr span pl)
open RangeLIS.BelowHalf.Sel (Marks)
open RangeLIS.Curve.Ind (Truth Place)
open DynLIS.CubeOuter.O2 (byKey)
open Pass (Term)

variable {W : Truth} {I : Place} {b u : ℕ}

theorem mapsT_val {α β : Type} (f : α → Steps β) : ∀ l : List α, (stepsT f l).val = l.map fun x => (f x).val
  | [] => rfl
  | x :: l => by simp only [stepsT, val_bind, val_pure, List.map_cons, mapsT_val f l]

theorem rowsT_val (X₁ : ℤ) (ps : List PaperText.Below.Pt) : (rowsT X₁ ps).val = ((msort byKey ps.length ps).1.filter fun q => decide (q.2 ≤ X₁)).map (fun q => q.2 - 1) ++ [X₁] := rfl

/-- **The rows are right**, for points with different heights in `(X₀, C₁]`. -/
theorem rowsT_spec {X₀ X₁ : ℤ} (h : X₀ ≤ X₁) {ps : List PaperText.Below.Pt} (nd : (ps.map Prod.snd).Nodup) (inside : ∀ q ∈ ps, X₀ < q.2) :
    (rowsT X₁ ps).val.Pairwise (· < ·) ∧ ∀ x, x ∈ (rowsT X₁ ps).val ↔ (X₀ ≤ x ∧ x ≤ X₁) ∧ (x = X₁ ∨ ∃ q ∈ ps, q.2 = x + 1) := by
  have pm : (msort byKey ps.length ps).1.Perm ps := msort_perm byKey _ _
  have key : (msort byKey ps.length ps).1.Pairwise fun p q => p.2 < q.2 := by
    have k := DynLIS.CubeOuter.O2.sort_keyed (n := ps.length) (S := ps) nd.of_map le_rfl
    refine List.Pairwise.imp_of_mem (fun {p q} hp hq hpq => ?_) k
    have hpq' : p.2 < q.2 ∨ p.2 = q.2 ∧ q.1 < p.1 := hpq
    rcases hpq' with h1 | ⟨h1, h2⟩
    · exact h1
    · have := List.inj_on_of_nodup_map nd (pm.mem_iff.1 hp) (pm.mem_iff.1 hq) h1
      rw [this] at h2; omega
  rw [rowsT_val]
  constructor
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_map.2 ((key.filter _).imp fun h => by omega), List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    have := of_decide_eq_true (List.mem_filter.1 hq).2
    rw [List.mem_singleton.1 hy]; omega
  · intro x
    rw [List.mem_append, List.mem_map, List.mem_singleton]
    constructor
    · rintro (⟨q, hq, rfl⟩ | rfl)
      · obtain ⟨q1, q2⟩ := List.mem_filter.1 hq
        have q2 := of_decide_eq_true q2
        have q1 := pm.mem_iff.1 q1
        have := inside q q1
        exact ⟨by omega, Or.inr ⟨q, q1, by omega⟩⟩
      · exact ⟨⟨h, le_rfl⟩, Or.inl rfl⟩
    · rintro ⟨⟨h1, h2⟩, h3 | ⟨q, hq, e⟩⟩
      · exact Or.inr h3
      · by_cases hx : x = X₁
        · exact Or.inr hx
        · exact Or.inl ⟨q, List.mem_filter.2 ⟨pm.mem_iff.2 hq, decide_eq_true (by omega)⟩, by omega⟩

/-- One layer as a list of pivots. -/
theorem layer_marks (hW : W.Ok b) {l w : ℤ} {ps : List PaperText.Below.Pt} (h : ps ∈ layersOf W I u l w) :
    Marks I.a I.b 1 (bare ps).W (bare ps).mk' ∧ ps.Pairwise (fun p q => p.2 < q.2) ∧ (∀ p ∈ ps, l < p.2 ∧ p.2 ≤ w) ∧
      ps.length * tr (I.file W u) I.a I.b l w ≤ Curve.Sample.bins W.n * (span (I.file W u) I.a I.b l w).card := by
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 h
  have one := Curve.Little.file_each hW I u
  have hs := PaperText.Below.span_sorted (a := I.a) (b := I.b) (x₁ := l) (z₂ := w) one.slotInj
  have nd : ((pl (span (I.file W u) I.a I.b l w)).map Prod.snd).Nodup := by
    refine List.pairwise_map.2 (hs.imp_of_mem fun {p q} hp hq hlt e => ?_)
    have mp := (PaperText.Below.mem_btw.1 (PaperText.Below.mem_pl.1 hp)).1
    have mq := (PaperText.Below.mem_btw.1 (PaperText.Below.mem_pl.1 hq)).1
    have := one p mp q mq (Or.inr e)
    rw [this] at hlt; exact absurd hlt (lt_irrefl _)
  have rise := BelowHalf.layer_rising (B := Curve.Sample.bins W.n) (H := tr (I.file W u) I.a I.b l w) hs nd (1 + c % tr (I.file W u) I.a I.b l w)
  have mem : ∀ p ∈ BelowHalf.layer (Curve.Sample.bins W.n) (tr (I.file W u) I.a I.b l w) (pl (span (I.file W u) I.a I.b l w)) (1 + c % tr (I.file W u) I.a I.b l w), (I.a < p.1 ∧ p.1 ≤ I.b) ∧ l < p.2 ∧ p.2 ≤ w := fun p hp => by
    obtain ⟨-, u1, u2⟩ := PaperText.Below.mem_btw.1 (PaperText.Below.mem_pl.1 (BelowHalf.mem_layer.1 hp).2.1)
    exact ⟨⟨u1.1, u2.1⟩, u1.2, u2.2⟩
  have size := BelowHalf.layer_size (Curve.Sample.bins W.n) (tr (I.file W u) I.a I.b l w) (pl (span (I.file W u) I.a I.b l w)) (1 + c % tr (I.file W u) I.a I.b l w)
  rw [PaperText.Below.pl_length] at size
  generalize BelowHalf.layer (Curve.Sample.bins W.n) (tr (I.file W u) I.a I.b l w) (pl (span (I.file W u) I.a I.b l w)) (1 + c % tr (I.file W u) I.a I.b l w) = ps at rise mem size
  have get : ∀ p, 1 ≤ p → p ≤ (bare ps).W → ∃ h : (p - 1).toNat < ps.length, (bare ps).mk' p = ps[(p - 1).toNat] := fun p h1 h2 => by
    have h2 : p ≤ (ps.toArray.size : ℤ) := h2
    rw [List.size_toArray] at h2
    have : (p - 1).toNat < ps.length := by omega
    refine ⟨this, ?_⟩
    show ps.toArray.getD (p - 1).toNat (0, 0) = _
    have h3 : (p - 1).toNat < ps.toArray.size := by rw [List.size_toArray]; exact this
    unfold Array.getD
    rw [dif_pos h3]; rfl
  refine ⟨⟨fun p h1 h2 => ?_, fun p q hp hq hpq => ?_⟩, rise.imp fun h => h.2, fun p hp => (mem p hp).2, size⟩
  · obtain ⟨h, e⟩ := get p h1 h2
    have := (mem _ (List.getElem_mem h)).1
    rw [e]; exact ⟨this.1.le, this.2⟩
  · obtain ⟨h, e⟩ := get p hp.1 hp.2
    obtain ⟨h', e'⟩ := get q hq.1 hq.2
    rw [e, e']
    rcases hpq.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · have := List.pairwise_iff_getElem.1 rise _ _ h h' (by have := hp.1; omega)
      exact ⟨this.1.le, this.2.le⟩

end RangeLIS.Short
