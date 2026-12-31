import RangeLIS.PaperText.CCountLocalVal
import RangeLIS.PaperText.CCountRepairs

/-! # Counts, 7: one call of an operation of a copy

`callA` is `textOps` with the counted `localA` and `externalA`. `Call.probes`, `Call.seams`, `Call.rows`: how many probes the call asks, how many seams the
trees of the copy have, how many rows the trees have that are built again. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {S M Y Q : ℕ}

open Classical in
/-- The lower state and the point of a local event. -/
noncomputable def evOf : Hist → Option (Finset (ℕ × ℕ) × (ℕ × ℕ))
  | P' :: P :: _ => if h : (P' \ P).Nonempty then some (P, h.choose) else if h : (P \ P').Nonempty then some (P', h.choose) else none
  | _ => none

open Classical in
/-- The higher and the lower profile of an external event, and the interval `I`. -/
noncomputable def extOf (Y : ℕ) (f f' : ℕ → ℕ) : Option ((ℕ → ℕ) × (ℕ → ℕ) × (ℕ × ℕ)) :=
  if h : ∃ x : ℕ × ℕ, x.1 ≤ x.2 ∧ ∀ y ≤ Y, f' y = f y + if x.1 ≤ y ∧ y ≤ x.2 then 1 else 0 then some (f', f, h.choose)
  else if h : ∃ x : ℕ × ℕ, x.1 ≤ x.2 ∧ ∀ y ≤ Y, f y = f' y + if x.1 ≤ y ∧ y ≤ x.2 then 1 else 0 then some (f, f', h.choose)
  else none

/-- `Local` and `External` of the text (`textOps`) with the counter of the probes. -/
noncomputable def callA (S M Y : ℕ) (χ : Fin Q → ℕ) : Call → Asked (Option (ℕ × ℕ))
  | .loc H f => match evOf H with
    | some (P, c) => localA ((viewOf S M Y χ H P f).add c) (viewOf S M Y χ H P f) c.2
    | none => pure none
  | .ext H f f' => match extOf Y f f' with
    | some (hi, _, x) => externalA (viewOf S M Y χ H (H.headD ∅) hi) x.1 x.2
    | none => pure none

/-- The keys at the build. -/
def Hist.keys0 (H : Hist) : Finset ℕ := (Hist.base H).image Prod.snd

/-- The number of probes of the call. -/
noncomputable def Call.probes (S M Y : ℕ) (χ : Fin Q → ℕ) (q : Call) : ℕ := (callA S M Y χ q).n

/-- The number of seams of all trees of the copy, for the change of the call. -/
noncomputable def Call.seams (S M Y : ℕ) (χ : Fin Q → ℕ) : Call → ℕ
  | .loc H f => match evOf H with
    | some (P, c) => locSeams (viewOf S M Y χ H P f) c H.keys0
    | none => 0
  | .ext H f f' => match extOf Y f f' with
    | some (hi, lo, _) => extSeams (viewOf S M Y χ H (H.headD ∅) hi) H.keys0 lo
    | none => 0

/-- The number of rows of the trees that are built again at the call. -/
noncomputable def Call.rows (S M Y : ℕ) (χ : Fin Q → ℕ) : Call → ℕ
  | .loc H f => match evOf H with
    | some (P, c) => locRows (viewOf S M Y χ H P f) c H.keys0
    | none => 0
  | .ext _ _ _ => 0

/-- The result that the procedure `Event` gets from the call. -/
noncomputable def Call.result (o : Ops Q) (χ : Fin Q → ℕ) : Call → Option (ℕ × ℕ)
  | .loc H f => o.loc χ H f
  | .ext H f f' => o.ext χ H f f'

/-! ## The facts about a call that meets the hypotheses -/

/-- "The keys of all points that have been in the block since the build": at most one new key for each local event. -/
theorem card_newKeys : ∀ H : Hist, H.IsChain (fun P' P => Event P P') → #(H.keys \ H.keys0) ≤ H.length - 1 := by
  classical
  intro H; induction H with
  | nil => intro _; simp [Hist.keys]
  | cons A r ih =>
    intro hc
    rcases r with _ | ⟨B, r⟩
    · simp [Hist.keys, Hist.keys0, Hist.base]
    · obtain ⟨⟨c, hc1⟩, hc2⟩ := List.isChain_cons_cons.1 hc
      have hs : Hist.keys (A :: B :: r) \ Hist.keys0 (A :: B :: r) ⊆ insert c.2 (Hist.keys (B :: r) \ Hist.keys0 (B :: r)) := by
        intro k hk
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hk
        obtain ⟨P, hP, hk'⟩ := mem_biUnion.1 h1
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hk'
        have h2' : d.2 ∉ Hist.keys0 (B :: r) := h2
        have old : ∀ P' ∈ B :: r, d ∈ P' → d.2 ∈ insert c.2 (Hist.keys (B :: r) \ Hist.keys0 (B :: r)) := fun P' hP' hd' =>
          mem_insert_of_mem (mem_sdiff.2 ⟨mem_keys hP' hd', h2'⟩)
        rcases List.mem_cons.1 (List.mem_toFinset.1 hP) with rfl | hP
        · rcases hc1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · rcases mem_insert.1 hd with rfl | hd
            · exact mem_insert_self _ _
            · exact old B (by simp) hd
          · exact old B (by simp) (mem_of_mem_erase hd)
        · exact old P hP hd
      have := (card_le_card hs).trans (card_insert_le _ _)
      have := ih hc2
      simp only [List.length_cons] at this ⊢; omega

variable {χ : Fin Q → ℕ}

/-- A local event has a lower state and a point, and they are as `thm:block` needs them. -/
theorem loc_facts (hS : 1 ≤ S) (hSM : S ≤ M) (hY : 1 ≤ Y) {H : Hist} {f : ℕ → ℕ} (h : (Call.loc H f).Good S M Y χ) :
    ∃ P c, evOf H = some (P, c) ∧ IsPair (viewOf S M Y χ H P f) c ∧ #(P \ Hist.base H) ≤ S ∧ #(insert c P \ Hist.base H) ≤ S ∧
      (textOps S M Y Q).loc χ H f = localI ((viewOf S M Y χ H P f).add c) (viewOf S M Y χ H P f) c.2 := by
  classical
  obtain ⟨hH, hf, P', P, r, rfl⟩ := h
  have hP' : P' ∈ P' :: P :: r := by simp
  have hP : P ∈ P' :: P :: r := by simp
  obtain ⟨n1, n2⟩ := hH.near
  obtain ⟨c, hc⟩ := (List.isChain_cons_cons.1 hH.ev).1
  rcases hc with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · have hd : (insert c P \ P).Nonempty := ⟨c, by simp [hc]⟩
    have hch : hd.choose = c := by have := hd.choose_spec; simp only [mem_sdiff, mem_insert] at this; tauto
    exact ⟨P, c, by simp only [evOf]; rw [dite_eq_left hd, hch], hH.pair hS hSM hY hP hc hP' hf, n2, n1,
      by simp only [textOps]; rw [dite_eq_left hd, hch]⟩
  · have hd0 : ¬ (P.erase c \ P).Nonempty := by
      rw [sdiff_eq_empty_iff_subset.2 (erase_subset _ _)]; simp
    have hd : (P \ P.erase c).Nonempty := ⟨c, by simp [hc]⟩
    have hch : hd.choose = c := by have := hd.choose_spec; simp only [mem_sdiff, mem_erase] at this; tauto
    have hi : insert c (P.erase c) = P := insert_erase hc
    exact ⟨P.erase c, c, by simp only [evOf]; rw [dite_eq_right hd0, dite_eq_left hd, hch], hH.pair hS hSM hY hP' (notMem_erase c P) (by rw [hi]; exact hP) hf,
      n1, by rw [hi]; exact n2, by simp only [textOps]; rw [dite_eq_right hd0, dite_eq_left hd, hch]⟩

/-- An external event: the view in the higher state, and the interval. -/
theorem ext_facts (hS : 1 ≤ S) (hSM : S ≤ M) (hY : 1 ≤ Y) {H : Hist} {f f' : ℕ → ℕ} (h : (Call.ext H f f').Good S M Y χ) {hi lo : ℕ → ℕ} {x : ℕ × ℕ}
    (e : extOf Y f f' = some (hi, lo, x)) :
    IsView (viewOf S M Y χ H (H.headD ∅) hi) ∧ ∀ y ≤ Y, hi y = lo y + if x.1 ≤ y ∧ y ≤ x.2 then 1 else 0 := by
  classical
  obtain ⟨hH, hf, hf', -⟩ := h
  have hP : H.headD ∅ ∈ H := by obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hH.ne; simp
  unfold extOf at e
  split_ifs at e with h1 h2 <;> simp only [Option.some.injEq, Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e
  · exact ⟨hH.view hS hSM hY hP hf', h1.choose_spec.2⟩
  · exact ⟨hH.view hS hSM hY hP hf, h2.choose_spec.2⟩

/-- **The counted procedures return what `Local` and `External` of the text return.** -/
theorem callA_val (hS : 1 ≤ S) (hSM : S ≤ M) (hY : 1 ≤ Y) {q : Call} (h : q.Good S M Y χ) : (callA S M Y χ q).val = q.result (textOps S M Y Q) χ := by
  classical
  cases q with
  | loc H f =>
    obtain ⟨P, c, e, hp, -, -, e'⟩ := loc_facts hS hSM hY h
    simp only [callA, Call.result]; rw [e, e']; exact localA_val hp
  | ext H f f' =>
    simp only [callA, Call.result, extOf, textOps]
    split_ifs
    · exact (externalA_spec _ _ _).1
    · exact (externalA_spec _ _ _).1
    · rfl

/-- **The counts of one local event**: `Õ(S + M/S)`. -/
theorem loc_counts (hS : 1 ≤ S) (hSM : S ≤ M) (hY : 1 ≤ Y) {H : Hist} {f : ℕ → ℕ} (h : (Call.loc H f).Good S M Y χ) :
    ((Call.loc H f).probes S M Y χ : ℝ) ≤ (3204 * S + 2) * (lgY Y + 2) + (4 * M * Q / S + M / (400 * S) + 2) * (lgY Y + 7) + 4 * lgY Y ∧
    ((Call.loc H f).seams S M Y χ : ℝ) ≤ 6408 * S + 4 + 8 * M * Q / S ∧
    ((Call.loc H f).rows S M Y χ : ℝ) ≤ 4 * S + 4 * Q * S * (Nat.log 2 M + 1) + 4 * M * Q / S := by
  obtain ⟨P, c, e, hp, h1, h2, -⟩ := loc_facts hS hSM hY h
  have hK := (card_newKeys H h.1.ev).trans (by have := h.1.age; omega : H.length - 1 ≤ S)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Call.probes, callA]; rw [e]; exact localA_count hp h1 h2
  · simp only [Call.seams]; rw [e]; exact locSeams_le hp h1 h2 _
  · simp only [Call.rows]; rw [e]; exact locRows_le hp.dn c hK

/-- **The counts of one external event**: `Õ(1)`. -/
theorem ext_counts (hS : 1 ≤ S) (hSM : S ≤ M) (hY : 1 ≤ Y) {H : Hist} {f f' : ℕ → ℕ} (h : (Call.ext H f f').Good S M Y χ) :
    (Call.ext H f f').probes S M Y χ ≤ 2 * lgY Y ∧ (Call.ext H f f').seams S M Y χ ≤ 16 + 24 * Q * (Nat.log 2 M + 1) ∧ (Call.ext H f f').rows S M Y χ = 0 := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [Call.probes, callA]
    rcases extOf Y f f' with _ | ⟨hi, lo, x⟩
    · exact Nat.zero_le _
    · exact (externalA_spec _ _ _).2
  · simp only [Call.seams]
    rcases e : extOf Y f f' with _ | ⟨hi, lo, x⟩
    · exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := ext_facts hS hSM hY h e
      exact extSeams_le h1 _ h2

end RangeLIS.PaperText.Cube
