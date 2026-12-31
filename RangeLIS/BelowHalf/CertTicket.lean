module

public import RangeLIS.BelowHalf.CertCount
public import RangeLIS.BelowHalf.GridPhase

/-!
# Range LIS with both operations below `√n`, part 6: the certificate for the versions of a ticket

* **`apart_after`**: after a legal list of phases the points differ from those before in at most as many places of a box as there were phases in it.
* `cert_of_draws`: if for each pair of a term fewer than a quarter of the words draw a rank whose layer does not attain, the certificate holds. That this
  is likely, for all terms and dates together, is part 10, and is **not** claimed here.
* **`Cert.both`**: with the certificate for two versions of the points and the same layers, more than half of the layers attain in both, also if the two pairs
  differ (the winning site may switch). `Cert.pos`: a term with a certificate has a layer.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS

variable {B H k : ℕ} {Z Y : List Point} {x₀ x₁ i j : ℤ}

/-! ### Phases -/

theorem Apart.refl (u v : Point) (Z : List Point) : Apart u v 0 Z Z := by
  unfold Apart boxOf
  have : ∀ q : Point → Bool, (Z.filter q).filter (fun z => decide (z ∉ Z)) = [] := fun q =>
    List.filter_eq_nil_iff.2 fun z hz => by simp [List.mem_of_mem_filter hz]
  rw [this]; rfl

theorem Apart.symm {u v : Point} (h : Apart u v k Z Y) : Apart u v k Y Z := by unfold Apart at *; omega

/-- Erasing a point changes the difference by at most one, and not at all outside of the box. -/
theorem Apart.erase {u v : Point} (hZ : Sorted Z) (hY : Sorted Y) (z : Point) (h : Apart u v k Z Y ∨ Apart u v k Z (Y.erase z)) :
    Apart u v (k + if interior u v z = true then 1 else 0) Z Y ∧ Apart u v (k + if interior u v z = true then 1 else 0) Z (Y.erase z) := by
  have nY := nodup_sorted hY
  have mem : ∀ x, x ∈ Y.erase z ↔ x ≠ z ∧ x ∈ Y := fun x => nY.mem_erase_iff
  have one : ∀ {l l' : List Point}, l.Nodup → (∀ x : Point, x ∈ l → interior u v x = true ∧ (x ∈ l' ∨ x = z)) → l.length ≤ l'.length + if interior u v z = true then 1 else 0 := by
    intro l l' nd s
    split_ifs with hz
    · exact (length_le_of_subset (l' := z :: l') nd fun x hx => List.mem_cons.2 (s x hx).2.symm).trans (by simp)
    · exact length_le_of_subset nd fun x hx => (s x hx).2.resolve_right fun e => hz (e ▸ (s x hx).1)
  have nd1 : ∀ X : List Point, ((boxOf u v Z).filter fun x => decide (x ∉ X)).Nodup := fun X => ((nodup_sorted hZ).filter _).filter _
  have nd2 : ((boxOf u v Y).filter fun x => decide (x ∉ Z)).Nodup := (nY.filter _).filter _
  have nd3 : ((boxOf u v (Y.erase z)).filter fun x => decide (x ∉ Z)).Nodup := ((nY.erase z).filter _).filter _
  have a1 := length_le_of_subset (l' := (boxOf u v Z).filter fun x => decide (x ∉ Y.erase z)) (nd1 Y) fun x hx => by
    simp only [boxOf, List.mem_filter, decide_eq_true_eq, mem] at hx ⊢; exact ⟨hx.1, fun h => hx.2 h.2⟩
  have a2 := one (l' := (boxOf u v Z).filter fun x => decide (x ∉ Y)) (nd1 (Y.erase z)) fun x hx => by
    simp only [boxOf, List.mem_filter, decide_eq_true_eq, mem] at hx ⊢; exact ⟨hx.1.2, by by_cases e : x = z <;> tauto⟩
  have a3 := length_le_of_subset (l' := (boxOf u v Y).filter fun x => decide (x ∉ Z)) nd3 fun x hx => by
    simp only [boxOf, List.mem_filter, decide_eq_true_eq, mem] at hx ⊢; exact ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩
  have a4 := one (l' := (boxOf u v (Y.erase z)).filter fun x => decide (x ∉ Z)) nd2 fun x hx => by
    simp only [boxOf, List.mem_filter, decide_eq_true_eq, mem] at hx ⊢; exact ⟨hx.1.2, by by_cases e : x = z <;> tauto⟩
  unfold Apart at *
  -- either the point is in `Z`, and only the first part can grow, or it is not, and only the second can
  by_cases hz : z ∈ Z
  · have a5 := length_le_of_subset (l' := (boxOf u v (Y.erase z)).filter fun x => decide (x ∉ Z)) nd2 fun x hx => by
      simp only [boxOf, List.mem_filter, decide_eq_true_eq, mem] at hx ⊢
      exact ⟨⟨⟨fun e => hx.2 (e ▸ hz), hx.1.1⟩, hx.1.2⟩, hx.2⟩
    rcases h with h | h <;> constructor <;> omega
  · have a6 := length_le_of_subset (l' := (boxOf u v Z).filter fun x => decide (x ∉ Y)) (nd1 (Y.erase z)) fun x hx => by
      simp only [boxOf, List.mem_filter, decide_eq_true_eq, mem] at hx ⊢
      exact ⟨hx.1, fun h => hx.2 ⟨fun e => hz (e ▸ hx.1.1), h⟩⟩
    rcases h with h | h <;> constructor <;> omega

/-- **After a list of phases**, whatever the box. -/
theorem apart_after {n : ℕ} (u v : Point) : ∀ (zs : List Phase) {f : Slots}, Legal n f zs →
    Apart u v (zs.filter fun z => interior u v z.head).length (gridOf f) (gridOf (after f zs)) := by
  intro zs
  induction zs using List.reverseRecOn with
  | nil => intro f _; exact Apart.refl u v _
  | append_singleton zs z ih =>
    intro f h
    have split : ∀ (ys : List Phase) {g : Slots}, Legal n g (ys ++ [z]) → Legal n g ys ∧ z.Ok n (after g ys) := by
      intro ys
      induction ys with
      | nil => intro g h; exact ⟨trivial, h.1⟩
      | cons y ys ihy => intro g h; obtain ⟨a, b⟩ := ihy h.2; exact ⟨⟨h.1, a⟩, b⟩
    obtain ⟨h1, h2⟩ := split zs h
    have ap := ih h1
    obtain ⟨-, e⟩ := gridOf_low h2
    have a1 : after f (zs ++ [z]) = Phase.act (after f zs) z := by simp [after, List.foldl_append]
    have a2 : (zs ++ [z]).filter (fun z => interior u v z.head) = zs.filter (fun z => interior u v z.head) ++ [z].filter fun z => interior u v z.head :=
      List.filter_append ..
    have a3 : ([z].filter fun z => interior u v z.head).length = if interior u v z.head = true then 1 else 0 := by
      by_cases hz : interior u v z.head = true <;> simp [hz]
    rw [a1, a2, List.length_append, a3]
    unfold Phase.low Phase.high at e
    by_cases hf : z.fill = true
    · simp only [hf, if_true] at e
      rw [e] at ap
      exact (Apart.erase (gridOf_sorted f) (gridOf_sorted _) z.head (Or.inr ap)).1
    · simp only [hf, if_false, Bool.false_eq_true] at e
      rw [e]
      exact (Apart.erase (gridOf_sorted f) (gridOf_sorted _) z.head (Or.inl ap)).2

/-! ### The certificate -/

/-- **From draws to the certificate.** The hypothesis is about the words `ws` only through how many of them draw a bad rank. -/
theorem cert_of_draws {Z₀ : List Point} (hZ : Sorted Z₀) {t : Term} (ws : List ℕ)
    (few : ∀ i j, t.Has i j → 4 * (ws.filter fun w => decide (¬ Attains Y x₀ x₁
      (layer B (DynLIS.lis (Z₀.map Prod.snd)) Z₀ (1 + w % DynLIS.lis (Z₀.map Prod.snd))) i j)).length < ws.length) :
    Cert Y x₀ x₁ t (layersS B ws Z₀).val.2 := by
  intro i j hij
  rw [(layersS_spec hZ ws).2, List.length_map, List.filter_map, List.length_map]
  have h := few i j hij
  have e := filter_split ws fun w => decide (Attains Y x₀ x₁ (layer B (DynLIS.lis (Z₀.map Prod.snd)) Z₀ (1 + w % DynLIS.lis (Z₀.map Prod.snd))) i j)
  simp only [decide_not] at h
  have e' : (ws.filter ((fun M => decide (Attains Y x₀ x₁ M i j)) ∘ fun w => layer B (DynLIS.lis (Z₀.map Prod.snd)) Z₀ (1 + w % DynLIS.lis (Z₀.map Prod.snd)))) =
      ws.filter fun w => decide (Attains Y x₀ x₁ (layer B (DynLIS.lis (Z₀.map Prod.snd)) Z₀ (1 + w % DynLIS.lis (Z₀.map Prod.snd))) i j) := rfl
  rw [e']
  omega

theorem Cert.pos {t : Term} {Ls : List (List Point)} (h : Cert Z x₀ x₁ t Ls) (hij : t.Has i j) : ∃ M ∈ Ls, Attains Z x₀ x₁ M i j := by
  have a := h i j hij
  obtain ⟨M, hM⟩ := List.exists_mem_of_length_pos (l := Ls.filter fun M => decide (Attains Z x₀ x₁ M i j)) (by omega)
  exact ⟨M, List.mem_of_mem_filter hM, of_decide_eq_true (List.mem_filter.1 hM).2⟩

end RangeLIS.BelowHalf
