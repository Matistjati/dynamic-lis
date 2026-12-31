import RangeLIS.Curve.TFinal

/-!
# T5: the list of ordinary and high cells for S2

**Paper:** `lem:dates`, `thm:two-dates`.

"Use the following list of ordinary and high cells in S2 … For a generation alive throughout, list only its touched terms … For every region belonging to a generation at `u` which retires by `t`, list **the whole region as one ordinary term**.  Each such retirement uses at least one event of `(u, t]` on its span.  The list therefore has size `≲ k`.  No other region can change without a touched term."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open DynLIS.CubeOuter (Price lg)

variable {G : History} {w κ φ n : ℕ} {P : Term → ℕ} {Q : Services} {u t : ℕ}

/-- Active at both dates. -/
def Through (G : History) (u t : ℕ) (g : Gen) (b : Bool) : Prop := b = false ∧ g ∈ G.V u ∧ g ∈ G.V t

/-- "No other region can change without a touched term." -/
theorem unchanged (h : G.Good w) (hut : u ≤ t) {x j : ℤ} (hx : G.d ≤ x) (hxj : x ≤ j) (hj : j ≤ G.e) (h1 : ∀ g ∈ G.V u, g.dom.Owns x j → g ∈ G.V t)
    (h2 : ∀ g ∈ G.V u, g ∈ G.V t → ∀ C ∈ g.terms, C.dom.Owns x j → G.count C.dom u t = 0) : G.T t x j = G.T u x j := by
  obtain ⟨g, hg, ho⟩ := h.owner u hx hxj hj
  have ht := h1 g hg ho
  obtain ⟨C, hC, hCo⟩ := exists_of_countP_one ((h.cut u g hg).one x j ho)
  rw [decide_eq_true_eq] at hCo
  have h0 := h2 g hg ht C hC hCo
  rw [← sub_eq_zero, ← Finset.sum_Ico_sub (fun r => G.T r x j) hut]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [h.quiet r, sub_self]
  intro hq
  have := G.count_pos.2 ⟨r, hr, hCo.1.sees hq.1 hq.2⟩
  omega

theorem list_good : ListGood ⟨100, 1⟩ := by
  intro G w κ φ n P Q h hQ u t hut hn r
  have hz := lg_one_le n
  have hKw : (t - u) * G.levels * (w + 1) = (t - u) * G.levels * w + (t - u) * G.levels := by ring
  have hU : (⟨100, 1⟩ : Price).unit n κ = 100 * ((κ + 1) * lg n) := by unfold Price.unit; ring
  set E := (logT Q u t).val with hE
  have hlen : E.length ≤ (t - u) * G.levels := logT_length h hQ u t
  -- the terms
  have key := listed_of h hQ (u := u) (t := t) (n := n) (by omega) (p := fun a : Record => decide (a.1.birth ≤ u) && a.2.1.isNone) (b := fun _ => false) (K := Through G u t) (fun a ha => by
      obtain ⟨s, hs, h1, _, h3, _⟩ := (mem_logT hQ).1 ha
      have h4 := (stop_spec h hQ hs h1).1
      have h5 := Finset.mem_Ico.1 hs
      rw [Bool.and_eq_true, decide_eq_true_eq, h3, ← Option.not_isSome, Bool.not_eq_true', ← Bool.not_eq_true, h4, not_not]
      exact ⟨fun h6 => ⟨rfl, h.since h1 h6.1 h5.1, h6.2⟩, fun h6 => ⟨h.birth_le h6.2.1, h6.2.2⟩⟩)
    (fun g c c' h1 h2 => h1.1.trans h2.1.symm) (fun _ _ => rfl) (fun g c h1 _ _ _ => ⟨rfl, h1.2⟩)
  obtain ⟨k1, k2, k3⟩ := key
  -- the regions
  set R₀ := (E.filter fun a : Record => decide (a.1.birth ≤ u) && a.2.1.isSome).map fun a : Record => a.1 with hR₀
  have hR₀l : R₀.length ≤ (t - u) * G.levels := by rw [hR₀, List.length_map]; exact (List.length_filter_le _ _).trans hlen
  have mR : ∀ g, g ∈ R₀ ↔ g ∈ G.V u ∧ g ∉ G.V t := by
    intro g
    rw [hR₀, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨s, hs, h1, _, h3, _⟩ := (mem_logT hQ).1 ha.1
      rw [h3, (stop_spec h hQ hs h1).1] at ha
      exact ⟨h.since h1 ha.2.1 (Finset.mem_Ico.1 hs).1, ha.2.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨v, ⟨s, rfl, h3, h4⟩, h5, h6⟩ := h.ends_exists hut h1 h2
      have hs : s ∈ Finset.Ico u t := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      refine ⟨(g, (Q.stop g t).val, s + 1), List.mem_filter.2 ⟨(mem_logT hQ).2 ⟨s, hs, h3, ((h.turn s).keep h3).resolve_left h4, rfl, rfl⟩, ?_⟩, rfl⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.birth_le h1, (stop_spec h hQ hs h3).1.2 h2⟩
  obtain ⟨i1, i2, i3, i4, i5⟩ := uniqT_spec Gen.name R₀ (n := n) (by omega)
  generalize hJ₀ : bindT (fun a : Record => (do let Cs ← Q.hit a.1 (G.y a.2.2); mapL (fun C => (⟨a.1, C, false⟩ : Touched)) Cs : Steps (List Touched)))
    ((logT Q u t).val.filter fun a : Record => decide (a.1.birth ≤ u) && a.2.1.isNone) = J₀ at *
  generalize hJ : uniqT (fun j : Touched => j.C.name) J₀.val = J at *
  generalize hR : uniqT Gen.name R₀ = R at *
  have hv : r.val = (J.val, R.val) := by show (changedT Q G.y u t).val = _; rw [← hJ, ← hR, ← hJ₀, hR₀, hE]; simp [changedT]
  have hc : r.cost = (logT Q u t).cost + (E.length + 1) + J₀.cost + J.cost + (E.length + 1) + ((E.filter fun a : Record => decide (a.1.birth ≤ u) && a.2.1.isSome).length + 1) + R.cost := by
    show (changedT Q G.y u t).cost = _; rw [← hJ, ← hR, ← hJ₀, hR₀, hE]; simp [changedT]; ring
  have m1 : ∀ C, C ∈ J.val.map Touched.C ↔ ∃ g ∈ G.V u, g ∈ G.V t ∧ C ∈ g.terms ∧ 0 < G.count C.dom u t := by
    intro C
    rw [List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h1, h2, s, hs, _, h4⟩ := k1.mem q hq
      exact ⟨q.g, h1.2.1, h1.2.2, h2, G.count_pos.2 ⟨s, hs, h4⟩⟩
    · rintro ⟨g, h1, h2, h3, h4⟩
      obtain ⟨s, hs, h5⟩ := G.count_pos.1 h4
      have h6 := Finset.mem_Ico.1 hs
      obtain ⟨q, hq, _, h7⟩ := k1.all g false C ⟨rfl, h1, h2⟩ ⟨h3, s, hs, h.since h2 ((h.birth_le h1).trans h6.1) h6.2.le, h5⟩
      exact ⟨q, hq, h7⟩
  have m2 : ∀ g, g ∈ R.val ↔ g ∈ G.V u ∧ g ∉ G.V t := by
    intro g
    rw [← mR]
    refine ⟨i1 g, fun hg => ?_⟩
    obtain ⟨g', h1, h2⟩ := i2 g hg
    have := h.names u u _ ((mR g').1 (i1 _ h1)).1 _ ((mR g).1 hg).1 h2
    rwa [← this]
  rw [hv]
  refine ⟨m1, k1.once, m2, List.Nodup.of_map _ i3, ?_, ?_, ?_⟩
  · intro x j hx hxj hj h1 h2
    refine unchanged h hut hx hxj hj (fun g hg ho => ?_) fun g hg ht C hC ho => ?_
    · by_contra hn'
      exact h2 g ((m2 g).2 ⟨hg, hn'⟩) ho
    · by_contra hn'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ((m1 C).2 ⟨g, hg, ht, hC, Nat.pos_of_ne_zero hn'⟩)
      exact h1 q hq ho
  · simp only; omega
  · have hlog := logT_cost h hQ u t
    have hf : (E.filter fun a : Record => decide (a.1.birth ≤ u) && a.2.1.isSome).length ≤ E.length := List.length_filter_le _ _
    rw [hc, hU, Nat.mul_assoc]
    set K := (t - u) * G.levels with hK
    set W := K * (w + 1) with hW
    set A := (κ + 1) * lg n * (W + 1) with hA
    have a1 : (κ + 1) * (K + 1) ≤ A := item_le hz (by omega) (Or.inr (Or.inr (Or.inl rfl)))
    have a2 : lg n * (K + 1) ≤ A := item_le hz (by omega) (Or.inr (Or.inl rfl))
    have a3 : 1 * (K + 1) ≤ A := item_le hz (by omega) (Or.inl rfl)
    have c1 : (logT Q u t).cost ≤ 5 * ((κ + 1) * (K + 1)) := hlog.trans (le_of_eq (by ring))
    have c2 : J₀.cost + J.cost ≤ 19 * A := k3.trans (by
      have : (κ + 19) * (lg n * (W + 1)) ≤ (19 * (κ + 1)) * (lg n * (W + 1)) := Nat.mul_le_mul_right _ (by omega)
      calc _ = (κ + 19) * (lg n * (W + 1)) := by ring
        _ ≤ _ := this
        _ = _ := by rw [hA]; ring)
    have c3 : R.cost ≤ 16 * (lg n * (K + 1)) := by
      have : 16 * lg n * (R₀.length + 1) ≤ 16 * lg n * (K + 1) := Nat.mul_le_mul_left _ (by omega)
      calc _ ≤ _ := i5
        _ ≤ _ := this
        _ = _ := by ring
    omega

def listGood : {P // ListGood P} := ⟨_, list_good⟩

end RangeLIS.Curve
