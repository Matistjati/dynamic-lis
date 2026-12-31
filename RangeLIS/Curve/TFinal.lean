import RangeLIS.Curve.TMain
import RangeLIS.Curve.TStatements

/-!
# T5, (12): proof of `LostGood`

**Paper:** `lem:dates`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open DynLIS.CubeOuter (Price lg)

variable {G : History} {w κ φ n : ℕ} {P : Term → ℕ} {Q : Services} {u t : ℕ}

theorem sum_split {α : Type} (p : α → Bool) (f : α → ℕ) (L : List α) : (L.map f).sum = ((L.filter p).map f).sum + ((L.filter fun a => !p a).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : p a = true
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, if_true, Bool.not_true, Bool.false_eq_true, if_false]; omega
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.false_eq_true, if_false, Bool.not_false, if_true]; omega

theorem sum_mul_left' {α : Type} (c : ℕ) (f : α → ℕ) (L : List α) : (L.map fun a => c * f a).sum = c * (L.map f).sum := List.sum_map_mul_left L f c

/-- The numbers of boxes and the allowances of all jobs: at most two dates. -/
theorem jobs_sum (h : G.Good w) (hut : u ≤ t) (P : Term → ℕ) {J : List Touched} (hJ : Listed G u t (PartOf G u t) J) {L : List Box} (hL : ∀ b ∈ L, b.Proper) :
    (J.map fun q => (insides q.C.dom L).length).sum ≤ 2 * L.length ∧ (J.map fun q => P q.C).sum ≤ G.used P u t u + G.used P u t t := by
  have nd : ∀ p : Touched → Bool, ((J.filter p).map Touched.C).Nodup := fun p => by
    refine List.Nodup.of_map Term.name ?_
    rw [List.map_map]; exact hJ.once.sublist (List.filter_sublist.map _)
  have m1 : ∀ C ∈ (J.filter fun q => q.back).map Touched.C, ∃ g ∈ G.V u, C ∈ g.terms ∧ 0 < G.count C.dom u t := by
    intro C hC
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hC
    rw [List.mem_filter] at hq
    obtain ⟨h1, h2, s, hs, h3, h4⟩ := hJ.mem q hq.1
    refine ⟨q.g, ?_, h2, G.count_pos.2 ⟨s, hs, h4⟩⟩
    rcases h1.kind with a | a
    · exact h.since h3 a.2.2.le (Finset.mem_Ico.1 hs).1
    · rw [a.1] at hq; exact absurd hq.2 (by simp)
  have m2 : ∀ C ∈ (J.filter fun q => !q.back).map Touched.C, ∃ g ∈ G.V t, C ∈ g.terms ∧ 0 < G.count C.dom u t := by
    intro C hC
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hC
    rw [List.mem_filter] at hq
    obtain ⟨h1, h2, s, hs, h3, h4⟩ := hJ.mem q hq.1
    refine ⟨q.g, ?_, h2, G.count_pos.2 ⟨s, hs, h4⟩⟩
    rcases h1.kind with a | a
    · rw [a.1] at hq; exact absurd hq.2 (by simp)
    · exact a.2.1
  have toT : ∀ {s : ℕ} {C : Term}, (∃ g ∈ G.V s, C ∈ g.terms ∧ 0 < G.count C.dom u t) → C ∈ G.terms s := fun ⟨g, h1, h2, _⟩ => List.mem_flatMap.2 ⟨g, h1, h2⟩
  constructor
  · rw [sum_split (fun q => q.back)]
    have a1 := inside_le h u hL (nd fun q => q.back) fun C hC => toT (m1 C hC)
    have a2 := inside_le h t hL (nd fun q => !q.back) fun C hC => toT (m2 C hC)
    rw [List.map_map] at a1 a2
    simp only [Function.comp_def] at a1 a2
    omega
  · rw [sum_split (fun q => q.back)]
    have a1 := used_le P (nd fun q => q.back) m1
    have a2 := used_le P (nd fun q => !q.back) m2
    rw [List.map_map] at a1 a2
    exact Nat.add_le_add a1 a2

/-- The events of the full lives. -/
theorem fulls_sum (h : G.Good w) {F : List Record} (h1 : ∀ a ∈ F, a.1 ∈ G.lives u t) (h2 : (F.map Prod.fst).Nodup) :
    (F.map fun a => G.count a.1.dom (a.1.first u) (G.last a.1 t)).sum ≤ (t - u) * G.levels := by
  classical
  refine le_trans ?_ h.lives_events.2
  have : (F.map fun a => G.count a.1.dom (a.1.first u) (G.last a.1 t)).sum = ∑ g ∈ (F.map Prod.fst).toFinset, G.count g.dom (g.first u) (G.last g t) := by
    rw [List.sum_toFinset _ h2, List.map_map]; rfl
  rw [this]
  refine Finset.sum_le_sum_of_subset fun g hg => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
  exact h1 a ha

/-- All summands on the tree: the change in the retired regions, the flags, the price of the two loops. -/
theorem loops (h : G.Good w) (hQ : Q.Good G n κ φ P) (hut : u ≤ t) {T₀ : Tree} {H : ℕ} (h₀ : T₀.Good) (hH : T₀.height ≤ H) (hT : State T₀ (fun _ _ => 0) 0 T₀) (hn : T₀.leaves.length ≤ n) {F : List Record} {J : List Touched}
    (hF : (∀ a ∈ F, a.1 ∈ G.lives u t ∧ u ≤ a.1.birth ∧ a.1 ∉ G.V t) ∧ (∀ g ∈ G.lives u t, u ≤ g.birth → g ∉ G.V t → ∃ a ∈ F, a.1 = g) ∧ (F.map Prod.fst).Nodup)
    (hJ : Listed G u t (PartOf G u t) J) :
    let r₁ := foldT (fun T (a : Record) => addFullT a.1.dom (Q.index a.1) T) T₀ F
    let r₂ := foldT (touchT Q u t) r₁.val J
    (∀ p ∈ r₂.val.ent 0, G.d ≤ p.1.r₁ → p.1.c₂ ≤ G.e → Sure (G.lost u t) p.1 p.2) ∧ r₂.val.leaves = T₀.leaves ∧ flags (r₂.val.ent 0) ≤ (6 + (4 + φ) * w) * ((t - u) * G.levels) ∧
      r₁.cost ≤ 13 * (κ + 1) * H * ((t - u) * G.levels) + F.length + 1 ∧
      r₂.cost ≤ (κ + 1) * H * (10 * T₀.leaves.length + (G.used P u t u + G.used P u t t) + 20 * ((t - u) * G.levels * w)) + J.length + 1 := by
  intro r₁ r₂
  set cF : Record → ℕ := fun a => G.count a.1.dom (a.1.first u) (G.last a.1 t) with hcF
  set cJ : Touched → ℕ := fun q => G.count q.C.dom (q.g.first u) (G.last q.g t) with hcJ
  have s1 := foldT_spec (fun T (a : Record) => addFullT a.1.dom (Q.index a.1) T)
    (fun D T => State T₀ (fun x j => (D.map fun a => cropped a.1.dom (gained G u t a.1) x j).sum) (D.map fun a => 6 * cF a).sum T) (fun a => 13 * (κ + 1) * H * cF a) F
    (fun D a T ha hs => by
      obtain ⟨h1, h2, h3⟩ := hF.1 a ha
      obtain ⟨k1, _, k3⟩ := full_step h hQ h₀ hH hs h1 h2 h3
      refine ⟨?_, k3⟩
      simpa [List.map_append, List.sum_append] using k1) T₀ (by simpa using hT)
  have s2 := foldT_spec (touchT Q u t)
    (fun D T => State T₀ (fun x j => (F.map fun a => cropped a.1.dom (gained G u t a.1) x j).sum + (D.map fun q => cropped q.C.dom (gained G u t q.g) x j).sum)
      ((F.map fun a => 6 * cF a).sum + (D.map fun q => (4 + φ) * cJ q).sum) T) (fun q => (κ + 1) * H * (5 * (insides q.C.dom T₀.leaves).length + P q.C + 20 * cJ q)) J
    (fun D q T hq hs => by
      obtain ⟨h1, h2⟩ := hJ.mem q hq
      obtain ⟨k1, _, k3⟩ := part_step h hQ h₀ hH hs hn h1 h2
      refine ⟨?_, k3⟩
      simpa [List.map_append, List.sum_append, add_assoc] using k1) r₁.val (by simpa using s1.1)
  obtain ⟨⟨_, i2⟩, ⟨j1, j2⟩⟩ := And.intro s1 s2
  have fs : (F.map cF).sum ≤ (t - u) * G.levels := fulls_sum h (fun a ha => (hF.1 a ha).1) hF.2.2
  have js : (J.map cJ).sum ≤ (t - u) * G.levels * w := seen_sum h hJ
  obtain ⟨q1, q2⟩ := jobs_sum h hut P hJ (L := T₀.leaves) fun b hb => (h₀.leaves_mem b hb).1
  refine ⟨fun p hp h1 h2 c hc x j hb hxj => ?_, j1.leaves, j1.few.trans ?_, i2.trans ?_, j2.trans ?_⟩
  · rw [← j1.sure p hp c hc x j hb hxj]
    refine lost_eq h hut hF hJ ?_ hxj ?_
    · unfold Box.Has at hb; omega
    · unfold Box.Has at hb; omega
  · rw [sum_mul_left', sum_mul_left']
    have e1 : (6 + (4 + φ) * w) * ((t - u) * G.levels) = 6 * ((t - u) * G.levels) + (4 + φ) * ((t - u) * G.levels * w) := by ring
    rw [e1]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ fs) (Nat.mul_le_mul_left _ js)
  · rw [sum_mul_left']
    have := Nat.mul_le_mul_left (13 * (κ + 1) * H) fs
    omega
  · rw [sum_mul_left']
    have e2 : ∀ M : List Touched, (M.map fun q => 5 * (insides q.C.dom T₀.leaves).length + P q.C + 20 * cJ q).sum =
        5 * (M.map fun q => (insides q.C.dom T₀.leaves).length).sum + (M.map fun q => P q.C).sum + 20 * (M.map cJ).sum := by
      intro M
      induction M with
      | nil => simp
      | cons q M ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [e2]
    have := Nat.mul_le_mul_left ((κ + 1) * H) (show 5 * (J.map fun q => (insides q.C.dom T₀.leaves).length).sum + (J.map fun q => P q.C).sum + 20 * (J.map cJ).sum ≤
      10 * T₀.leaves.length + (G.used P u t u + G.used P u t t) + 20 * ((t - u) * G.levels * w) by omega)
    omega

/-! ### (12) -/

/-- `X ≤ S` items, at a price of at most `(κ + 1) z` each. -/
theorem item_le {c κ z X S : ℕ} (hz : 1 ≤ z) (h : X ≤ S) (hc : c = 1 ∨ c = z ∨ c = κ + 1 ∨ c = (κ + 1) * z) : c * X ≤ (κ + 1) * z * S := by
  refine Nat.mul_le_mul ?_ h
  have h1 : 1 * z ≤ (κ + 1) * z := Nat.mul_le_mul_right _ (by omega)
  have h2 : (κ + 1) * 1 ≤ (κ + 1) * z := Nat.mul_le_mul_left _ hz
  omega

/-- **T5**, (12): the answers, the flags and the price of `lostT`. -/
theorem lost_good : LostGood ⟨200, 1⟩ := by
  intro G w κ φ n P Q h hQ u t L hut hL hp hm hn r
  have hz := lg_one_le n
  have hKw : (t - u) * G.levels * (w + 1) = (t - u) * G.levels * w + (t - u) * G.levels := by ring
  have hU : (⟨200, 1⟩ : Price).unit n κ = 200 * ((κ + 1) * lg n) := by unfold Price.unit; ring
  by_cases h0 : L = []
  · subst h0
    have hr : r = ⟨[], 1⟩ := rfl
    rw [hr]
    refine ⟨.nil, Nat.zero_le _, ?_⟩
    rw [hU]
    have := item_le (c := 1) (κ := κ) (X := 1) (S := ([] : List Box).length + (t - u) * G.levels * (w + 1) + G.used P u t u + G.used P u t t + 1) hz (by omega) (Or.inl rfl)
    rw [Nat.mul_assoc]; show 1 ≤ _; omega
  · have hlen : L.length ≠ 0 := fun e => h0 (List.eq_nil_of_length_eq_zero e)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := buildT_spec L.length (lg n) L h0 le_rfl (le_two_pow_lg hm) hL fun b hb => (hp b hb).1
    obtain ⟨f1, f2, f3, f4, f5⟩ := fullsT_spec h hQ (u := u) (t := t) (n := n) (by omega)
    obtain ⟨j1, j2, j3⟩ := touchesT_spec h hQ (u := u) (t := t) (n := n) (by omega)
    have hlog := logT_cost h hQ u t
    have hs : State (buildT L.length L).val (fun _ _ => 0) 0 (buildT L.length L).val := by
      refine ⟨rfl, fun p hp => ?_, ?_⟩
      · rw [b4] at hp
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 hp
        intro c hc x j _ _
        rw [Option.mem_def, Option.some.injEq] at hc; exact hc
      · rw [b4, flags, List.countP_map]; exact le_of_eq (List.countP_eq_zero.2 fun b _ => by simp)
    obtain ⟨l1, l2, l3, l4, l5⟩ := loops h hQ hut b1 b5 hs (by rw [b3]; exact hm) ⟨f1, f2, f3⟩ j1
    generalize hF : (fullsT u (logT Q u t).val) = F at *
    generalize hJ : (touchesT Q G.y u (logT Q u t).val) = J at *
    generalize hT₁ : foldT (fun T (a : Record) => addFullT a.1.dom (Q.index a.1) T) (buildT L.length L).val F.val = T₁ at *
    generalize hT₂ : foldT (touchT Q u t) T₁.val J.val = T₂ at *
    have hv : r.val = (unrollT 0 T₂.val []).val := by
      show (lostT Q G.y u t L).val = _
      rw [← hT₂, ← hT₁, ← hJ, ← hF]; simp [lostT, hlen, fullsT]
    have hc : r.cost = L.length + 1 + (buildT L.length L).cost + (logT Q u t).cost + F.cost + J.cost + T₁.cost + T₂.cost + (unrollT 0 T₂.val []).cost := by
      show (lostT Q G.y u t L).cost = _
      rw [← hT₂, ← hT₁, ← hJ, ← hF]; simp [lostT, hlen, fullsT]; ring
    rw [b3] at l2 l5
    rw [hv, Tree.read_val, List.append_nil]
    refine ⟨?_, ?_, ?_⟩
    · have e : L = (T₂.val.ent 0).map Prod.fst := by rw [Tree.ent_fst, l2]
      have key : List.Forall₂ (Sure (G.lost u t)) ((T₂.val.ent 0).map Prod.fst) ((T₂.val.ent 0).map Prod.snd) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro p hp'
        have hb : p.1 ∈ L := by rw [e]; exact List.mem_map_of_mem hp'
        exact l1 p hp' (hp _ hb).2.1 (hp _ hb).2.2
      rwa [← e] at key
    · rw [List.countP_map]; exact l3
    · have hrc := Tree.read_cost 0 T₂.val []
      rw [l2] at hrc
      rw [hc, hU, Nat.mul_assoc]
      set K := (t - u) * G.levels with hK
      set W := K * (w + 1) with hW
      set V := G.used P u t u + G.used P u t t with hV
      set S := L.length + W + G.used P u t u + G.used P u t t + 1 with hS
      set A := (κ + 1) * lg n * S with hA
      have i1 : 1 * (L.length + 1) ≤ A := item_le hz (by omega) (Or.inl rfl)
      have i2 : lg n * L.length ≤ A := item_le hz (by omega) (Or.inr (Or.inl rfl))
      have i3 : (κ + 1) * (K + 1) ≤ A := item_le hz (by omega) (Or.inr (Or.inr (Or.inl rfl)))
      have i4 : lg n * (K + 1) ≤ A := item_le hz (by omega) (Or.inr (Or.inl rfl))
      have i5 : (κ + 1) * lg n * (W + 1) ≤ A := item_le hz (by omega) (Or.inr (Or.inr (Or.inr rfl)))
      have i6 : (κ + 1) * lg n * K ≤ A := item_le hz (by omega) (Or.inr (Or.inr (Or.inr rfl)))
      have i7 : 1 * (K + 1) ≤ A := item_le hz (by omega) (Or.inl rfl)
      have i8 : 1 * (K * w + 1) ≤ A := item_le hz (by omega) (Or.inl rfl)
      have i9 : (κ + 1) * lg n * (L.length + V + K * w) ≤ A := item_le hz (by omega) (Or.inr (Or.inr (Or.inr rfl)))
      have i10 : (κ + 1) * (L.length + V + K * w) ≤ A := item_le hz (by omega) (Or.inr (Or.inr (Or.inl rfl)))
      have i11 : (κ + 1) * K ≤ A := item_le hz (by omega) (Or.inr (Or.inr (Or.inl rfl)))
      have c1 : (buildT L.length L).cost ≤ 4 * (lg n * L.length) + 4 * L.length := b6.trans (le_of_eq (by ring))
      have c2 : (logT Q u t).cost ≤ 5 * ((κ + 1) * (K + 1)) := hlog.trans (le_of_eq (by ring))
      have c3 : F.cost ≤ 17 * (lg n * (K + 1)) := f5.trans (le_of_eq (by ring))
      have c4 : J.cost ≤ 20 * ((κ + 1) * lg n * (W + 1)) := j3.trans (by
        have : (κ + 20) * (lg n * (W + 1)) ≤ (20 * (κ + 1)) * (lg n * (W + 1)) := Nat.mul_le_mul_right _ (by omega)
        calc _ = (κ + 20) * (lg n * (W + 1)) := by ring
          _ ≤ _ := this
          _ = _ := by ring)
      have c5 : T₁.cost ≤ 13 * ((κ + 1) * lg n * K) + 13 * ((κ + 1) * K) + (K + 1) := l4.trans (by
        have : 13 * (κ + 1) * (lg n + 1) * K = 13 * ((κ + 1) * lg n * K) + 13 * ((κ + 1) * K) := by ring
        omega)
      have c6 : T₂.cost ≤ 20 * ((κ + 1) * lg n * (L.length + V + K * w)) + 20 * ((κ + 1) * (L.length + V + K * w)) + (K * w + 1) := l5.trans (by
        have a1 : (κ + 1) * (lg n + 1) * (10 * L.length + V + 20 * (K * w)) ≤ (κ + 1) * (lg n + 1) * (20 * (L.length + V + K * w)) := Nat.mul_le_mul_left _ (by omega)
        have a2 : (κ + 1) * (lg n + 1) * (20 * (L.length + V + K * w)) = 20 * ((κ + 1) * lg n * (L.length + V + K * w)) + 20 * ((κ + 1) * (L.length + V + K * w)) := by ring
        omega)
      omega

def lostGood : {P // LostGood P} := ⟨_, lost_good⟩

end RangeLIS.Curve
