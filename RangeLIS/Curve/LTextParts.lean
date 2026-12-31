import RangeLIS.Curve.LTextTree
import RangeLIS.Curve.STreeGood

/-!
# The text word for word, §9: the procedure *Screen* in the proof of lem:compress

**Paper:** `lem:compress`.

"The new screen tests whole parts of the list first."  "Build a balanced binary tree over the list", for each depth "give the hulls of the nodes to the old screen, in one call"; a node with a number gives it to all its boxes, a flagged node goes on with its two children; the boxes without a number at the last depth are given to the old screen once more, in one call.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

variable {r₀ r₁ c₀ c₁ : ℤ} {κ φ ρ n e : ℕ} {W : Box → ℤ → Prop} {test : List Box → Steps (List (Option ℤ))}

/-- The last call: the boxes without a number. -/
def lastCallT (test : List Box → Steps (List (Option ℤ))) (A : List (Pack × Option ℤ)) : Steps (List (Pack × Option ℤ)) := do
  let P ← filterL (fun x => x.2.isNone) A
  let B ← mapL (fun x => x.1.1) P
  let T ← test B
  fillT A T

/-- **The new screen**, with `e + 1` depths. -/
def partsT (test : List Box → Steps (List (Option ℤ))) (e : ℕ) (L : List Box) : Steps (List (Option ℤ)) := do
  let K ← mapL (fun b => ((b, 1) : Pack)) L
  let m ← lenL K
  if m = 0 then return []
  else
    let A ← batchT (depthT ⟨fun _ => return [], test⟩) (fun _ => appendL) (e + 1) [⟨K, m⟩]
    let F ← lastCallT test (A.headD [])
    mapL Prod.snd F

theorem last_on (hQ : FlagsOn n test (full r₀ r₁ c₀ c₁) W κ φ ρ) {A : List (Pack × Option ℤ)} (hn : A.length ≤ n) (mem : ∀ x ∈ A, x.1.1.In (full r₀ r₁ c₀ c₁)) (ord : A.Pairwise fun x y => Before x.1.1 y.1.1) (right : ∀ x ∈ A, ∀ c ∈ x.2, W x.1.1 c) :
    ((lastCallT test A).val.map Prod.fst = A.map Prod.fst ∧ ∀ x ∈ (lastCallT test A).val, ∀ c ∈ x.2, W x.1.1 c) ∧ (lastCallT test A).val.countP (fun x => x.2.isNone) ≤ φ ∧ (lastCallT test A).cost ≤ 3 * (A.length + 1) + (κ * (bare A + 1) + ρ) := by
  obtain ⟨B, hB⟩ : ∃ B, B = (A.filter fun x => x.2.isNone).map fun x => x.1.1 := ⟨_, rfl⟩
  have bl : B.length = bare A := by rw [hB, List.length_map, bare, List.countP_eq_length_filter]
  have ba : bare A ≤ A.length := List.countP_le_length
  have fl : (A.filter fun x => x.2.isNone).length = B.length := by rw [hB, List.length_map]
  obtain ⟨t1, t2, t3⟩ := hQ B (fun x hx => by rw [hB] at hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact mem y (List.mem_of_mem_filter hy))
    (by rw [hB]; exact List.pairwise_map.2 (ord.sublist List.filter_sublist)) (by omega)
  have fs := fill_spec (G := fun b o => ∀ c ∈ o, W b c) A
  rw [← hB] at fs
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := fs _ t1
  simp only [lastCallT, val_bind, cost_bind, val_filterL, val_mapL, ← hB, cost_filterL, cost_mapL, fl]
  refine ⟨⟨f1, fun x hx => ?_⟩, f3.trans t2, ?_⟩
  · rcases f2 x hx with ⟨h1, -⟩ | h1
    · exact right x h1
    · exact h1
  · rw [bl] at t3 ⊢
    omega

/-- **The new screen is right**, and it costs `thinκ e` for each box and `thinρ e κ φ ρ` once. -/
theorem parts_on (hW : Thins W) (hQ : FlagsOn n test (full r₀ r₁ c₀ c₁) W κ φ ρ) (he : n ≤ 2 ^ e) : FlagsOn n (partsT test e) (full r₀ r₁ c₀ c₁) W (thinκ e) φ (thinρ e κ φ ρ) := by
  intro L hL o hn
  have ek : thinκ e * (L.length + 1) = (e + 1) * (2 * (L.length + 1)) + (e + 1) * (e + 1) * (L.length + 1) + 20 * (L.length + 1) := by unfold thinκ; ring
  simp only [partsT, val_bind, cost_bind, val_lenL, cost_lenL, val_mapL, cost_mapL, List.length_map]
  obtain ⟨K, hK⟩ : ∃ K, K = L.map (fun b => ((b, 1) : Pack)) := ⟨_, rfl⟩
  have kl : K.length = L.length := by rw [hK, List.length_map]
  have kf : K.map (fun x : Pack => x.1) = L := by rw [hK, List.map_map]; exact List.map_id _
  have km : ∀ x ∈ K, x.1.In (full r₀ r₁ c₀ c₁) := fun x hx => hL _ (by rw [← kf]; exact List.mem_map_of_mem hx)
  have ko : K.Pairwise fun x y : Pack => Before x.1 y.1 := List.pairwise_map.1 (by rw [kf]; exact o)
  rw [← hK, ← kl]
  by_cases h0 : K.length = 0
  · obtain rfl : K = [] := List.length_eq_zero_iff.1 h0
    obtain rfl : L = [] := by rw [← kf]; rfl
    simp only [List.length_nil, if_true, val_pure, cost_pure]
    refine ⟨List.Forall₂.nil, Nat.zero_le _, ?_⟩
    simp only [List.length_nil] at ek
    rw [ek]; omega
  · simp only [h0, if_false, val_bind, cost_bind, val_mapL, cost_mapL]
    have root : Depth (full r₀ r₁ c₀ c₁) K.length φ (e + 1) [⟨K, K.length⟩] := by
      refine ⟨fun t ht => ?_, fun t ht => ?_, List.pairwise_singleton _ _, by simp, by simp⟩
      · obtain rfl := List.mem_singleton.1 ht
        exact ⟨fun h => h0 (by dsimp only at h; rw [h]; rfl), rfl, ko, km⟩
      · obtain rfl := List.mem_singleton.1 ht
        have : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
        dsimp only; omega
    have kn : K.length ≤ n := by omega
    have step := fun d L h => depth_on (Q := ⟨fun _ => return [], test⟩) (d := d) (L := L) hW hQ kn h
    have a1 := batch_ok (turn := depthT ⟨fun _ => return [], test⟩) (glue := fun _ => appendL) (Ok := BunchOn W) (Inv := Depth (full r₀ r₁ c₀ c₁) K.length φ) (fun L h => by
        cases L with
        | nil => rfl
        | cons t L =>
          have h1 := h.short t List.mem_cons_self; have h2 := h.ok t List.mem_cons_self
          have h3 := h2.len
          have : t.items.length ≠ 0 := fun e => h2.some (List.length_eq_zero_iff.1 e)
          norm_num at h1; omega) (fun d L _ h => ⟨(step d L h).1, (step d L h).2.1⟩) (e + 1) _ root
    have a2 := (batch_cost (turn := depthT ⟨fun _ => return [], test⟩) (Inv := Depth (full r₀ r₁ c₀ c₁) K.length φ) (fun d L _ h => ⟨(step d L h).2.2.1, (step d L h).2.1⟩) (e + 1) _ root).2
    have a3 := batch_meas bare (fun a b => (List.countP_append (l₁ := a) (l₂ := b)).le) (turn := depthT ⟨fun _ => return [], test⟩) (Inv := Depth (full r₀ r₁ c₀ c₁) K.length φ) (fun d L _ h => ⟨(step d L h).2.2.2, (step d L h).2.1⟩) (e + 1) _ root
    generalize batchT (depthT ⟨fun _ => return [], test⟩) (fun _ => appendL) (e + 1) [⟨K, K.length⟩] = A at a1 a2 a3 ⊢
    obtain ⟨a, ha⟩ : ∃ a, A.val = [a] := by
      obtain ⟨a, u, -, h, ha⟩ := List.forall₂_cons_left_iff.1 a1
      exact ⟨a, by rw [ha, List.forall₂_nil_left_iff.1 h]⟩
    rw [ha] at a1 a3
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at a1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at a3
    simp only [ha, List.headD_cons]
    obtain ⟨b1, b2⟩ := a1
    dsimp only at b1
    have al : a.length = K.length := by rw [← List.length_map (f := Prod.fst), b1]
    have mk : ∀ x ∈ a, x.1 ∈ K := fun x hx => by have := List.mem_map_of_mem (f := Prod.fst) hx; rwa [b1] at this
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := last_on hQ (A := a) (by omega) (fun x hx => km _ (mk x hx)) (by
      rw [← b1] at ko
      exact (List.pairwise_map (f := Prod.fst) (R := fun x y : Pack => Before x.1 y.1)).1 ko) b2
    rw [b1] at f1
    generalize lastCallT test a = F at f1 f2 f3 f4 ⊢
    have fl : F.val.length = K.length := by rw [← List.length_map (f := Prod.fst), f1]
    refine ⟨?_, by rw [List.countP_map]; exact f3, ?_⟩
    · have : L = F.val.map fun x => x.1.1 := by rw [← kf, ← f1, List.map_map]; rfl
      rw [this]
      exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 f2))
    -- the price
    have m1 : κ * (bare a + 1) ≤ κ * ((e + 1) * φ + 1) := Nat.mul_le_mul le_rfl (by omega)
    have m2 : (e + 1) * (2 * K.length + 5 * (2 * φ + 1) + 2 + (κ * (2 * φ + 2) + ρ) + 3 * (2 * φ + 1) + 3) = (e + 1) * (2 * K.length) + (e + 1) * (κ * (2 * φ + 2) + ρ + 16 * φ + 13) := by ring
    have m3 : (e + 1) * (2 * (K.length + 1)) = (e + 1) * (2 * K.length) + (e + 1) * 2 := by ring
    have m4 : (e + 1) * (e + 1) * (K.length + 1) = (e + 1) * (e + 1) * K.length + (e + 1) * (e + 1) := by ring
    rw [m2] at a2
    rw [kl.symm] at ek
    rw [ek, m3, m4, thinρ]
    rw [al] at f4
    rw [fl]
    omega

end RangeLIS.Curve.Text
