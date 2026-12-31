import RangeLIS.Curve.ADefs

/-!
# T4: the tree of the regions, and its walks

**Paper:** `lem:regions`.

`Dyad.Fits b l h T`: `T` is a dyadic tree over the labels `l … h`, and `b i` is the region of the generation `i`.  Then the regions are `Parts l h`; `path_spec`, `exit_spec`: the walks find the generations that see a height, or have an exit, in the order of the partition.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs.Dyad

open Steps

def list : Dyad → List ℕ
  | leaf i => [i]
  | node i A B => i :: (A.list ++ B.list)

def Fits (b : ℕ → Box) : ℤ → ℤ → Dyad → Prop
  | l, h, leaf i => l ≤ h ∧ b i = tri l h
  | l, h, node i A B => l < h ∧ b i = cross l h ∧ Fits b l (half l h) A ∧ Fits b (half l h + 1) h B

variable {b b' : ℕ → Box}

theorem Fits.congr : ∀ {T : Dyad} {l h : ℤ}, Fits b l h T → (∀ i ∈ T.list, b i = b' i) → Fits b' l h T
  | leaf i, l, h, F, e => ⟨F.1, (e i (by simp [list])).symm.trans F.2⟩
  | node i A B, l, h, F, e => ⟨F.1, (e i (by simp [list])).symm.trans F.2.1, F.2.2.1.congr fun j hj => e j (by simp [list, hj]), F.2.2.2.congr fun j hj => e j (by simp [list, hj])⟩

theorem Fits.parts : ∀ {T : Dyad} {l h : ℤ}, Fits b l h T → RangeLIS.Curve.Parts l h (T.list.map b)
  | leaf i, l, h, F => by simp only [list, List.map_cons, List.map_nil, F.2]; exact .leaf F.1
  | node i A B, l, h, F => by simp only [list, List.map_cons, List.map_append, F.2.1]; exact .node F.1 F.2.2.1.parts F.2.2.2.parts

theorem Fits.le : ∀ {T : Dyad} {l h : ℤ}, Fits b l h T → l ≤ h
  | leaf _, _, _, F => F.1
  | node _ _ _, _, _, F => F.1.le

theorem list_spec : ∀ (T : Dyad) (L : List ℕ), (T.listT L).val = T.list ++ L ∧ (T.listT L).cost = T.list.length
  | leaf i, L => ⟨rfl, rfl⟩
  | node i A B, L => by
    obtain ⟨a, c⟩ := list_spec B L
    obtain ⟨a', c'⟩ := list_spec A (B.listT L).val
    simp only [listT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, a', c', c, list, List.length_cons, List.length_append]
    exact ⟨by rw [a]; simp, by omega⟩

/-- No generation of the tree sees a height outside. -/
theorem Fits.far {T : Dyad} {l h y : ℤ} (F : Fits b l h T) (hy : ¬ (l < y ∧ y ≤ h)) : T.list.filter (fun i => decide ((b i).Sees y)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro i hi c
  exact hy ((F.parts.mem (List.mem_map_of_mem hi)).2.sees (of_decide_eq_true c))

theorem path_spec {y : ℤ} : ∀ {T : Dyad} {l h : ℤ}, Fits b l h T → (pathT y T l h).val = T.list.filter (fun i => decide ((b i).Sees y)) ∧ (pathT y T l h).cost ≤ (pathT y T l h).val.length + 1
  | leaf i, l, h, F => by
    have e : (b i).Sees y ↔ (l < y ∧ y ≤ h) := by rw [F.2]; rfl
    simp only [pathT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, list]
    by_cases c : l < y ∧ y ≤ h
    · rw [ite_eq_left c, List.filter_cons_of_pos (by exact decide_eq_true (e.2 c))]; exact ⟨rfl, by simp⟩
    · rw [ite_eq_right c, List.filter_cons_of_neg (by simpa [e] using c)]; exact ⟨rfl, by simp⟩
  | node i A B, l, h, F => by
    have e : (b i).Sees y ↔ (l < y ∧ y ≤ h) := by rw [F.2.1]; rfl
    have hm := half_bounds F.1
    obtain ⟨a1, a2⟩ := path_spec (y := y) F.2.2.1
    obtain ⟨b1, b2⟩ := path_spec (y := y) F.2.2.2
    simp only [pathT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, list]
    by_cases c : l < y ∧ y ≤ h
    · rw [ite_eq_left c, ite_eq_left c, List.filter_cons_of_pos (by exact decide_eq_true (e.2 c)), List.filter_append]
      by_cases d : y ≤ half l h
      · rw [ite_eq_left d, ite_eq_left d, F.2.2.2.far (by omega), List.append_nil, ← a1]
        exact ⟨rfl, by rw [List.length_cons]; omega⟩
      · rw [ite_eq_right d, ite_eq_right d, F.2.2.1.far (by omega), List.nil_append, ← b1]
        exact ⟨rfl, by rw [List.length_cons]; omega⟩
    · rw [ite_eq_right c, ite_eq_right c, List.filter_cons_of_neg (by simpa [e] using c), List.filter_append, F.2.2.1.far (by omega), F.2.2.2.far (by omega)]
      exact ⟨rfl, by simp⟩

/-- The region of a generation with the exit `j`. -/
def Exits (z : Box) (j : ℤ) : Prop := z.c₁ ≤ j ∧ j ≤ z.c₂

instance (z : Box) (j : ℤ) : Decidable (Exits z j) := by unfold Exits; infer_instance

theorem Fits.farE {T : Dyad} {l h j : ℤ} (F : Fits b l h T) (hy : ¬ (l ≤ j ∧ j ≤ h)) : T.list.filter (fun i => decide (Exits (b i) j)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro i hi c
  have w := (F.parts.mem (List.mem_map_of_mem hi)).2
  have c' := of_decide_eq_true c
  unfold Exits at c'; unfold Box.Within tri at w; dsimp only at w
  omega

theorem exit_spec {j : ℤ} : ∀ {T : Dyad} {l h : ℤ}, Fits b l h T → l ≤ j → j ≤ h → (exitT j T l h).val = T.list.filter (fun i => decide (Exits (b i) j)) ∧
      (exitT j T l h).cost ≤ Nat.clog 2 (h - l + 1).toNat + 1 ∧ (exitT j T l h).val.length ≤ Nat.clog 2 (h - l + 1).toNat + 1
  | leaf i, l, h, F, h1, h2 => by
    have e : Exits (b i) j := by rw [F.2]; exact ⟨h1, h2⟩
    simp only [exitT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, list]
    rw [ite_eq_left ⟨h1, h2⟩, List.filter_cons_of_pos (by exact decide_eq_true e)]
    exact ⟨rfl, by omega, by simp⟩
  | node i A B, l, h, F, h1, h2 => by
    have hm := half_bounds F.1
    have ek := Nat.clog_of_two_le (b := 2) (n := (h - l + 1).toNat) (by norm_num) (by have := F.1; omega)
    have mA : Nat.clog 2 (half l h - l + 1).toNat ≤ Nat.clog 2 (((h - l + 1).toNat + 2 - 1) / 2) := Nat.clog_mono_right _ (by unfold half; omega)
    have mB : Nat.clog 2 (h - (half l h + 1) + 1).toNat ≤ Nat.clog 2 (((h - l + 1).toNat + 2 - 1) / 2) := Nat.clog_mono_right _ (by unfold half; omega)
    simp only [exitT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, list]
    by_cases d : j ≤ half l h
    · obtain ⟨a1, a2, a3⟩ := exit_spec F.2.2.1 h1 d
      have e : ¬ Exits (b i) j := by rw [F.2.1]; unfold Exits cross; dsimp only; omega
      rw [ite_eq_left d, ite_eq_left d, List.filter_cons_of_neg (by simpa using e), List.filter_append, F.2.2.2.farE (by omega), List.append_nil, ek]
      exact ⟨a1, by omega, by omega⟩
    · obtain ⟨a1, a2, a3⟩ := exit_spec F.2.2.2 (by omega : half l h + 1 ≤ j) h2
      have e : Exits (b i) j := by rw [F.2.1]; unfold Exits cross; dsimp only; omega
      rw [ite_eq_right d, ite_eq_right d, List.filter_cons_of_pos (by exact decide_eq_true e), List.filter_append, F.2.2.1.farE (by omega), List.nil_append, ek]
      exact ⟨by rw [a1], by omega, by rw [List.length_cons]; omega⟩

end RangeLIS.Curve.Ind.Logs.Dyad
