import RangeLIS.Machine.RunFacts

/-!
# How long numbers and addresses are in a whole run

`PlayTo` is `Play` with the last heap and state (`play_iff`).
* `PlayTo.fine`: at the end, so at every moment, **all numbers are words and all addresses exist**.
* `PlayTo.size`: there are at most `|init| + |prog| + 2 n + |i| + 1 + 3 t₀ + Σ (3 time + 4)` pairs.
* `addresses`: if all times are at most `C n^m bits^C` (the bounds in the three statements are) and there are at most `n ^ a` operations, **an address has at
  most `K · bits n B` bits**, so it is `O(1)` words. `K` depends on the programs, `C`, `m` and `a`. `PlayTo.many`: but `s` operations make at least `3 s` pairs. `BelowHalfLIS` speaks of any number
  of operations; there a word RAM must use the pairs again that cannot be reached any more (`Reuse.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Final

open Word

/-- `Play`, with the heap and the state at the end. -/
def PlayTo (L : ℕ) (tape₀ tape : List ℕ) (init prog i : Tree) (A : List (Option ℤ)) (policy : List ℤ → Op) (t₀ S s : ℕ) (es : List Event)
    (H : Heap) (D : Word) : Prop :=
  init.Fits L ∧ prog.Fits L ∧ i.Fits L ∧
  let (h, c) := init.load #[]
  let (h, p) := prog.load h
  let (h, x) := (Tree.pair (listOf (A.map cell)) i).load h
  ∃ h' d, Runs ⟨L, tape₀⟩ S t₀ h c x h' d ∧ RunTo ⟨L, tape⟩ p policy S s h' d [] es H D

variable {L : ℕ} {tape₀ tape : List ℕ} {init prog i : Tree} {A : List (Option ℤ)} {policy : List ℤ → Op} {t₀ S s : ℕ} {es : List Event}

theorem play_iff : Play L tape₀ tape init prog i A policy t₀ S s es ↔ ∃ H D, PlayTo L tape₀ tape init prog i A policy t₀ S s es H D := by
  simp only [Play, PlayTo, run_iff]
  constructor
  · rintro ⟨a, b, c, h', d, r, H, D, r'⟩; exact ⟨H, D, a, b, c, h', d, r, r'⟩
  · rintro ⟨H, D, a, b, c, h', d, r, r'⟩; exact ⟨a, b, c, h', d, r, H, D, r'⟩

theorem list_size : ∀ A : List (Option ℤ), (listOf (A.map cell)).size ≤ 2 * A.length
  | [] => by simp [listOf, Tree.size]
  | a :: A => by
    have := list_size A
    cases a <;> simp [listOf, Tree.size, cell] <;> omega

theorem list_fits {B : ℕ} (hB : B < 2 ^ L) : ∀ A : List (Option ℤ), (∀ y, some y ∈ A → |y| ≤ B) → (listOf (A.map cell)).Fits L
  | [], _ => by simp [listOf, Tree.Fits]
  | a :: A, h => by
    have rest := list_fits hB A fun y m => h y (List.mem_cons_of_mem _ m)
    cases a with
    | none => exact ⟨by simp [cell, Tree.Fits], rest⟩
    | some y =>
      have := abs_le.1 (h y List.mem_cons_self)
      exact ⟨⟨show y.natAbs < 2 ^ L by omega, by simp [Tree.Fits]⟩, rest⟩

/-- An operation in range is made of words. -/
theorem op_fits {n B : ℕ} (hn : n < 2 ^ L) (hB : B < 2 ^ L) {o : Op} (h : o.Ok n B) : o.tree.Fits L := by
  have num : ∀ {z : ℤ}, z.natAbs < 2 ^ L → (Tree.num z).Fits L := fun a => a
  have nat : ∀ {k : ℕ}, k < 2 ^ L → (Tree.num (k : ℤ)).Fits L := fun a => num (by simpa using a)
  cases o with
  | assign x v =>
    cases v with
    | none =>
      have h : x < n := h
      exact ⟨num (by simp), nat (by omega), num (by simp)⟩
    | some v =>
      have h : x < n ∧ |v| ≤ B := h
      have := abs_le.1 h.2
      exact ⟨num (by simp), nat (by omega), num (by omega), num (by simp)⟩
  | query l r =>
    have h : l ≤ n ∧ r < n := h
    exact ⟨num (show 1 < 2 ^ L by omega), nat (by omega), nat (by omega)⟩

/-- **All numbers that are ever stored are words, and all addresses exist** (a pair is never changed, so the last heap has everything). -/
theorem PlayTo.fine {n B : ℕ} {H : Heap} {D : Word} (h : PlayTo L tape₀ tape init prog i A policy t₀ S s es H D) (hL : 2 ≤ L)
    (h₀ : ∀ y ∈ tape₀, y < 2 ^ L) (h₁ : ∀ y ∈ tape, y < 2 ^ L) (hn : n < 2 ^ L) (hB : B < 2 ^ L) (hA : ∀ y, some y ∈ A → |y| ≤ B)
    (hp : ∀ seen, (policy seen).Ok n B) : Fine L H [D] := by
  obtain ⟨a, b, c, h', d, r, r'⟩ := h
  have f0 : Fine L (#[] : Heap) [] := ⟨fun a q e => by simp at e, fun w hw => by simp at hw⟩
  have f1 := f0.load init a
  have f2 := f1.load prog b
  have f3 := f2.load (Tree.pair (listOf (A.map cell)) i) ⟨list_fits hB A hA, c⟩
  have f4 : Fine L h' [d] := r.fine ⟨hL, h₀⟩ ⟨f3.heap, fun w hw => f3.regs w (by simp at hw ⊢; tauto)⟩
  have f5 : Fine L h' [d, (prog.load (init.load #[]).1).2] := ⟨f4.heap, fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact f4.regs _ List.mem_cons_self
    · rw [List.mem_singleton.1 hw]; exact (f3.regs _ (by simp)).mono r.size.1⟩
  have f6 := RunTo.fine (M := ⟨L, tape⟩) ⟨hL, h₁⟩ (fun seen => op_fits hn hB (hp seen)) f5 r'
  exact ⟨f6.heap, fun w hw => f6.regs w (by simp at hw ⊢; exact .inl hw)⟩

/-- **All pairs that are ever made.** -/
theorem PlayTo.size {H : Heap} {D : Word} (h : PlayTo L tape₀ tape init prog i A policy t₀ S s es H D) :
    H.size ≤ init.size + prog.size + 2 * A.length + i.size + 1 + 3 * t₀ + (es.map fun e => 3 * e.time + 4).sum := by
  obtain ⟨-, -, -, h', d, r, r'⟩ := h
  have := r.size.2
  simp only [Array.size_push, load_size] at this
  have := r'.size.2
  have := list_size A
  simp only [Tree.size, List.size_toArray, List.length_nil] at *
  omega

/-- **And no fewer than three for each operation**: with any number of operations, as in `BelowHalfLIS`, addresses are longer than any word. -/
theorem PlayTo.many {H : Heap} {D : Word} (h : PlayTo L tape₀ tape init prog i A policy t₀ S s es H D) : 3 * s ≤ H.size := by
  obtain ⟨-, -, -, h', d, r, r'⟩ := h
  have two : ∀ o : Op, 2 ≤ o.tree.size := fun o => by
    cases o with
    | assign x v => simp [Op.tree, Tree.size]
    | query l r => simp [Op.tree, Tree.size]
  have key : ∀ {M : Machine} {p : Word} {s : ℕ} {h h' : Heap} {d d' : Word} {seen : List ℤ} {es : List Event},
      RunTo M p policy S s h d seen es h' d' → h.size + 3 * s ≤ h'.size := by
    intro M p s
    induction s with
    | zero => rintro h h' d d' seen es ⟨-, rfl, -⟩; simp
    | succ s ih =>
      rintro h H d D seen es ⟨t, h', v, d', z, es', r, -, -, rest⟩
      have a := ih rest
      have b := r.size.1
      have c := two (policy seen)
      rw [cons, Array.size_push, load_size] at b
      omega
  have := key r'
  omega

theorem lt_bits (n B : ℕ) : n + B + 1 < 2 ^ bits n B := by
  unfold bits; exact Nat.lt_log2_self

theorem PlayTo.length {H : Heap} {D : Word} (h : PlayTo L tape₀ tape init prog i A policy t₀ S s es H D) : es.length = s := by
  obtain ⟨-, -, -, h', d, r, r'⟩ := h
  exact ((run_iff s _ _ _ _).2 ⟨_, _, r'⟩).length

/-- Everything polynomial is at most a fixed power of `2 ^ bits`. -/
theorem poly_bits (c k C n B : ℕ) : c * n ^ k * bits n B ^ C ≤ 2 ^ ((c + k + C) * bits n B) := by
  have b1 : 1 ≤ bits n B := Nat.le_add_left _ _
  have h1 : c ≤ 2 ^ (c * bits n B) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ b1))
  have h2 : n ^ k ≤ 2 ^ (k * bits n B) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by have := lt_bits n B; omega) _
  have h3 : bits n B ^ C ≤ 2 ^ (C * bits n B) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  calc _ ≤ 2 ^ (c * bits n B) * 2 ^ (k * bits n B) * 2 ^ (C * bits n B) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = _ := by rw [← pow_add, ← pow_add]; ring_nf

/-- **Addresses are `O(1)` words after polynomially many operations.** -/
theorem addresses (init prog : Tree) (a C m : ℕ) : ∃ K : ℕ, ∀ (L n B : ℕ) (tape₀ tape : List ℕ) (i : Tree) (A : List (Option ℤ))
    (policy : List ℤ → Op) (t₀ S s : ℕ) (es : List Event) (H : Heap) (D : Word), PlayTo L tape₀ tape init prog i A policy t₀ S s es H D →
    1 ≤ n → A.length = n → i.size ≤ 1 → s ≤ n ^ a → t₀ ≤ C * n ^ m * bits n B ^ C → (∀ e ∈ es, e.time ≤ C * n ^ m * bits n B ^ C) →
    H.size ≤ 2 ^ (K * bits n B) := by
  refine ⟨(init.size + prog.size + 4 + 3 * C + (3 * C + 4)) + (a + m + 1) + C, fun L n B tape₀ tape i A policy t₀ S s es H D P hn hA hi hs h₀ h₁ => ?_⟩
  refine le_trans ?_ (poly_bits _ _ _ _ _)
  have b1 : 1 ≤ bits n B ^ C := Nat.one_le_pow _ _ (Nat.le_add_left _ _)
  have size := P.size
  have len := P.length
  have sum : (es.map fun e => 3 * e.time + 4).sum ≤ s * (3 * (C * n ^ m * bits n B ^ C) + 4) := by
    rw [← len, ← smul_eq_mul]
    refine (List.sum_le_length_nsmul _ _ fun x hx => ?_).trans (by rw [List.length_map])
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have := h₁ e he; omega
  set X := bits n B ^ C
  have pa : 1 ≤ n ^ a := Nat.one_le_pow _ _ hn
  have pm : 1 ≤ n ^ m := Nat.one_le_pow _ _ hn
  set Y := n ^ (a + m + 1) * X with hY
  have e1 : n ^ a * (n ^ m * X) ≤ Y := by
    have : Y = n ^ a * (n ^ m * X) * n := by rw [hY]; ring
    rw [this]; exact Nat.le_mul_of_pos_right _ hn
  have e2 : n ^ m * X ≤ Y := (Nat.le_mul_of_pos_left _ pa).trans e1
  have e3 : n ^ a ≤ Y := (Nat.le_mul_of_pos_right _ (Nat.mul_pos pm b1)).trans e1
  have e4 : 1 ≤ Y := pa.trans e3
  have e5 : n ≤ Y := by
    have : Y = n * (n ^ a * (n ^ m * X)) := by rw [hY]; ring
    rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos pa (Nat.mul_pos pm b1))
  have s1 : s * (3 * (C * n ^ m * X) + 4) ≤ (3 * C + 4) * Y := by
    calc _ ≤ n ^ a * (3 * (C * n ^ m * X) + 4) := Nat.mul_le_mul_right _ hs
      _ = 3 * C * (n ^ a * (n ^ m * X)) + 4 * n ^ a := by ring
      _ ≤ 3 * C * Y + 4 * Y := Nat.add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e3)
      _ = _ := by ring
  have s2 : 3 * t₀ ≤ 3 * C * Y := by
    calc _ ≤ 3 * (C * n ^ m * X) := Nat.mul_le_mul_left _ h₀
      _ = 3 * C * (n ^ m * X) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ e2
  have s3 : init.size + prog.size + 2 * n + 1 + 1 ≤ (init.size + prog.size + 4) * Y := by
    calc _ ≤ (init.size + prog.size) * Y + 2 * Y + Y + Y := by
          have := Nat.le_mul_of_pos_right (init.size + prog.size) e4; omega
      _ = _ := by ring
  calc H.size ≤ (init.size + prog.size + 4) * Y + 3 * C * Y + (3 * C + 4) * Y := by omega
    _ = _ := by rw [hY]; ring

end RangeLIS.Final
