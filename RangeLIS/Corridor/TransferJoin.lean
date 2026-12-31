module

public import RangeLIS.Corridor.TransferOpt
public import RangeLIS.Corridor.Contracts

/-!
# `ConcatStmt`, `JoinsStmt`, `FlipStmt`

* `concatStmt`: a chain of `u ++ v` splits at the last height it takes from `u`.
* `IsPath.mono`, `pathVal_succ`, `joins_one`, `joins_succ`, `Joins.unique`, `Joins.eq_opt`, `Joins.congr`: paths and compositions of
  arbitrary functions, one more transfer at the end.
* `joinsStmt`: the word of a list of words, by induction from the end.
* `flip_flip`, `flipStmt`: reversing the word and the heights.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-! ### Concatenation -/

theorem T_append_ge (u v : Word) {x t z : ℕ} (h1 : x ≤ t) (h2 : t ≤ z) : T u x t + T v t z ≤ T (u ++ v) x z := by
  obtain ⟨c, hc, e⟩ := exists_T u x t
  obtain ⟨d, hd, e'⟩ := exists_T v t z
  have h : Chain (u ++ v) x z (c ++ d) := by
    refine ⟨hc.1.append hd.1, List.pairwise_append.2 ⟨hc.2.1, hd.2.1, fun a ha b hb => ?_⟩, fun a ha => ?_⟩
    · have := hc.2.2 a ha; have := hd.2.2 b hb; omega
    · rcases List.mem_append.1 ha with h | h
      · have := hc.2.2 a h; omega
      · have := hd.2.2 a h; omega
  have := le_T h
  rw [List.length_append] at this
  push_cast at this
  omega

/-- An increasing list below a bound has a last height, or is empty. -/
theorem exists_top {c : List ℕ} (h : c.Pairwise (· < ·)) {x z : ℕ} (hxz : x ≤ z) (hc : ∀ a ∈ c, x < a ∧ a ≤ z) :
    ∃ t, x ≤ t ∧ t ≤ z ∧ (∀ a ∈ c, a ≤ t) ∧ (t = x ∨ t ∈ c) := by
  rcases List.eq_nil_or_concat c with rfl | ⟨c', a, rfl⟩
  · exact ⟨x, le_rfl, hxz, by simp, Or.inl rfl⟩
  · have ha := hc a (by simp)
    refine ⟨a, ha.1.le, ha.2, fun b hb => ?_, Or.inr (by simp)⟩
    rw [List.concat_eq_append] at h hb
    rcases List.mem_append.1 hb with hb | hb
    · exact ((List.pairwise_append.1 h).2.2 b hb a (by simp)).le
    · rw [List.mem_singleton.1 hb]

theorem T_append_le (u v : Word) {x z : ℕ} (hxz : x ≤ z) : ∃ t, x ≤ t ∧ t ≤ z ∧ T (u ++ v) x z ≤ T u x t + T v t z := by
  obtain ⟨c, hc, e⟩ := exists_T (u ++ v) x z
  obtain ⟨c₁, c₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.1 hc.1
  obtain ⟨p1, p2, p3⟩ := List.pairwise_append.1 hc.2.1
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_top p1 hxz fun a ha => hc.2.2 a (List.mem_append_left _ ha)
  refine ⟨t, t1, t2, ?_⟩
  have k1 : Chain u x t c₁ := ⟨h₁, p1, fun a ha => ⟨(hc.2.2 a (List.mem_append_left _ ha)).1, t3 a ha⟩⟩
  have k2 : Chain v t z c₂ := ⟨h₂, p2, fun a ha => by
    have := hc.2.2 a (List.mem_append_right _ ha)
    refine ⟨?_, this.2⟩
    rcases t4 with rfl | t4
    · exact this.1
    · exact p3 t t4 a ha⟩
  have := le_T k1
  have := le_T k2
  rw [← e, List.length_append]
  push_cast
  omega

/-- **`ConcatStmt`.** -/
theorem concatStmt : ConcatStmt := fun u v x z h => by
  apply le_antisymm
  · obtain ⟨t, h1, h2, h3⟩ := T_append_le u v h
    exact h3.trans (le_opt (fun t => T u x t + T v t z) h1 h2)
  · exact opt_le _ h fun t h1 h2 => T_append_ge u v h1 h2

/-! ### Paths and compositions -/

theorem IsPath.mono {k : ℕ} {p : ℕ → ℕ} {x z : ℕ} (h : IsPath k p x z) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ k) : p s ≤ p t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact (ih (by omega)).trans (h.2.2 t (by omega))

/-- A path stays between its ends. -/
theorem IsPath.between {k : ℕ} {p : ℕ → ℕ} {x z : ℕ} (h : IsPath k p x z) {t : ℕ} (ht : t ≤ k) : x ≤ p t ∧ p t ≤ z :=
  ⟨h.1 ▸ h.mono (Nat.zero_le t) ht, h.2.1 ▸ h.mono ht le_rfl⟩

theorem IsPath.le {k : ℕ} {p : ℕ → ℕ} {x z : ℕ} (h : IsPath k p x z) : x ≤ z :=
  (h.between (Nat.zero_le k)).1.trans (h.between (Nat.zero_le k)).2

theorem pathVal_succ (A : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (p : ℕ → ℕ) :
    pathVal A (k + 1) p = pathVal A k p + A k (p k) (p (k + 1)) := Finset.sum_range_succ _ _

theorem pathVal_congr {A A' : ℕ → ℕ → ℕ → ℤ} {k : ℕ} {p p' : ℕ → ℕ} (hA : ∀ t < k, ∀ x z, A t x z = A' t x z)
    (hp : ∀ t ≤ k, p t = p' t) : pathVal A k p = pathVal A' k p' :=
  Finset.sum_congr rfl fun t ht => by
    have ht := Finset.mem_range.1 ht
    rw [hA t ht, hp t (by omega), hp (t + 1) (by omega)]

theorem Joins.congr {A A' : ℕ → ℕ → ℕ → ℤ} {k : ℕ} {C C' : ℕ → ℕ → ℤ} (h : Joins A k C)
    (hA : ∀ t < k, ∀ x z, A t x z = A' t x z) (hC : ∀ x z, x ≤ z → C x z = C' x z) : Joins A' k C' := fun x z hxz => by
  obtain ⟨h1, p, h2, h3⟩ := h x z hxz
  rw [← hC x z hxz]
  exact ⟨fun p hp => pathVal_congr (p := p) hA (fun _ _ => rfl) ▸ h1 p hp,
    p, h2, pathVal_congr (p := p) hA (fun _ _ => rfl) ▸ h3⟩

theorem Joins.unique {A : ℕ → ℕ → ℕ → ℤ} {k : ℕ} {C C' : ℕ → ℕ → ℤ} (h : Joins A k C) (h' : Joins A k C') {x z : ℕ}
    (hxz : x ≤ z) : C x z = C' x z := by
  obtain ⟨h1, p, h2, h3⟩ := h x z hxz
  obtain ⟨h1', p', h2', h3'⟩ := h' x z hxz
  exact le_antisymm (h3 ▸ h1' p h2) (h3' ▸ h1 p' h2')

theorem joins_one (A : ℕ → ℕ → ℕ → ℤ) : Joins A 1 (A 0) := fun x z hxz => by
  have hv : ∀ p, pathVal A 1 p = A 0 (p 0) (p 1) := fun p => by simp [pathVal]
  refine ⟨fun p hp => ?_, fun t => if t = 0 then x else z, ⟨by simp, by simp, fun t ht => ?_⟩, ?_⟩
  · rw [hv, hp.1, hp.2.1]
  · have : t = 0 := by omega
    subst this; simpa using hxz
  · rw [hv]; simp

/-- One more transfer at the end. -/
theorem joins_succ {A : ℕ → ℕ → ℕ → ℤ} {k : ℕ} {P C : ℕ → ℕ → ℤ} (h : Joins A k P)
    (hC : ∀ x z, x ≤ z → C x z = opt (fun t => P x t + A k t z) x z) : Joins A (k + 1) C := fun x z hxz => by
  rw [hC x z hxz]
  constructor
  · intro p hp
    obtain ⟨b1, b2⟩ := hp.between (Nat.le_succ k)
    have hq : IsPath k p x (p k) := ⟨hp.1, rfl, fun t ht => hp.2.2 t (by omega)⟩
    rw [pathVal_succ, hp.2.1]
    exact (Int.add_le_add_right ((h x (p k) b1).1 p hq) _).trans (le_opt (fun t => P x t + A k t z) b1 b2)
  · obtain ⟨t, t1, t2, t3⟩ := exists_eq_opt (fun t => P x t + A k t z) hxz
    obtain ⟨-, q, q1, q2⟩ := h x t t1
    have e : ∀ s ≤ k, (if s ≤ k then q s else z) = q s := fun s hs => ite_eq_left hs
    have e' : (if k + 1 ≤ k then q (k + 1) else z) = z := ite_eq_right (by omega)
    refine ⟨fun s => if s ≤ k then q s else z, ⟨?_, e', fun s hs => ?_⟩, ?_⟩
    · simpa using q1.1
    · rcases Nat.lt_or_ge s k with hs' | hs'
      · simp only [e s hs'.le, e (s + 1) hs']; exact q1.2.2 s hs'
      · have : s = k := by omega
        subst this
        simpa [q1.2.1] using t2
    · rw [pathVal_succ, pathVal_congr (A' := A) (p' := q) (fun _ _ _ _ => rfl) e]
      simpa [q1.2.1, q2] using t3

/-- **`JoinsStmt`.** -/
theorem joinsStmt : JoinsStmt := fun ws => by
  induction ws using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton ws w ih =>
    intro _
    rw [List.length_append, List.length_singleton, List.flatten_append, List.flatten_singleton]
    have hlast : (ws ++ [w]).getD ws.length [] = w := by simp [List.getD]
    rcases eq_or_ne ws [] with rfl | hne
    · exact (joins_one _).congr (fun _ _ _ _ => rfl) fun x z _ => by simp
    · refine joins_succ (P := T ws.flatten) ((ih hne).congr (fun t ht x z => ?_) fun _ _ _ => rfl) fun x z hxz => ?_
      · simp [List.getD, List.getElem?_append_left ht]
      · rw [hlast]; exact concatStmt _ _ _ _ hxz

/-! ### The other direction -/

theorem flip_flip {n : ℕ} {w : Word} (h : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) : flip n (flip n w) = w := by
  unfold flip
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun a ha => by have := h a ha; simp only [Function.comp_apply, id]; omega

theorem mem_flip {n : ℕ} {w : Word} (h : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) : ∀ a ∈ flip n w, 1 ≤ a ∧ a ≤ n := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
  have := h b hb; omega

theorem nodup_flip {n : ℕ} {w : Word} (h : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) (hw : w.Nodup) : (flip n w).Nodup :=
  List.nodup_reverse.2 (List.Nodup.map_on (fun a ha b hb e => by have := h a ha; have := h b hb; omega) hw)

theorem T_flip_ge {n : ℕ} {w : Word} (h : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) (x z : ℕ) : T w x z ≤ T (flip n w) (n - z) (n - x) := by
  refine T_le fun c hc => ?_
  have hc' : ∀ a ∈ c, (x < a ∧ a ≤ z) ∧ 1 ≤ a ∧ a ≤ n := fun a ha => ⟨hc.2.2 a ha, h a (hc.1.subset ha)⟩
  have k : Chain (flip n w) (n - z) (n - x) (c.map fun a => n + 1 - a).reverse := by
    refine ⟨(hc.1.map _).reverse, ?_, fun a ha => ?_⟩
    · rw [List.pairwise_reverse, List.pairwise_map]
      refine hc.2.1.imp_of_mem fun {a b} ha hb hab => ?_
      have := hc' a ha; have := hc' b hb; omega
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
      have := hc' b hb; omega
  simpa using le_T k

/-- **`FlipStmt`.** -/
theorem flipStmt : FlipStmt := fun n w h x z hx hz => by
  refine le_antisymm ?_ (T_flip_ge h x z)
  have := T_flip_ge (mem_flip h) (n - z) (n - x)
  rwa [flip_flip h, Nat.sub_sub_self hx, Nat.sub_sub_self hz] at this

end RangeLIS.Corridor
