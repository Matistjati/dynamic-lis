module

public import RangeLIS.Corridor.EditsMask

/-!
# What `d` edits change: runs along ordered pairs and nonconstant boxes

`runsStmt` and `nonconstStmt`. One edit is a mask up to sign (`EditsMask`); breaks and nonconstant boxes are subadditive.
-/

@[expose] public section

namespace RangeLIS.Corridor.EditsAux

/-! ### Breaks -/

/-- A zero-one function whose ones are an interval has at most two breaks. -/
theorem breaks_convex {f : ℕ → ℤ} {lo hi : ℕ} (bit : ∀ x, lo ≤ x → x ≤ hi → f x = 0 ∨ f x = 1)
    (cv : ∀ x p x', lo ≤ x → x ≤ p → p ≤ x' → x' ≤ hi → f x = 1 → f x' = 1 → f p = 1) : breaks f lo hi ≤ 2 := by
  have sub : (Finset.Ico lo hi).filter (fun x => f x ≠ f (x + 1)) ⊆
      (Finset.Ico lo hi).filter (fun x => f x = 0 ∧ f (x + 1) = 1) ∪
        (Finset.Ico lo hi).filter (fun x => f x = 1 ∧ f (x + 1) = 0) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    have a := bit x (by omega) (by omega)
    have b := bit (x + 1) (by omega) (by omega)
    omega
  have up : ((Finset.Ico lo hi).filter (fun x => f x = 0 ∧ f (x + 1) = 1)).card ≤ 1 := by
    have key : ∀ a b, lo ≤ a → a < b → b < hi → f (a + 1) = 1 → f b = 0 → f (b + 1) = 1 → False := by
      intro a b h1 h2 h3 e1 e2 e3
      have := cv (a + 1) b (b + 1) (by omega) (by omega) (by omega) (by omega) e1 e3
      omega
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    rcases lt_trichotomy a b with k | k | k
    · exact (key a b ha.1.1 k hb.1.2 ha.2.2 hb.2.1 hb.2.2).elim
    · exact k
    · exact (key b a hb.1.1 k ha.1.2 hb.2.2 ha.2.1 ha.2.2).elim
  have down : ((Finset.Ico lo hi).filter (fun x => f x = 1 ∧ f (x + 1) = 0)).card ≤ 1 := by
    have key : ∀ a b, lo ≤ a → a < b → b < hi → f a = 1 → f (a + 1) = 0 → f b = 1 → False := by
      intro a b h1 h2 h3 e1 e2 e3
      have := cv a (a + 1) b (by omega) (by omega) (by omega) (by omega) e1 e3
      omega
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    rcases lt_trichotomy a b with k | k | k
    · exact (key a b ha.1.1 k hb.1.2 ha.2.1 ha.2.2 hb.2.1).elim
    · exact k
    · exact (key b a hb.1.1 k ha.1.2 hb.2.1 hb.2.2 ha.2.1).elim
  have a := Finset.card_le_card sub
  have b := Finset.card_union_le ((Finset.Ico lo hi).filter (fun x => f x = 0 ∧ f (x + 1) = 1))
    ((Finset.Ico lo hi).filter (fun x => f x = 1 ∧ f (x + 1) = 0))
  unfold breaks
  omega

/-- Breaks are subadditive. -/
theorem breaks_add {f g e : ℕ → ℤ} {lo hi : ℕ} (he : ∀ x, e x = f x + g x) :
    breaks e lo hi ≤ breaks f lo hi + breaks g lo hi := by
  unfold breaks
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  simp only [Finset.mem_union, Finset.mem_filter] at hx ⊢
  have a := he x
  have b := he (x + 1)
  have c := hx.2
  by_cases k : f x = f (x + 1)
  · exact Or.inr ⟨hx.1, by omega⟩
  · exact Or.inl ⟨hx.1, k⟩

theorem breaks_neg {f g : ℕ → ℤ} {lo hi : ℕ} (he : ∀ x, g x = -f x) : breaks g lo hi = breaks f lo hi := by
  unfold breaks
  congr 1
  ext x
  simp only [Finset.mem_filter]
  have a := he x
  have b := he (x + 1)
  constructor <;> rintro ⟨k, l⟩ <;> exact ⟨k, by omega⟩

theorem breaks_const {f : ℕ → ℤ} {lo hi : ℕ} {c : ℤ} (hf : ∀ x, lo ≤ x → x ≤ hi → f x = c) :
    breaks f lo hi = 0 := by
  unfold breaks
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  rw [Finset.mem_Ico] at hx
  rw [hf x (by omega) (by omega), hf (x + 1) (by omega) (by omega)]
  simp

/-! ### Nonconstant boxes -/

/-- Between two ordered ones a mask is constant, so it is nonconstant on at most two ordered boxes. -/
theorem mask_two {M : ℕ → ℕ → ℤ} (hM : IsMask M) (bs : List Box) (hb : ∀ b ∈ bs, ¬ ∃ c, Const M b c)
    (ho : bs.Pairwise Box.Before) : bs.length ≤ 2 := by
  have one : ∀ b, (¬ ∃ c, Const M b c) →
      ∃ x z, b.x0 ≤ x ∧ x ≤ b.x1 ∧ b.z0 ≤ z ∧ z ≤ b.z1 ∧ M x z = 1 := by
    intro b hn
    by_contra k
    refine hn ⟨0, fun x z h1 h2 h3 h4 _ => ?_⟩
    rcases hM.bit x z with e | e
    · exact e
    · exact (k ⟨x, z, h1, h2, h3, h4, e⟩).elim
  match bs, hb, ho with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | b1 :: b2 :: b3 :: rest, hb, ho =>
    exfalso
    obtain ⟨x, z, -, a2, -, a4, a5⟩ := one b1 (hb b1 (by simp))
    obtain ⟨x', z', c1, -, c3, -, c5⟩ := one b3 (hb b3 (by simp))
    have o1 : b1.Before b2 := (List.pairwise_cons.1 ho).1 b2 (by simp)
    have o2 : b2.Before b3 := (List.pairwise_cons.1 (List.pairwise_cons.1 ho).2).1 b3 (by simp)
    refine hb b2 (by simp) ⟨1, fun p q h1 h2 h3 h4 _ => ?_⟩
    exact hM.box x z x' z' p q a5 c5 (a2.trans (o1.1.trans h1)) (h2.trans (o2.1.trans c1))
      (a4.trans (o1.2.trans h3)) (h4.trans (o2.2.trans c3))

/-- The difference made by one edit is a mask up to sign. -/
theorem edit_mask (ht : TransferStmt) (hc : ConcatStmt) {w w' : Word} (e : Edit w w') :
    ∃ M, IsMask M ∧ ((∀ x z, T w' x z - T w x z = M x z) ∨ ∀ x z, T w' x z - T w x z = - M x z) := by
  obtain ⟨A, B, h, I | I⟩ := edit_ins ht hc e
  · exact ⟨_, I.mask, Or.inl fun _ _ => rfl⟩
  · exact ⟨_, I.mask, Or.inr fun _ _ => by ring⟩

theorem edit_two (ht : TransferStmt) (hc : ConcatStmt) {w w' : Word} (e : Edit w w') (bs : List Box)
    (hb : ∀ b ∈ bs, ¬ ∃ c, Const (fun x z => T w' x z - T w x z) b c) (ho : bs.Pairwise Box.Before) :
    bs.length ≤ 2 := by
  obtain ⟨M, hM, s⟩ := edit_mask ht hc e
  refine mask_two hM bs (fun b k => ?_) ho
  rintro ⟨c, hcst⟩
  rcases s with s | s
  · exact hb b k ⟨c, fun x z h1 h2 h3 h4 h5 => (s x z).trans (hcst x z h1 h2 h3 h4 h5)⟩
  · exact hb b k ⟨-c, fun x z h1 h2 h3 h4 h5 => (s x z).trans (by rw [hcst x z h1 h2 h3 h4 h5])⟩

theorem mono_upto {x : ℕ → ℕ} {m : ℕ} (hx : ∀ i < m, x i ≤ x (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hx j (by omega))

end RangeLIS.Corridor.EditsAux

namespace RangeLIS.Corridor
open EditsAux

/-- Along pairs that increase in both coordinates the difference changes at most twice per edit. -/
theorem runsStmt (ht : TransferStmt) (hc : ConcatStmt) : RunsStmt := by
  intro d w w' E m x z hxz
  induction E with
  | refl w _ => exact (breaks_const (c := 0) fun i _ _ => by ring).le
  | @step d w w' w'' _ e ih =>
    have a := ih
    have b : breaks (fun i => T w'' (x i) (z i) - T w' (x i) (z i)) 0 m ≤ 2 := by
      obtain ⟨M, hM, s⟩ := edit_mask ht hc e
      have k : breaks (fun i => M (x i) (z i)) 0 m ≤ 2 := by
        refine breaks_convex (fun i _ _ => hM.bit _ _) ?_
        intro i p j _ h2 h3 h4 e1 e2
        have mx := fun i hi => (hxz i hi).1
        have mz := fun i hi => (hxz i hi).2
        exact hM.box _ _ _ _ _ _ e1 e2 (mono_upto mx h2 (h3.trans h4)) (mono_upto mx h3 h4)
          (mono_upto mz h2 (h3.trans h4)) (mono_upto mz h3 h4)
      rcases s with s | s
      · simpa only [s] using k
      · rw [breaks_neg (f := fun i => M (x i) (z i)) fun i => s (x i) (z i)]
        exact k
    have c := breaks_add (lo := 0) (hi := m) (e := fun i => T w'' (x i) (z i) - T w (x i) (z i))
      (f := fun i => T w'' (x i) (z i) - T w' (x i) (z i)) (g := fun i => T w' (x i) (z i) - T w (x i) (z i))
      (fun i => by ring)
    omega

/-- At most two of a list of ordered boxes per edit see a difference that is not constant. -/
theorem nonconstStmt (ht : TransferStmt) (hc : ConcatStmt) : NonconstStmt := by
  classical
  intro d w w' E
  induction E with
  | refl w _ =>
    intro bs hb _
    cases bs with
    | nil => simp
    | cons b bs => exact ((hb b (by simp)).2 ⟨0, fun x z _ _ _ _ _ => by ring⟩).elim
  | @step d w w' w'' _ e ih =>
    intro bs hb ho
    let P : Box → Bool := fun b => decide (∃ c, Const (fun x z => T w'' x z - T w' x z) b c)
    have a : (bs.filter P).length ≤ 2 * d := by
      refine ih _ (fun b k => ?_) (ho.filter _)
      obtain ⟨k1, k2⟩ := List.mem_filter.1 k
      obtain ⟨c, k3⟩ := of_decide_eq_true k2
      refine ⟨(hb b k1).1, ?_⟩
      rintro ⟨c', k4⟩
      refine (hb b k1).2 ⟨c + c', fun x z h1 h2 h3 h4 h5 => ?_⟩
      have e1 := k3 x z h1 h2 h3 h4 h5
      have e2 := k4 x z h1 h2 h3 h4 h5
      simp only at e1 e2 ⊢
      omega
    have b : (bs.filter (!P ·)).length ≤ 2 := by
      refine edit_two ht hc e _ (fun b k => ?_) (ho.filter _)
      obtain ⟨-, k2⟩ := List.mem_filter.1 k
      simpa [P] using k2
    have c := List.length_eq_length_filter_add (l := bs) P
    omega

end RangeLIS.Corridor
