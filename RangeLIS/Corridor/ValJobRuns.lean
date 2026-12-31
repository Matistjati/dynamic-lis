module

public import RangeLIS.Corridor.AlgSpec
public import RangeLIS.TreeAlgStoreBuild

/-!
# Lists of runs

`Sh rs f lo hi` is `Shows` by recursion over the list, with the empty list for `lo = hi + 1` (`shows_iff`). Proves `runsAlgStmt`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V1

open Steps

/-- The runs `rs` of `f` on `lo, …, hi`; the empty list is right for `lo = hi + 1`. -/
def Sh (f : ℕ → ℤ) : List Run → ℕ → ℕ → Prop
  | [], lo, hi => lo = hi + 1
  | r :: l, lo, hi => r.lo = lo ∧ lo ≤ r.hi ∧ (∀ x, lo ≤ x → x ≤ r.hi → f x = r.val) ∧ Sh f l (r.hi + 1) hi

/-- The same, but the first run may begin before `lo`. -/
def ShL (f : ℕ → ℤ) : List Run → ℕ → ℕ → Prop
  | [], lo, hi => lo = hi + 1
  | r :: l, lo, hi => r.lo ≤ lo ∧ lo ≤ r.hi ∧ (∀ x, lo ≤ x → x ≤ r.hi → f x = r.val) ∧ Sh f l (r.hi + 1) hi

variable {f g : ℕ → ℤ}

theorem Sh.le_succ : ∀ {l : List Run} {lo hi : ℕ}, Sh f l lo hi → lo ≤ hi + 1
  | [], _, _, h => le_of_eq h
  | r :: l, lo, hi, h => by have := Sh.le_succ h.2.2.2; have := h.2.1; omega

theorem Sh.toL : ∀ {l : List Run} {lo hi : ℕ}, Sh f l lo hi → ShL f l lo hi
  | [], _, _, h => h
  | _ :: _, _, _, h => ⟨le_of_eq h.1, h.2⟩

/-- Every run of the list. -/
theorem Sh.mem : ∀ {l : List Run} {lo hi : ℕ}, Sh f l lo hi → ∀ r ∈ l, lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ hi ∧
    ∀ x, r.lo ≤ x → x ≤ r.hi → f x = r.val
  | [], _, _, _, r, hr => by simp at hr
  | s :: l, lo, hi, h, r, hr => by
    have h1 := h.2.2.2.le_succ
    have h2 := h.1
    have h3 := h.2.1
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨by omega, by omega, by omega, fun x a b => h.2.2.1 x (by omega) b⟩
    · obtain ⟨a, b, c, d⟩ := Sh.mem h.2.2.2 r hr
      exact ⟨by omega, b, c, d⟩

theorem covers_cons {r : Run} {l : List Run} {lo hi : ℕ} :
    Covers (r :: l) lo hi ↔ r.lo = lo ∧ lo ≤ r.hi ∧ ((l = [] ∧ r.hi = hi) ∨ Covers l (r.hi + 1) hi) := by
  cases l with
  | nil => simp only [Covers, true_and, or_false]; omega
  | cons s l => simp [Covers]

/-- `Shows` by recursion. -/
theorem shows_iff {f : ℕ → ℤ} : ∀ {l : List Run} {lo hi : ℕ}, Shows l f lo hi ↔ Sh f l lo hi ∧ lo ≤ hi
  | [], lo, hi => ⟨fun h => h.1.elim, fun h => by have h1 : lo = hi + 1 := h.1; have := h.2; omega⟩
  | r :: l, lo, hi => by
    constructor
    · rintro ⟨hc, hv⟩
      obtain ⟨h1, h2, h3⟩ := covers_cons.1 hc
      rcases h3 with ⟨rfl, h3⟩ | h3
      · exact ⟨⟨h1, h2, fun x a b => by rw [← hv x a (by omega)]; simp [runAt, b], by simp only [Sh]; omega⟩, by omega⟩
      · have key : ∀ x, r.hi + 1 ≤ x → x ≤ hi → runAt l x = f x := fun x a b => by
          rw [← hv x (by omega) b, runAt, ite_eq_right (by omega)]
        obtain ⟨h4, h5⟩ := shows_iff.1 ⟨h3, key⟩
        exact ⟨⟨h1, h2, fun x a b => by rw [← hv x a (by omega)]; simp [runAt, b], h4⟩, by omega⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      have h6 := h4.le_succ
      rcases Nat.lt_or_ge r.hi hi with hlt | hge
      · obtain ⟨c1, c2⟩ := shows_iff.2 ⟨h4, hlt⟩
        refine ⟨covers_cons.2 ⟨h1, h2, .inr c1⟩, fun x a b => ?_⟩
        rw [runAt]
        split_ifs with hx
        · exact (h3 x a hx).symm
        · exact c2 x (by omega) b
      · refine ⟨covers_cons.2 ⟨h1, h2, .inl ⟨?_, by omega⟩⟩, fun x a b => ?_⟩
        · cases l with
          | nil => rfl
          | cons s l => have := h4.2.1; have := h4.2.2.2.le_succ; omega
        · rw [runAt, ite_eq_left (by omega)]; exact (h3 x a (by omega)).symm

/-- A covering list shows its own function. -/
theorem sh_runAt {l : List Run} {lo hi : ℕ} (h : Covers l lo hi) : Sh (runAt l) l lo hi ∧ lo ≤ hi :=
  shows_iff.1 ⟨h, fun _ _ _ => rfl⟩

/-- The counted search is `bsearch`. -/
theorem searchS_val (P : ℕ → Steps Bool) (lo hi : ℕ) :
    (TreeAlg.searchS P lo hi).val = (bsearch (fun i => (P i).val) lo hi).1 :=
  (TreeAlg.searchS_spec P lo hi ((Finset.range hi).sup fun i => (P i).cost) (hi - lo)
    (fun _ _ h => Finset.le_sup (f := fun i => (P i).cost) (Finset.mem_range.2 h)) le_rfl).1

/-! ### Joining -/

theorem joinRuns_ok : ∀ {l : List Run} {lo hi : ℕ}, Sh f l lo hi →
    Sh f (joinRuns l).val lo hi ∧ (joinRuns l).val.IsChain fun r s => r.val ≠ s.val
  | [], _, _, h => ⟨h, by simp [joinRuns]⟩
  | r :: l, lo, hi, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨i1, i2⟩ := joinRuns_ok h4
    simp only [joinRuns, val_bind, val_pure]
    generalize (joinRuns l).val = m at i1 i2
    cases m with
    | nil => exact ⟨⟨h1, h2, h3, i1⟩, by simp⟩
    | cons s m =>
      obtain ⟨j1, j2, j3, j4⟩ := i1
      by_cases hv : s.val = r.val
      · simp only [hv, ite_true]
        refine ⟨⟨h1, by simp only; omega, fun x a b => ?_, j4⟩, ?_⟩
        · rcases Nat.lt_or_ge r.hi x with c | c
          · exact (j3 x c b).trans hv
          · exact h3 x a c
        · cases m with
          | nil => simp
          | cons t m =>
            rw [List.isChain_cons_cons] at i2 ⊢
            exact ⟨by rw [← hv]; exact i2.1, i2.2⟩
      · simp only [hv, ite_false]
        exact ⟨⟨h1, h2, h3, j1, j2, j3, j4⟩, List.isChain_cons_cons.2 ⟨fun e => hv e.symm, i2⟩⟩

/-! ### Adding -/

theorem plusRuns_ok : ∀ (N : ℕ) (as bs : List Run) (lo hi : ℕ), as.length + bs.length ≤ N → ShL f as lo hi → ShL g bs lo hi →
    (∀ a ∈ as.head?, ∀ b ∈ bs.head?, max a.lo b.lo = lo) → Sh (fun x => f x + g x) (plusRuns as bs).val lo hi := by
  intro N
  induction N with
  | zero =>
    intro as bs lo hi hN ha _ _
    obtain rfl : as = [] := List.length_eq_zero_iff.1 (by omega)
    rw [plusRuns]
    · exact ha
    · intros; simp_all
  | succ N ih =>
    intro as bs lo hi hN ha hb hh
    cases as with
    | nil => rw [plusRuns]; · exact ha
             · intros; simp_all
    | cons a as =>
      cases bs with
      | nil => rw [plusRuns]; · exact hb
               · intros; simp_all
      | cons b bs =>
        obtain ⟨a1, a2, a3, a4⟩ := ha
        obtain ⟨b1, b2, b3, b4⟩ := hb
        have h0 : max a.lo b.lo = lo := hh a rfl b rfl
        simp only [List.length_cons] at hN
        have key : ∀ m, Sh (fun x => f x + g x) m (min a.hi b.hi + 1) hi →
            Sh (fun x => f x + g x) (⟨max a.lo b.lo, min a.hi b.hi, a.val + b.val⟩ :: m) lo hi := fun m hm =>
          ⟨h0, by simp only; omega, fun x h1 h2 => by
            simp only at h2 ⊢
            rw [a3 x h1 (by omega), b3 x h1 (by omega)], hm⟩
        have hd : ∀ {k : ℕ → ℤ} {l : List Run} {s : ℕ}, Sh k l s hi → ∀ c ∈ l.head?, c.lo = s := by
          intro k l s h c hc
          cases l with
          | nil => simp at hc
          | cons d l => obtain rfl : d = c := by simpa using hc
                        exact h.1
        rw [plusRuns]
        simp only [val_bind, val_ite, val_pure]
        split_ifs with c1 c2 <;> refine key _ ?_
        · rw [Nat.min_eq_left c1.le]
          refine ih _ _ _ _ (by simp only [List.length_cons]; omega) a4.toL
            ⟨by omega, by omega, fun x h1 h2 => b3 x (by omega) h2, b4⟩ fun c hc d hd' => ?_
          obtain rfl : b = d := by simpa using hd'
          have := hd a4 c hc
          omega
        · rw [Nat.min_eq_right c2.le]
          refine ih _ _ _ _ (by simp only [List.length_cons]; omega)
            ⟨by omega, by omega, fun x h1 h2 => a3 x (by omega) h2, a4⟩ b4.toL fun c hc d hd' => ?_
          obtain rfl : a = c := by simpa using hc
          have := hd b4 d hd'
          omega
        · have e : b.hi = a.hi := by omega
          rw [e, Nat.min_self]
          rw [e] at b4
          refine ih _ _ _ _ (by omega) a4.toL b4.toL fun c hc d hd' => ?_
          have := hd a4 c hc
          have := hd b4 d hd'
          omega

/-! ### Monotone functions -/

theorem monoRuns_ok (f : ℕ → Steps ℤ) (hi : ℕ) : ∀ (fuel lo : ℕ), lo ≤ hi + 1 → hi + 1 - lo ≤ fuel →
    ((∀ x y, lo ≤ x → x ≤ y → y < hi + 1 → (f x).val ≤ (f y).val) ∨
      (∀ x y, lo ≤ x → x ≤ y → y < hi + 1 → (f y).val ≤ (f x).val)) →
    Sh (fun x => (f x).val) (monoRuns f fuel lo (hi + 1)).val lo hi := by
  intro fuel
  induction fuel with
  | zero => intro lo h1 h2 _; simp only [monoRuns, val_bind, val_pure, Sh]; omega
  | succ fuel ih =>
    intro lo h1 h2 hm
    rw [monoRuns]
    by_cases hc : hi + 1 ≤ lo
    · simp only [val_bind, hc, ite_true, val_pure, Sh]; omega
    · simp only [val_bind, hc, ite_false, val_pure]
      rw [searchS_val]
      obtain ⟨e1, e2, -, e4⟩ := bsearch_spec (fun t => (do let u ← f t; return decide (u ≠ (f lo).val) : Steps Bool).val)
        (lo := lo + 1) (hi := hi + 1) (by omega) (fun x y a b c hp => by
          simp only [val_bind, val_pure, decide_eq_true_eq] at hp ⊢
          rcases hm with hm | hm
          · have := hm lo x le_rfl (by omega) (by omega)
            have := hm x y (by omega) b c
            omega
          · have := hm lo x le_rfl (by omega) (by omega)
            have := hm x y (by omega) b c
            omega)
      generalize (bsearch (fun t => (do let u ← f t; return decide (u ≠ (f lo).val) : Steps Bool).val) (lo + 1) (hi + 1)).1 = e
        at e1 e2 e4 ⊢
      refine ⟨rfl, by simp only; omega, fun x a b => ?_, ?_⟩
      · simp only at b ⊢
        rcases Nat.lt_or_ge lo x with c | c
        · simpa using e4 x c (by omega)
        · rw [show x = lo by omega]
      · simp only
        rw [show e - 1 + 1 = e by omega]
        exact ih e e2 (by omega) (hm.imp (fun h x y a b c => h x y (by omega) b c) fun h x y a b c => h x y (by omega) b c)

end V1

/-- **runs.** -/
theorem runsAlgStmt : RunsAlgStmt := by
  refine ⟨fun rs f lo hi h => ?_, fun rs rs' f f' lo hi h h' => ?_, fun f lo hi fuel h1 h2 hm => ?_⟩
  · obtain ⟨h1, h2⟩ := V1.shows_iff.1 h
    obtain ⟨h3, h4⟩ := V1.joinRuns_ok h1
    exact ⟨V1.shows_iff.2 ⟨h3, h2⟩, h4⟩
  · obtain ⟨h1, h2⟩ := V1.shows_iff.1 h
    obtain ⟨h1', -⟩ := V1.shows_iff.1 h'
    refine V1.shows_iff.2 ⟨V1.plusRuns_ok _ _ _ _ _ le_rfl h1.toL h1'.toL fun a ha b hb => ?_, h2⟩
    cases rs with
    | nil => simp at ha
    | cons r rs =>
      cases rs' with
      | nil => simp at hb
      | cons r' rs' =>
        obtain rfl : r = a := by simpa using ha
        obtain rfl : r' = b := by simpa using hb
        rw [h1.1, h1'.1, Nat.max_self]
  · obtain ⟨m, rfl⟩ : ∃ m, hi = m + 1 := ⟨hi - 1, by omega⟩
    exact V1.shows_iff.2 ⟨V1.monoRuns_ok f m fuel lo (by omega) h2 hm, by omega⟩

end RangeLIS.Corridor.Alg
