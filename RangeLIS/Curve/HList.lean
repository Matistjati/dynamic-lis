import RangeLIS.Curve.HBasic

/-!
# Letter H, proofs: sums over lists, and every second element of a list

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

variable {α β : Type} {l l' : List α} {f g : α → ℕ} {a : α}

theorem sumL_nil : sumL [] f = 0 := rfl
theorem sumL_cons : sumL (a :: l) f = f a + sumL l f := by simp [sumL]
theorem sumL_append : sumL (l ++ l') f = sumL l f + sumL l' f := by simp [sumL]

theorem sumL_add : sumL l (fun x => f x + g x) = sumL l f + sumL l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumL_cons, sumL_cons, sumL_cons, ih]; omega

theorem sumL_mul {k : ℕ} : sumL l (fun x => f x * k) = sumL l f * k := by
  induction l with
  | nil => simp [sumL]
  | cons a l ih => rw [sumL_cons, sumL_cons, ih, Nat.add_mul]

theorem sumL_const {k : ℕ} : sumL l (fun _ => k) = l.length * k := by
  induction l with
  | nil => simp [sumL]
  | cons a l ih => rw [sumL_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem sumL_le (h : ∀ x ∈ l, f x ≤ g x) : sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [sumL_cons, sumL_cons]
    have := h a List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

theorem sumL_congr (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := le_antisymm (sumL_le fun x hx => (h x hx).le) (sumL_le fun x hx => (h x hx).ge)

theorem le_sumL (h : a ∈ l) : f a ≤ sumL l f := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [sumL_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem sumL_sublist (h : l.Sublist l') : sumL l f ≤ sumL l' f := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [sumL_cons]; omega
  | cons_cons a _ ih => rw [sumL_cons, sumL_cons]; omega

theorem sumL_map {h : β → α} {l : List β} : sumL (l.map h) f = sumL l (fun x => f (h x)) := by simp [sumL, List.map_map, Function.comp_def]

theorem sumL_flatten {L : List (List α)} : sumL L.flatten f = sumL L (fun l => sumL l f) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatten_cons, sumL_append, sumL_cons, ih]

theorem sumL_filter {p : α → Prop} [DecidablePred p] : sumL (l.filter p) f = sumL l fun x => if p x then f x else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumL_cons, List.filter_cons, ← ih]
    by_cases h : p a
    · simp only [h, decide_true, if_true, sumL_cons]
    · simp only [h, decide_false, if_false, Bool.false_eq_true]; omega

/-- **Sums by names.**  Every element has a name in the list `v` without repetitions. -/
theorem sumL_names {ι : Type} [DecidableEq ι] {v : List ι} {c : α → ι} (hv : v.Nodup) (hc : ∀ x ∈ l, c x ∈ v) : sumL l f = sumL v fun i => sumL l fun x => if c x = i then f x else 0 := by
  have one : ∀ (v : List ι), v.Nodup → ∀ (i : ι) (k : ℕ), i ∈ v → sumL v (fun j => if i = j then k else 0) = k := by
    intro v hv i k hi
    induction v with
    | nil => simp at hi
    | cons j v ih =>
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 hv
      rw [sumL_cons]
      by_cases e : i = j
      · subst e
        have : sumL v (fun j => if i = j then k else 0) = sumL v fun _ => 0 := sumL_congr fun x hx => if_neg fun e : i = x => n1 (by rw [e]; exact hx)
        rw [this, sumL_const, if_pos rfl]; omega
      · rw [if_neg e, ih n2 ((List.mem_cons.1 hi).resolve_left e)]; omega
  induction l with
  | nil =>
    have : (sumL v fun i => sumL ([] : List α) fun x => if c x = i then f x else 0) = sumL v fun _ => 0 := rfl
    rw [this, sumL_const]; rfl
  | cons a l ih =>
    have : (sumL v fun i => sumL (a :: l) fun x => if c x = i then f x else 0) = sumL v fun i => (if c a = i then f a else 0) + sumL l fun x => if c x = i then f x else 0 := sumL_congr fun i _ => sumL_cons
    rw [this, sumL_add, one v hv _ _ (hc a List.mem_cons_self), ← ih fun x hx => hc x (List.mem_cons_of_mem _ hx), sumL_cons]

theorem filter_sub {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) → (l.filter p).Sublist (l.filter q)
  | [], _ => List.Sublist.slnil
  | a :: l, h => by
    have ih := filter_sub (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons, List.filter_cons]
    by_cases k : p a = true
    · rw [if_pos k, if_pos (h a List.mem_cons_self k)]; exact ih.cons₂ a
    · rw [if_neg k]
      split_ifs
      · exact ih.cons a
      · exact ih

/-! ### Every second element -/

/-- The elements at even and at odd places. -/
def halves : List α → List α × List α
  | [] => ([], [])
  | a :: l => (a :: (halves l).2, (halves l).1)

theorem halves_sum : ∀ l : List α, sumL l f = sumL (halves l).1 f + sumL (halves l).2 f
  | [] => rfl
  | a :: l => by
    have := halves_sum l
    show _ = sumL (a :: (halves l).2) f + sumL (halves l).1 f
    rw [sumL_cons, sumL_cons, this]; omega

theorem halves_sub : ∀ l : List α, (halves l).1.Sublist l ∧ (halves l).2.Sublist l
  | [] => ⟨List.Sublist.slnil, List.Sublist.slnil⟩
  | a :: l => ⟨(halves_sub l).2.cons₂ a, (halves_sub l).1.cons a⟩

/-- If `R x z` holds whenever an element `y` is between, both halves are ordered. -/
theorem halves_pairwise {R : α → α → Prop} : ∀ l : List α, (∀ x y z, [x, y, z].Sublist l → R x z) → (halves l).1.Pairwise R ∧ (halves l).2.Pairwise R
  | [], _ => ⟨List.Pairwise.nil, List.Pairwise.nil⟩
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := halves_pairwise l fun x y z s => h x y z (s.cons a)
    refine ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, h2⟩, h1⟩
    rcases l with - | ⟨y, l⟩
    · simp [halves] at hz
    · have : z ∈ l := (halves_sub l).1.subset hz
      exact h a y z ((List.singleton_sublist.2 this).cons₂ y |>.cons₂ a)

end RangeLIS.Curve.High
