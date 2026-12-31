module

public import RangeLIS.Basic

/-!
# Whole-array lower bound, combinatorial core 1: LIS as a minimum labelling

`Labels.upper`: an integer labelling with values in `[1, T]` that strictly increases along every
increasing pair of entries bounds the LIS by `T`. `Layout.optimal`: the LIS itself is the bound of
some such labelling.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole
open RangeLIS

variable {α : Type} {ok : α → Prop} {o : α → α → Prop} {key : α → ℤ}
  {xs : List α} {f : α → ℤ} {T : ℤ}

structure Layout (ok : α → Prop) (o : α → α → Prop) (xs : List α) : Prop where
  mem : ∀ x, x ∈ xs ↔ ok x
  ord : xs.Pairwise o

structure Labels (ok : α → Prop) (o : α → α → Prop) (key : α → ℤ)
    (f : α → ℤ) (T : ℤ) : Prop where
  pos : ∀ x, ok x → 1 ≤ f x
  bound : ∀ x, ok x → f x ≤ T
  step : ∀ x y, ok x → ok y → o x y → key x < key y → f x < f y

theorem length_int_chain {ys : List α} {b : ℤ} (h : b ≤ T + 1)
    (h' : ∀ x ∈ ys, b ≤ f x ∧ f x ≤ T)
    (h'' : ys.Pairwise (fun i j => f i < f j)) :
    (ys.length : ℤ) ≤ T+1-b := by
  induction ys generalizing b with
  | nil => simp only [List.length_nil]; omega
  | cons a ys ih =>
    obtain ⟨hl, hh⟩ := h' a (by simp)
    obtain ⟨h0, h1⟩ := List.pairwise_cons.mp h''
    have := ih (b := f a+1) (by omega) (fun x hx =>
      ⟨by have := h0 x hx; omega, (h' x (by simp [hx])).2⟩) h1
    rw [List.length_cons]
    omega

theorem Labels.upper (h : Labels ok o key f T) (hn : 0 ≤ T) (l : Layout ok o xs) :
    (lis (xs.map key) : ℤ) ≤ T := by
  obtain ⟨s, hs, inc, sz⟩ := exists_lis (xs.map key)
  obtain ⟨ys, hy, rfl⟩ := List.sublist_map_iff.mp hs
  have kv : ∀ y ∈ ys, ok y := fun y hi => (l.mem y).mp (hy.subset hi)
  have both : ys.Pairwise (fun i j => o i j ∧ key i < key j) :=
    List.pairwise_and_iff.mpr ⟨l.ord.sublist hy, List.pairwise_map.mp inc⟩
  have both' : ys.Pairwise (fun i j => f i < f j) :=
    both.imp_of_mem fun {i j} hi hj hij => h.step i j (kv i hi) (kv j hj) hij.1 hij.2
  have := length_int_chain (b := 1) (T := T) (by omega)
    (fun x hx => ⟨h.pos x (kv x hx), h.bound x (kv x hx)⟩) both'
  rw [List.length_map] at sz
  omega

theorem filtered_score (key : α → ℤ) {u : α} (hu : u ∈ xs)
    (h : xs.Pairwise o) (asym : ∀ x y, o x y → ¬o y x)
    {p q : α → Bool} (ph : ∀ x, p x → o x u ∧ key x < key u)
    (qu : q u) (pq : ∀ x, p x → q x) :
    lis ((xs.filter p).map key)+1 ≤ lis ((xs.filter q).map key) := by
  obtain ⟨ys, zs, rfl⟩ := List.mem_iff_append.mp hu
  have h' := (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1
  have he : (u :: zs).filter p = [] := by
    refine List.filter_eq_nil_iff.mpr (fun x hx px => ?_)
    have hx' := (ph x px).1
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact asym u u hx' hx'
    · exact asym u x (h' x hx) hx'
  rw [List.filter_append, he, List.append_nil, List.filter_append, List.filter_cons_of_pos qu,
    List.map_append, List.map_cons]
  obtain ⟨s,hs,inc,sz⟩ := exists_lis ((ys.filter p).map key)
  have qi : (ys.filter p).Sublist (ys.filter q) := by
    apply List.sublist_filter_iff.mpr
    exact ⟨ys.filter p, List.filter_sublist,
      (List.filter_eq_self.mpr fun x hx => pq x (List.mem_filter.mp hx).2).symm⟩
  have sub : (s ++ [key u]).Sublist ((ys.filter q).map key ++ key u :: (zs.filter q).map key) :=
    (hs.trans (qi.map key)).append ((List.nil_sublist _).cons_cons _)
  have more : (s ++ [key u]).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨inc, by simp, fun x hx y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hs.subset hx)
    rw [List.mem_singleton.mp hy]
    exact (ph a (List.mem_filter.mp ha).2).2
  simpa only [List.length_append, List.length_singleton, sz] using le_lis sub more

theorem Layout.optimal (l : Layout ok o xs)
    (asym : ∀ x y, o x y → ¬o y x) (tr : ∀ x y z, o x y → o y z → o x z)
    (key : α → ℤ) : ∃ f, Labels ok o key f (lis (xs.map key)) := by
  classical
  let p : α → α → Bool := fun u x => decide (o x u ∧ key x < key u)
  have hp : ∀ u x, p u x → o x u ∧ key x < key u := fun u x h => of_decide_eq_true h
  refine ⟨fun u => (lis ((xs.filter (p u)).map key) : ℤ)+1, ?_⟩
  constructor
  · intro x _
    omega
  · intro x hx
    have := filtered_score key ((l.mem _).mpr hx) l.ord asym (q := fun _ => true)
      (hp x) rfl (fun _ _ => rfl)
    simp only [List.filter_true] at this
    omega
  · intro x y hx _ xy kk
    have := filtered_score key ((l.mem _).mpr hx) l.ord asym (q := p y) (hp x)
      (decide_eq_true ⟨xy, kk⟩) (fun u h => decide_eq_true
        ⟨tr u x y (hp x u h).1 xy, lt_trans (hp x u h).2 kk⟩)
    omega

end RangeLIS.Lower.Whole
