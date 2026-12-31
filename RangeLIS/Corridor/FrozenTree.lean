module

public import RangeLIS.TreeAlgStoreBuild
public import RangeLIS.Corridor.FrozenDefs

/-!
# Corridors, static structures: the values of a switch tree

`f i k` is the score of candidate `k` for the start number `i`. A tree over the candidates `a, …, b` is right for `f` (`SwOK`)
if every switch compares the best scores of its two subtrees rightly, for the starts `i ≤ a`. Then `swArg` returns the least
best candidate (`swArg_isLeast`). `swLink` makes a right node if the scores have the exchange property (`Mono`), so
`swBuild` makes a right tree; `swRepair` makes a tree right again after the scores have changed by a constant on each side of
two borders.
-/

@[expose] public section

namespace RangeLIS.Corridor

open Steps SqrtAlg

/-- The least best candidate of two intervals side by side. -/
theorem IsLeast.join {f : ℕ → ℤ} {a m b k k' : ℕ} (h : IsLeast f a m k) (h' : IsLeast f (m + 1) b k') : IsLeast f a b (if f k < f k' then k' else k) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := h'
  split_ifs with hlt
  · refine ⟨⟨by omega, by omega⟩, fun t ht ht' => ?_, fun t ht ht' => ?_⟩
    · rcases Nat.lt_or_ge m t with h | h
      · exact h3' t h ht'
      · exact (h3 t ht h).trans hlt.le
    · rcases Nat.lt_or_ge m t with h | h
      · exact h4' t h ht'
      · exact lt_of_le_of_lt (h3 t ht h) hlt
  · refine ⟨⟨by omega, by omega⟩, fun t ht ht' => ?_, fun t ht ht' => h4 t ht ht'⟩
    rcases Nat.lt_or_ge m t with h | h
    · exact (h3' t h ht').trans (not_lt.1 hlt)
    · exact h3 t ht h

theorem IsLeast.shift {f g : ℕ → ℤ} {a b k : ℕ} {c : ℤ} (h : IsLeast f a b k) (hg : ∀ t, a ≤ t → t ≤ b → g t = f t + c) :
    IsLeast g a b k := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨h1, h2⟩, fun t ht ht' => ?_, fun t ht ht' => ?_⟩
  · rw [hg t ht ht', hg k h1 h2]; have := h3 t ht ht'; omega
  · rw [hg t ht (by omega), hg k h1 h2]; have := h4 t ht ht'; omega

/-- Every switch of the tree over `a, …, b` is right for the scores `f`. -/
def SwOK (f : ℕ → ℕ → ℤ) : SwTree → ℕ → ℕ → Prop
  | .leaf, a, b => a = b
  | .node cut l r, a, b => a < b ∧ SwOK f l a ((a + b) / 2) ∧ SwOK f r ((a + b) / 2 + 1) b ∧
      ∀ i ≤ a, (cut ≤ i ↔ f i (swArg l a ((a + b) / 2) i).val < f i (swArg r ((a + b) / 2 + 1) b i).val)

theorem swArg_isLeast (f : ℕ → ℕ → ℤ) : ∀ (T : SwTree) (a b : ℕ), SwOK f T a b → ∀ i ≤ a,
    IsLeast (f i) a b (swArg T a b i).val
  | .leaf, a, b, h, i, _ => by
    obtain rfl : a = b := h
    exact ⟨⟨le_rfl, le_rfl⟩, fun t h1 h2 => by rw [show t = a by omega]; rfl, fun t h1 h2 => by
      change t < a at h2; omega⟩
  | .node cut l r, a, b, h, i, hi => by
    obtain ⟨hab, hl, hr, hc⟩ := h
    have h1 := swArg_isLeast f l _ _ hl i hi
    have h2 := swArg_isLeast f r _ _ hr i (by omega)
    have h3 := h1.join h2
    have h4 := hc i hi
    have e : (swArg (.node cut l r) a b i).val = if f i (swArg l a ((a + b) / 2) i).val <
        f i (swArg r ((a + b) / 2 + 1) b i).val then (swArg r ((a + b) / 2 + 1) b i).val
        else (swArg l a ((a + b) / 2) i).val := by
      simp only [swArg, val_bind, val_ite]
      by_cases hh : i < cut
      · rw [ite_eq_left hh, ite_eq_right (fun h => by have := h4.2 h; omega)]
      · rw [ite_eq_right hh, ite_eq_left (h4.1 (by omega))]
    rw [e]; exact h3

/-- A change of the scores that is constant on the candidates of the tree keeps all switches right. -/
theorem SwOK.shift {f g : ℕ → ℕ → ℤ} {c : ℤ} : ∀ (T : SwTree) (a b : ℕ), SwOK f T a b →
    (∀ i k, a ≤ k → k ≤ b → g i k = f i k + c) → SwOK g T a b
  | .leaf, _, _, h, _ => h
  | .node cut l r, a, b, h, hg => by
    obtain ⟨hab, hl, hr, hc⟩ := h
    refine ⟨hab, SwOK.shift l _ _ hl fun i k h1 h2 => hg i k h1 (by omega),
      SwOK.shift r _ _ hr fun i k h1 h2 => hg i k (by omega) h2, fun i hi => ?_⟩
    have h1 := (swArg_isLeast f l _ _ hl i hi).1
    have h2 := (swArg_isLeast f r _ _ hr i (by omega)).1
    rw [hc i hi, hg i _ h1.1 (by omega), hg i _ (by omega) h2.2]
    omega

/-- The exchange property of the scores for the candidates `0, …, M`: a later start gains more from a later candidate. -/
def Mono (f : ℕ → ℕ → ℤ) (M : ℕ) : Prop :=
  ∀ i i' k k', i ≤ i' → i' ≤ k → k ≤ k' → k' ≤ M → f i k' + f i' k ≤ f i k + f i' k'

section Link

variable (cs : Array ℕ) (A B : Ker)

/-- The scores for the end number `j`. -/
def scoreF (j i k : ℕ) : ℤ := (swScore cs A B i k j).val

variable {cs A B} {M : ℕ}

theorem swLink_ok {j a b : ℕ} {l r : SwTree} (hm : Mono (scoreF cs A B j) M) (hab : a < b) (hb : b ≤ M)
    (hl : SwOK (scoreF cs A B j) l a ((a + b) / 2)) (hr : SwOK (scoreF cs A B j) r ((a + b) / 2 + 1) b) :
    SwOK (scoreF cs A B j) (swLink cs A B l r a b j).val a b := by
  set f := scoreF cs A B j with hf
  have hP : ∀ i, (swBeats cs A B l r a ((a + b) / 2) b j i).val =
      decide (f i (swArg l a ((a + b) / 2) i).val < f i (swArg r ((a + b) / 2 + 1) b i).val) := fun i => rfl
  have hv : (swLink cs A B l r a b j).val = .node
      (bsearch (fun i => (swBeats cs A B l r a ((a + b) / 2) b j i).val) 0 (a + 1)).1 l r := by
    simp only [swLink, val_bind, val_pure]
    rw [(TreeAlg.searchS_spec _ 0 (a + 1) ((Finset.range (a + 1)).sup fun i =>
      (swBeats cs A B l r a ((a + b) / 2) b j i).cost) (a + 1)
      (fun _ _ h => Finset.le_sup (f := fun i => (swBeats cs A B l r a ((a + b) / 2) b j i).cost)
        (Finset.mem_range.2 h)) (by omega)).1]
  have hmono : ∀ i i', 0 ≤ i → i ≤ i' → i' < a + 1 → (swBeats cs A B l r a ((a + b) / 2) b j i).val = true →
      (swBeats cs A B l r a ((a + b) / 2) b j i').val = true := fun i i' _ hii hi hp => by
    simp only [hP, decide_eq_true_eq] at hp ⊢
    obtain ⟨⟨a1, a2⟩, a3, -⟩ := swArg_isLeast f l _ _ hl i (by omega)
    obtain ⟨⟨b1, b2⟩, b3, -⟩ := swArg_isLeast f r _ _ hr i (by omega)
    obtain ⟨⟨a1', a2'⟩, a3', -⟩ := swArg_isLeast f l _ _ hl i' (by omega)
    obtain ⟨⟨b1', b2'⟩, b3', -⟩ := swArg_isLeast f r _ _ hr i' (by omega)
    have e1 := a3 _ a1' a2'
    have e2 := b3' _ b1 b2
    have e3 := hm i i' (swArg l a ((a + b) / 2) i').val (swArg r ((a + b) / 2 + 1) b i).val hii (by omega) (by omega)
      (by omega)
    omega
  obtain ⟨-, h2, h3, h4⟩ := bsearch_spec (fun i => (swBeats cs A B l r a ((a + b) / 2) b j i).val)
    (Nat.zero_le (a + 1)) hmono
  rw [hv]
  refine ⟨hab, hl, hr, fun i hi => ?_⟩
  rw [← decide_eq_true_eq (p := _ < _), ← hP]
  constructor
  · exact fun hc => hmono _ i (Nat.zero_le _) hc (by omega) (h3 (by omega))
  · intro hp
    by_contra hn
    rw [h4 i (Nat.zero_le _) (by omega)] at hp
    exact absurd hp (by simp)

theorem swBuild_ok {j : ℕ} (hm : Mono (scoreF cs A B j) M) : ∀ (n a b : ℕ), b - a ≤ n → a ≤ b → b ≤ M →
    SwOK (scoreF cs A B j) (swBuild cs A B j a b).val a b := by
  intro n
  induction n with
  | zero =>
    intro a b h1 h2 _
    rw [swBuild]
    simp only [show ¬ a < b by omega, ↓reduceIte, val_bind, val_pure]
    exact (by omega : a = b)
  | succ n ih =>
    intro a b h1 h2 h3
    rw [swBuild]
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte, val_bind]
      exact swLink_ok hm hab h3 (ih _ _ (by omega) (by omega) (by omega)) (ih _ _ (by omega) (by omega) h3)
    · simp only [hab, ↓reduceIte, val_bind, val_pure]
      exact (by omega : a = b)

/-- **Repair**: the new scores are the old ones plus one constant before the border `s`, one from `s` to before `e`, and one
from `e` on. -/
theorem swRepair_ok {j j' s e : ℕ} (hm : Mono (scoreF cs A B j') M) {c₁ c₂ c₃ : ℤ}
    (hD : ∀ i k, k ≤ M → scoreF cs A B j' i k = scoreF cs A B j i k + if k < s then c₁ else if k < e then c₂ else c₃)
    (hse : s ≤ e) :
    ∀ (T : SwTree) (a b : ℕ), b ≤ M → SwOK (scoreF cs A B j) T a b →
      SwOK (scoreF cs A B j') (swRepair cs A B j' s e T a b).val a b
  | .leaf, _, _, _, h => h
  | .node cut l r, a, b, hb, h => by
    have h0 := h
    obtain ⟨hab, hl, hr, hc⟩ := h
    simp only [swRepair, val_bind, val_ite, val_pure]
    split_ifs with hs
    · exact swLink_ok hm hab hb (swRepair_ok hm hD hse l _ _ (by omega) hl) (swRepair_ok hm hD hse r _ _ hb hr)
    · refine SwOK.shift (c := if a < s then c₁ else if a < e then c₂ else c₃) _ a b h0 fun i k h1 h2 => ?_
      rw [hD i k (by omega)]
      congr 1
      have q1 : k < s ↔ a < s := by omega
      have q2 : k < e ↔ a < e := by omega
      simp only [q1, q2]

end Link

end RangeLIS.Corridor
