import RangeLIS.PaperText.CTimeInit

/-! # Time, 34a: the search tree

`treeDict`: the weight-balanced trees of the library (`Ordnode ℤ` of Mathlib with counted operations, `RangeLIS/SqrtAlgDefs.lean`) are a `Dict`: every operation takes `O(log Y)` steps and
copies one path. So `Dict` is no hypothesis of the final theorem. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS RangeLIS.SqrtAlg

/-- The price of one operation in a tree with at most `Y+2` elements. -/
def dictCost (Y : ℕ) : ℕ := 3 * Nat.log 2 (Y + 3) + 11

/-- The tree `d` is balanced and holds the set `t`. -/
def TreeRep (Y : ℕ) (t : Finset ℕ) (d : Ordnode ℤ) : Prop := Ordnode.Valid d ∧ tset d = t.image (fun x : ℕ => (x : ℤ)) ∧ ∀ x ∈ t, x ≤ Y + 1

variable {Y : ℕ} {t : Finset ℕ} {d : Ordnode ℤ}

theorem TreeRep.size (h : TreeRep Y t d) : Ordnode.size d = #t := by
  rw [size_eq_card h.1, h.2.1, card_image_of_injective _ Nat.cast_injective]

theorem TreeRep.hgt (h : TreeRep Y t d) : hgt d + 3 ≤ dictCost Y := by
  have : #t ≤ Y + 2 := (card_le_card fun x hx => mem_range.2 (Nat.lt_succ_of_le (h.2.2 x hx))).trans (card_range _).le
  have := hgt_le_of_size h.1 (L := Y + 2) (by rw [h.size]; exact this)
  unfold dictCost; exact Nat.add_le_add_right this 3

theorem mem_cast {t : Finset ℕ} {x : ℕ} : (x : ℤ) ∈ t.image (fun x : ℕ => (x : ℤ)) ↔ x ∈ t :=
  ⟨fun h => by obtain ⟨y, hy, e⟩ := mem_image.1 h; exact (Nat.cast_injective e) ▸ hy, fun h => mem_image_of_mem _ h⟩

theorem TreeRep.insert (h : TreeRep Y t d) {x : ℕ} (hx : x ≤ Y + 1) : TreeRep Y (insert x t) (insertS x d).val ∧ (insertS x d).cost ≤ dictCost Y := by
  have e : (insertS x d).val = Ordnode.insert (x : ℤ) d := by rw [insertS_eq, val_ofPair, insertC_fst]
  have c1 := insertC_cost x d
  have c2 := h.hgt
  refine ⟨⟨by rw [e]; exact Ordnode.insert.valid _ h.1, by rw [e, tset_insert h.1, h.2.1, image_insert], fun y hy => ?_⟩, by rw [insertS_eq, cost_ofPair]; omega⟩
  rcases mem_insert.1 hy with rfl | hy
  · exact hx
  · exact h.2.2 y hy

theorem TreeRep.erase (h : TreeRep Y t d) (x : ℕ) : TreeRep Y (t.erase x) (eraseS x d).val ∧ (eraseS x d).cost ≤ dictCost Y := by
  obtain ⟨e1, e2⟩ := eraseS_spec x d
  rw [eraseC_fst] at e1
  have c1 := eraseC_cost x d
  have c2 := h.hgt
  refine ⟨⟨by rw [e1]; exact Ordnode.erase.valid _ h.1, ?_, fun y hy => h.2.2 y (mem_of_mem_erase hy)⟩, by omega⟩
  rw [e1, tset_erase h.1, h.2.1]
  ext z; simp only [mem_erase, mem_image]
  constructor
  · rintro ⟨h1, y, hy, rfl⟩; exact ⟨y, ⟨fun e => h1 (by rw [e]), hy⟩, rfl⟩
  · rintro ⟨y, ⟨h1, hy⟩, rfl⟩; exact ⟨fun e => h1 (Nat.cast_injective e), y, hy, rfl⟩

/-- The next larger element. -/
def nextT (d : Ordnode ℤ) (x : ℕ) : Steps (Option ℕ) := do
  let r ← succS ((x : ℤ) + 1) d ⊤
  match r with
  | ⊤ => return none
  | (z : ℤ) => return some z.toNat

theorem TreeRep.next (h : TreeRep Y t d) (x : ℕ) : IsNext t x (nextT d x).val ∧ (nextT d x).cost ≤ dictCost Y := by
  have e : (succS ((x : ℤ) + 1) d ⊤).val = succ (tset d) ((x : ℤ) + 1) := by rw [succS_eq, val_ofPair, succC_eq h.1]
  have c1 : (succS ((x : ℤ) + 1) d ⊤).cost ≤ dictCost Y := by
    have := succC_cost ((x : ℤ) + 1) d ⊤; have := h.hgt; rw [succS_eq, cost_ofPair]; omega
  unfold nextT
  simp only [val_bind, cost_bind]
  rw [h.2.1] at e
  cases hs : (succS ((x : ℤ) + 1) d ⊤).val with
  | top =>
    rw [e] at hs
    refine ⟨⟨fun w hw => (Option.some_ne_none w hw.symm).elim, fun _ y hy => ?_⟩, by exact c1⟩
    have hs' : ((t.image fun x : ℕ => (x : ℤ)).filter ((x : ℤ) + 1 ≤ ·)) = ∅ := Finset.min_eq_top.1 hs
    by_contra hne
    have : (y : ℤ) ∈ (t.image fun x : ℕ => (x : ℤ)).filter ((x : ℤ) + 1 ≤ ·) := mem_filter.2 ⟨mem_cast.2 hy, by omega⟩
    rw [hs'] at this; exact absurd this (notMem_empty _)
  | coe z =>
    rw [e] at hs
    have hs' : ((t.image fun x : ℕ => (x : ℤ)).filter ((x : ℤ) + 1 ≤ ·)).min = (z : WithTop ℤ) := hs
    obtain ⟨m1, m2⟩ := mem_filter.1 (Finset.mem_of_min hs')
    obtain ⟨w, hw, rfl⟩ := mem_image.1 m1
    refine ⟨⟨fun v hv => ?_, fun hn => (Option.some_ne_none _ hn).elim⟩, by exact c1⟩
    have hv' : v = w := by
      have : (some ((w : ℕ) : ℤ).toNat) = some v := hv
      rw [Int.toNat_natCast] at this; exact (Option.some.inj this).symm
    subst hv'
    refine ⟨hw, by omega, fun y hy hxy => ?_⟩
    have := Finset.min_le_of_eq (mem_filter.2 ⟨mem_cast.2 hy, by omega⟩) hs'
    exact_mod_cast this

/-- **The search tree of the library is a `Dict`**, with `O(log Y)` steps for an operation. -/
def treeDict (Y : ℕ) {τ : ℕ} (hτ : dictCost Y ≤ τ) : Dict Y τ where
  δ := Ordnode ℤ
  nil := .nil
  rep := TreeRep Y
  rank d z := do
    let q ← rankS z d
    return (q : ℤ)
  mem d x := memS x d
  ins d x := insertS x d
  del d x := eraseS x d
  size d := do tick; return Ordnode.size d
  next d x := nextT d x
  nil_ok := ⟨Ordnode.valid_nil, by simp [tset_nil], fun _ h => absurd h (notMem_empty _)⟩
  rank_ok := fun {t d} h z _ => by
    have c1 := rankC_cost z d
    have c2 := TreeRep.hgt h
    simp only [val_bind, cost_bind, val_pure, cost_pure, rankS_eq, val_ofPair, cost_ofPair]
    refine ⟨?_, by omega⟩
    rw [rankC_fst h.1, h.2.1]
    have : (t.image fun x : ℕ => (x : ℤ)).filter (· ≤ (z : ℤ)) = (t.filter (· ≤ z)).image fun x : ℕ => (x : ℤ) := by
      ext w; simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h2⟩; exact ⟨y, ⟨hy, by exact_mod_cast h2⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h2⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by exact_mod_cast h2⟩
    rw [this, card_image_of_injective _ Nat.cast_injective]; rfl
  mem_ok := fun {t d} h x _ => by
    have c1 := memS_cost x d
    have c2 := TreeRep.hgt h
    exact ⟨(memS_val x h.1.ord).trans (by rw [h.2.1]; exact mem_cast), by omega⟩
  ins_ok := fun h _ hx => ⟨(TreeRep.insert h hx).1, (TreeRep.insert h hx).2.trans hτ⟩
  del_ok := fun h x _ => ⟨(TreeRep.erase h x).1, (TreeRep.erase h x).2.trans hτ⟩
  size_ok := fun {t d} h => by
    simp only [val_bind, cost_bind, val_pure, cost_pure, cost_tick]
    exact ⟨TreeRep.size h, le_trans (by unfold dictCost; omega) hτ⟩
  next_ok := fun h x _ => ⟨(TreeRep.next h x).1, (TreeRep.next h x).2.trans hτ⟩

end RangeLIS.PaperText.Cube
