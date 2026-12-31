module

public import RangeLIS.BelowHalf.SizeRoute

/-!
# The size of the numbers in the waves of a family

If the pieces return only intervals with ends of at most `b` (`Waves`), for names with at most `k` changes, then the same holds for every wave that one edit of a family returns
(**`edit_waves`**, **`push_waves`**): a wave after a piece is the answer of that piece, so the bound is the same after any number of pieces.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

/-- Both ends are at most `b`. -/
def Wave.Near (b : ℤ) (e : Wave) : Prop := |e.lo| ≤ b ∧ |e.hi| ≤ b

theorem none_near {b : ℤ} (hb : 1 ≤ b) : Wave.none.Near b := ⟨by simpa [Wave.none] using hb, by simp [Wave.none]; omega⟩

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {k r₀ : ℕ} {H b : ℤ}

/-- **The answers of the pieces**, for names with at most `k` changes. -/
structure Waves (K : Kit ρ γ τ ν) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (T : ℕ → τ → Prop) (b : ℤ) (k : ℕ) : Prop where
  pos : 1 ≤ b
  shift : ∀ {j g v} e, G j g → N k v → (K.shift g v e).val.2.Near b
  apply : ∀ {j t v}, T j t → N k v → (K.apply t v).val.2.Near b

variable (A : Waves K N G T b k)
include A

theorem wave_near : ∀ (cs : List (Cell ρ γ ν)) (o : ρ) (e : Wave), e.Near b → (∀ c ∈ cs, CellK P N G H k c) → (wave K e cs o).val.2.Near b
  | [], o, e, he, _ => he
  | c :: cs, o, e, he, h => by
    have hc := h c List.mem_cons_self
    simp only [wave, val_bind, val_ite]
    split_ifs
    · exact wave_near cs o _ (A.shift e hc.2.2.1 hc.2.1) fun c hc => h c (List.mem_cons_of_mem _ hc)
    · exact he

theorem editAt_near (x : ℤ) (g : γ) {t : τ} {j : ℕ} (ht : T j t) : ∀ (cs : List (Cell ρ γ ν)) (o : ρ), (∀ c ∈ cs, CellK P N G H k c) → (editAt K x g t cs o).val.2.Near b
  | [], o, _ => none_near A.pos
  | c :: cs, o, h => by
    have hc := h c List.mem_cons_self
    have h' := fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [editAt, val_bind, val_ite]
    split_ifs
    · exact editAt_near x g ht cs o h'
    · exact wave_near A cs o _ (A.apply ht hc.2.1) h'

theorem headW_near {es : List Wave} (h : ∀ e ∈ es, e.Near b) : (headW es).1.Near b ∧ ∀ e ∈ (headW es).2, e.Near b := by
  cases es with
  | nil => exact ⟨none_near A.pos, by simp [headW]⟩
  | cons e es => exact ⟨h e List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem editLines_near (x a c : ℤ) (g : γ) {t : τ} {j : ℕ} (ht : T j t) : ∀ (Ls : List (Line ρ γ ν)) (es : List Wave), (∀ e ∈ es, e.Near b) → (∀ L ∈ Ls, LineK P N G H k L) →
    ∀ e ∈ (editLines K x a c g t es Ls).val.2, e.Near b
  | [], es, _, _, e, h => by simp [editLines] at h
  | L :: Ls, es, he, hL, e, h => by
    have h0 := (hL L List.mem_cons_self).1.1
    have ih := fun es he => editLines_near x a c g ht Ls es he fun L h => hL L (List.mem_cons_of_mem _ h)
    obtain ⟨a1, a2⟩ := headW_near A he
    simp only [editLines, val_bind, val_ite] at h
    split_ifs at h <;> rcases List.mem_cons.1 h with rfl | h
    · exact editAt_near A x g ht _ _ h0
    · exact ih es he e h
    · exact wave_near A _ _ _ a1 h0
    · exact ih _ a2 e h
    · exact none_near A.pos
    · exact ih es he e h

variable {m : ℕ} (M : Meter K P N G T H r₀ m)
include M

/-- **The waves of one edit of a family.** -/
theorem edit_waves {F : Family ρ γ ν} (h : FamK P N G H r₀ k F) {z : Point} (hz : |z.2| ≤ H) (up : Bool) {es : List Wave} (he : ∀ e ∈ es, e.Near b) : ∀ e ∈ (F.edit K z up es).val.2.2, e.Near b := by
  obtain ⟨-, h2⟩ := editSlabs_count M hz up F.slabs h.slabs
  simp only [Family.edit, val_bind]
  cases hs : (editSlabs K z up F.slabs).val.2 with
  | none => simp
  | some e => exact editLines_near A z.1 e.1.1 e.1.2 e.2.1 (h2 e hs).2 F.lines es he h.lines

theorem push_waves {F : Family ρ γ ν} (h : FamK P N G H r₀ k F) (d : ℕ) {z : Point} (hz : |z.2| ≤ H) (up : Bool) {es : List Wave} (he : ∀ e ∈ es, e.Near b) : ∀ e ∈ (F.push K d z up es).val.2, e.Near b :=
  edit_waves A M h hz up he

end RangeLIS.BelowHalf.Route
