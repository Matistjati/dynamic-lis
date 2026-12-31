module

public import RangeLIS.CubeOuter.SizeTree
public import RangeLIS.CubeOuter.SizeMade

/-!
# The numbers in one layer and in one short window (`Layer*.lean` and `Short*.lean`)

For **every** reader of the profile, also a wrong one. `Nums B s`: the numbers of the layer `s` outside its leg index are at most `B`; `NumsS` the same
for a short window. Each operation keeps this; what it needs is that the points, values and pivots that it is given are at most `B`, and that `B` is at
least the number of pivots (`nums` are the numbers of the pivots). What a layer or a short window computes from the profile and from the index (the
values of `Found`, the entries of the row trees) is only compared and is never stored; its size is in `SizeAsk.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS RangeLIS RangeLIS.Steps CubeBlock

variable {σ : Type} {B : ℤ} {f g : σ → Prop}

/-- The numbers of a layer outside its leg index. -/
abbrev Nums (B : ℤ) (s : Layer σ RowTree) : Prop := layer B (fun _ => True) s

/-- The numbers of a short window outside its index. -/
abbrev NumsS (B : ℤ) (s : ShortPart σ RowTree) : Prop := shortPart B (fun _ => True) s

theorem layer_iff {s : Layer σ RowTree} : layer B f s ↔ f s.front.legs ∧ Nums B s :=
  ⟨fun h => ⟨h.1.1, ⟨trivial, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.1, h.2.1.2⟩, h.2.2⟩⟩

theorem shortPart_iff {s : ShortPart σ RowTree} : shortPart B f s ↔ f s.s ∧ NumsS B s :=
  ⟨fun h => ⟨h.1, trivial, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-! ### Lists -/

theorem insert_mem {y : ℤ} : ∀ {l : List ℤ} {v : ℤ}, v ∈ (O3.insertS y l).val → v = y ∨ v ∈ l
  | [], v, h => Or.inl (List.mem_singleton.1 h)
  | x :: l, v, h => by
    simp only [O3.insertS, val_bind, val_ite, val_pure] at h
    split_ifs at h
    · exact List.mem_cons.1 h
    · exact Or.inr h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact (insert_mem h).imp_right (List.mem_cons_of_mem _)

theorem insert_mem' {y : ℤ} : ∀ {l : List ℤ} {v : ℤ}, v ∈ (O4.insertS y l).val → v = y ∨ v ∈ l
  | [], v, h => Or.inl (List.mem_singleton.1 h)
  | x :: l, v, h => by
    simp only [O4.insertS, val_bind, val_ite, val_pure] at h
    split_ifs at h
    · exact List.mem_cons.1 h
    · exact Or.inr h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact (insert_mem' h).imp_right (List.mem_cons_of_mem _)

theorem mem_upto : ∀ {n : ℕ} {i v : ℤ}, v ∈ (O3.upto n i).val → i ≤ v ∧ v < i + n
  | 0, i, v, h => absurd h List.not_mem_nil
  | n + 1, i, v, h => by
    simp only [O3.upto, val_bind, val_pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · push_cast; omega
    · have := mem_upto h; push_cast; omega

theorem arr1 {a : Array ℤ} (h : ∀ v ∈ a, |v| ≤ B) : ∀ x ∈ [a], ∀ c ∈ x, |c| ≤ B := fun x hx => by
  rw [List.mem_singleton.1 hx]; exact h

theorem arr2 {a b : Array ℤ} (h : ∀ v ∈ a, |v| ≤ B) (h' : ∀ v ∈ b, |v| ≤ B) : ∀ x ∈ [a, b], ∀ c ∈ x, |c| ≤ B := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · rw [List.mem_singleton.1 hx]; exact h'

theorem toArr {l : List ℤ} (h : ∀ v ∈ l, |v| ≤ B) : ∀ v ∈ l.toArray, |v| ≤ B := fun v hv => h v (List.mem_toArray.1 hv)

/-! ### A layer -/

section Layers

variable {O : LegOps σ} {d d' : ℤ → Steps ℤ} {s : Layer σ RowTree}

theorem layer_build (h0 : 0 ≤ B) (w : Win) (pts : List Point) {vals : List ℤ} {ps : List Point} (hv : ∀ v ∈ vals, |v| ≤ B)
    (hp : ∀ p ∈ ps, pt B p) (hn : (ps.length : ℤ) ≤ B) : let s := ((layerOps O treeOps).build d w pts vals ps).val
    s.front.legs = (O.build w pts ps).val ∧ s.front.ps = ps.toArray ∧ Nums B s := by
  have nums : ∀ v ∈ (O3.upto ps.toArray.size 0).val, |v| ≤ B := fun v h => by
    have := mem_upto h
    rw [List.size_toArray] at this
    exact abs_le.2 ⟨by omega, by omega⟩
  have none' : ∀ v ∈ (#[] : Array ℤ), |v| ≤ B := fun v h => absurd h (Array.not_mem_empty v)
  refine ⟨rfl, rfl, ?_⟩
  have a1 := fun e => build_row (e := e) h0 (arr1 (toArr nums)) hv
  have a2 := fun e => build_row (e := e) (rows := []) h0 (arr1 (toArr nums)) fun v h => absurd h List.not_mem_nil
  have a3 := fun e => build_row (e := e) h0 (arr2 (toArr hv) none') nums
  exact ⟨⟨trivial, fun p h => hp p (List.mem_toArray.1 h), a1 _, a2 _⟩, nums, toArr nums, toArr hv, fun v h => absurd h List.not_mem_nil, none', a3 _⟩

theorem layer_shift (h0 : 0 ≤ B) (I : Jump) (h : Nums B s) : let s' := ((layerOps O treeOps).shift d d' I s).val
    s'.front.legs = s.front.legs ∧ s'.front.ps = s.front.ps ∧ Nums B s' := by
  obtain ⟨⟨_, h1, h2, h3⟩, h4, h5, h6, h7, h8, h9⟩ := h
  intro s'
  have es : s' = (O3.shift O treeOps d d' I s).val := rfl
  simp only [O3.shift, val_bind, val_ite, val_pure] at es
  split_ifs at es <;> rw [es] <;> first
    | exact ⟨rfl, rfl, ⟨trivial, h1, h2, h3⟩, h4, h5, h6, h7, h8, h9⟩
    | exact ⟨rfl, rfl, ⟨trivial, h1, repair_row h0 (arr1 h5) _ h2, repair_row h0 (arr1 h5) _ h3⟩, h4, h5, h6, h7, h8, repair_row h0 (arr2 h6 h8) _ h9⟩

theorem layer_admit (h0 : 0 ≤ B) {y : ℤ} (hy : |y| ≤ B) (h : Nums B s) : let s' := ((layerOps O treeOps).admit d y s).val
    s'.front.legs = s.front.legs ∧ s'.front.ps = s.front.ps ∧ Nums B s' := by
  obtain ⟨⟨_, h1, h2, h3⟩, h4, h5, h6, h7, h8, h9⟩ := h
  have news : ∀ v ∈ (O3.insertS y s.news).val, |v| ≤ B := fun v hv => (insert_mem hv).elim (fun e => e ▸ hy) (h7 v)
  exact ⟨rfl, rfl, ⟨trivial, h1, h2, build_row h0 (arr1 h5) news⟩, h4, h5, h6, news, toArr news, h9⟩

theorem layer_event (h0 : 0 ≤ B) (z : Point) (add : Bool) (h : Nums B s) : let e := ((layerOps O treeOps).event d z add s).val
    (e.1.front.legs = (O.event s.front.legs z add).val.1 ∧ e.1.front.ps = s.front.ps ∧ Nums B e.1) ∧
      e.2.1.front.legs = (O.event s.front.legs z add).val.2.1 ∧ e.2.1.front.ps = s.front.ps ∧ Nums B e.2.1 := by
  obtain ⟨⟨_, h1, h2, h3⟩, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨rfl, rfl, ⟨trivial, h1, h2, h3⟩, h4, h5, h6, h7, h8, h9⟩, rfl, rfl,
    ⟨trivial, h1, repair_row h0 (arr1 h5) _ h2, build_row h0 (arr1 h5) h7⟩, h4, h5, h6, h7, h8, build_row h0 (arr2 h6 h8) h4⟩

end Layers

/-! ### A short window -/

section Shorts

variable {O : ShortOps σ} {d d' : ℤ → Steps ℤ} {s : ShortPart σ RowTree}

theorem short_build (h0 : 0 ≤ B) (w : Win) (pts : List Point) {vals : List ℤ} (ps : List Point) (hv : ∀ v ∈ vals, |v| ≤ B) :
    let s := ((shortPartOps O treeOps).build d w pts vals ps).val; s.s = (O.build w pts).val ∧ NumsS B s := by
  have none' : ∀ v ∈ (#[] : Array ℤ), |v| ≤ B := fun v h => absurd h (Array.not_mem_empty v)
  exact ⟨rfl, trivial, hv, toArr hv, fun v h => absurd h List.not_mem_nil, none', build_row h0 (arr2 (toArr hv) none') hv,
    build_row h0 (arr2 (toArr hv) none') fun v h => absurd h List.not_mem_nil⟩

theorem short_shift (h0 : 0 ≤ B) (I : Jump) (h : NumsS B s) : let s' := ((shortPartOps O treeOps).shift d d' I s).val
    s'.s = s.s ∧ NumsS B s' := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨rfl, trivial, h1, h2, h3, h4, repair_row h0 (arr2 h2 h4) _ h5, repair_row h0 (arr2 h2 h4) _ h6⟩

theorem short_admit (h0 : 0 ≤ B) {y : ℤ} (hy : |y| ≤ B) (h : NumsS B s) : let s' := ((shortPartOps O treeOps).admit d y s).val
    s'.s = s.s ∧ NumsS B s' := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := h
  have news : ∀ v ∈ (O4.insertS y s.news).val, |v| ≤ B := fun v hv => (insert_mem' hv).elim (fun e => e ▸ hy) (h3 v)
  exact ⟨rfl, trivial, h1, h2, news, toArr news, h5, build_row h0 (arr2 h2 (toArr news)) news⟩

theorem mend_row (h0 : 0 ≤ B) (g : σ) (ms : List ℤ) (h : NumsS B s) : rowTree B (O4.mend O treeOps d g ms s).val := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := h
  simp only [O4.mend, val_bind, val_ite]
  split_ifs
  · exact repair_row h0 (arr2 h2 h4) _ h5
  · exact build_row h0 (arr2 h2 h4) h1

theorem short_event (h0 : 0 ≤ B) (z : Point) (add : Bool) (h : NumsS B s) : let e := ((shortPartOps O treeOps).event d z add s).val
    (e.1.s = (O.event s.s z add).val.1 ∧ NumsS B e.1) ∧ e.2.1.s = (O.event s.s z add).val.2.1 ∧ NumsS B e.2.1 := by
  have m := fun g ms => mend_row (O := O) (d := d) h0 g ms h
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨⟨rfl, trivial, h1, h2, h3, h4, h5, h6⟩, rfl, trivial, h1, h2, h3, h4, m _ _, build_row h0 (arr2 h2 h4) h3⟩

end Shorts

end DynLIS.CubeOuter.Words
