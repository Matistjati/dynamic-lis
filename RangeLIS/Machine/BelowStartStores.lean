import RangeLIS.Machine.BelowStartPlace
import RangeLIS.Machine.BelowStartOwn

/-!
# Start of the n^(4/9) structure: tables and vectors with tags

The conditions of `StoreDefs.lean` and of the shelves (`RouteShelf.lean`). `Wd σ x`: the number is at most 2^50 `Far σ`, so sums of a few of them fit. The range of a store has to be of this kind, nothing is asked of its contents.

* `table_start`, `table_put`, `table_get`; `fill_safe`, `fillAll_safe`: enter the terms of a partition; `each_safe`, `climb_safe`.
* `shelf_put`, `shelf_fill`, `shelf_list`.
* `vec_start`; `vec_get`, `vec_add`: for a vector whose numbers are bounded (`Vec.Fits`, `SizeVec.lean`) and a function of first values that may be asked in the range (domain `D`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Store Steps WaveLIS BlocksSafe
open DynLIS.CubeBlock.K3 (mid)

variable {σ : Setting}

/-- Sums of a few such numbers fit. -/
def Wd (σ : Setting) (x : ℤ) : Prop := |x| ≤ 2 ^ 50 * Far σ

theorem Wd.of {x : ℤ} (h : |x| ≤ Far σ) : Wd σ x := by have := far_pos (σ := σ); unfold Wd; omega

theorem wd_top : 2 * (2 ^ 50 * Far σ) + 1 ≤ Top σ := by have := far_top σ; have := far_pos (σ := σ); omega

theorem mid_ok {a b : ℤ} (ha : Wd σ a) (hb : Wd σ b) : C.DynLIS.CubeBlock.K3.mid.Safe σ a b := mid_safe wd_top ha hb

theorem mid_wd {a b : ℤ} (ha : Wd σ a) (hb : Wd σ b) : Wd σ (mid a b) := mid_near ha hb

theorem wd_fit {x : ℤ} (h : |x| ≤ 2 ^ 60 * Far σ) : σ.fits x = true := fit_far (by have := far_pos (σ := σ); omega)

theorem nat_top {a : ℕ} (h : (a : ℤ) ≤ 2 ^ 60 * Far σ) : a ≤ 2 ^ (σ.L - 1) := by
  have h1 := far_top σ; have h2 := far_pos (σ := σ)
  have h3 : (a : ℤ) ≤ BlocksSafe.Top σ := by omega
  unfold BlocksSafe.Top at h3
  exact_mod_cast h3

theorem nat_fit {a : ℕ} (h : (a : ℤ) ≤ 2 ^ 60 * Far σ) : σ.fits a = true := wd_fit (by rwa [abs_of_nonneg (Int.natCast_nonneg a)])

theorem len_ok {α : Type} {l : List α} (h : (l.length : ℤ) ≤ 2 ^ 60 * Far σ) : C.RangeLIS.Steps.lenL.Safe σ α l := lenL_safe σ (nat_top h)

/-! ### Tables -/

section
variable {α : Type}

theorem table_start {lo hi : ℤ} (h1 : Wd σ lo) (h2 : Wd σ hi) : C.RangeLIS.BelowHalf.Store.Table.start.Safe σ α lo hi := by
  have ht := far_top σ; have hp := far_pos (σ := σ)
  unfold Wd at h1 h2
  rw [abs_le] at h1 h2
  exact ⟨wd_fit (by rw [abs_le]; omega), wide_safe (by omega)⟩

theorem arr_put {i : ℤ} {x : α} {d : ℕ} {a b : ℤ} {t : Store.Arr α} (ha : Wd σ a) (hb : Wd σ b) : C.RangeLIS.BelowHalf.Store.Arr.put.Safe σ α i x d a b t := by
  refine ⟨fun _ _ _ a b _ => Wd σ a ∧ Wd σ b, ⟨ha, hb⟩, ?_⟩
  rintro i x d a b t ⟨h1, h2⟩
  exact ⟨fun _ _ => mid_ok h1 h2, fun _ _ _ => ⟨h1, mid_wd h1 h2⟩, fun _ _ _ => mid_ok h1 h2, fun _ _ _ => ⟨mid_wd h1 h2, h2⟩, fun _ _ _ => mid_ok h1 h2⟩

theorem arr_look {i : ℤ} {a b : ℤ} {t : Store.Arr α} (ha : Wd σ a) (hb : Wd σ b) : C.RangeLIS.BelowHalf.Store.Arr.look.Safe σ α i t a b := by
  refine ⟨fun _ _ a b => Wd σ a ∧ Wd σ b, ⟨ha, hb⟩, ?_⟩
  rintro i t a b ⟨h1, h2⟩
  exact ⟨fun _ _ _ => mid_ok h1 h2, fun _ _ _ _ => ⟨h1, mid_wd h1 h2⟩, fun _ _ _ _ => mid_ok h1 h2, fun _ _ _ _ => ⟨mid_wd h1 h2, h2⟩, fun _ _ _ _ => mid_ok h1 h2⟩

/-- The range of a table. -/
def TabOk (σ : Setting) (T : Table α) : Prop := Wd σ T.lo ∧ Wd σ (T.hi + 1)

theorem table_new {lo hi : ℤ} (h1 : Wd σ lo) (h2 : Wd σ (hi + 1)) : TabOk σ (Table.start (α := α) lo hi).val := ⟨h1, h2⟩

theorem table_put {T : Table α} (h : TabOk σ T) (i : ℤ) (x : α) : C.RangeLIS.BelowHalf.Store.Table.put.Safe σ α T i x := by
  refine ⟨wd_fit ?_, arr_put h.1 h.2⟩
  have := h.2; have := far_pos (σ := σ); unfold Wd at *; omega

theorem table_put_ok {T : Table α} (h : TabOk σ T) (i : ℤ) (x : α) : TabOk σ (T.put i x).val := h

theorem table_get {T : Table α} (h : TabOk σ T) (i : ℤ) : C.RangeLIS.BelowHalf.Store.Table.get.Safe σ α T i := by
  refine ⟨wd_fit ?_, arr_look h.1 h.2⟩
  have := h.2; have := far_pos (σ := σ); unfold Wd at *; omega

/-- Enter all terms of a list. `D` is the condition of the program that makes one. -/
theorem fill_safe {f : Entry → Steps α} {D : Entry → Prop} {es : List Entry} {T : Table α} (h : TabOk σ T) (hD : ∀ e ∈ es, D e) : C.RangeLIS.BelowHalf.Piece.fill.Safe σ α f es T D := by
  refine ⟨fun es T => TabOk σ T ∧ ∀ e ∈ es, D e, ⟨h, hD⟩, ?_⟩
  rintro es T ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro x xs rfl; exact h2 x List.mem_cons_self
  · rintro x xs rfl _ _; exact table_put h1 _ _
  · rintro x xs rfl _ _ _ rfl; exact ⟨table_put_ok h1 _ _, fun e he => h2 e (List.mem_cons_of_mem _ he)⟩

theorem fill_ok {f : Entry → Steps α} : ∀ {es : List Entry} {T : Table α}, TabOk σ T → TabOk σ (Piece.fill f es T).val
  | [], _, h => h
  | e :: es, T, h => by
    simp only [Piece.fill, val_bind]
    exact fill_ok (es := es) (table_put_ok h _ _)

/-- Enter all terms of a partition. -/
theorem fillAll_safe {f : Entry → Steps α} {D : Entry → Prop} {p : Part} {T : Table α} (h : TabOk σ T) (hD : ∀ e ∈ p.entries, D e) : C.RangeLIS.BelowHalf.Piece.fillAll.Safe σ α f p T D := by
  refine ⟨fun p T => TabOk σ T ∧ ∀ e ∈ p.entries, D e, ⟨h, hD⟩, ?_⟩
  rintro p T ⟨h1, h2⟩
  have ok : ∀ (p : Part) (T : Table α), TabOk σ T → TabOk σ (Piece.fillAll f p T).val := by
    intro p
    induction p with
    | leaf e => intro T h; exact fill_ok h
    | node m es l r ihl ihr => intro T h; simp only [Piece.fillAll, val_bind]; exact ihr _ (ihl _ (fill_ok h))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro e rfl; exact fill_safe h1 fun x hx => h2 x (by simpa [Part.entries] using hx)
  · rintro m es l r rfl; exact fill_safe h1 fun x hx => h2 x (by simp [Part.entries, hx])
  · rintro m es l r rfl _ rfl; exact ⟨fill_ok h1, fun x hx => h2 x (by simp [Part.entries, hx])⟩
  · rintro m es l r rfl _ rfl _ rfl; exact ⟨ok _ _ (fill_ok h1), fun x hx => h2 x (by simp [Part.entries, hx])⟩

end

/-- An array of `d` values. -/
theorem each_safe {β : Type} {f : ℕ → Steps β} {D : ℕ → Prop} {d : ℕ} (hd : (d : ℤ) ≤ Far σ) (hD : ∀ k, k < d → D k) : C.RangeLIS.BelowHalf.Piece.each.Safe σ β d f D := by
  refine ⟨fun k r => k + r = d, by simp, ?_⟩
  have := far_pos (σ := σ)
  rintro k r h
  refine ⟨?_, ?_, ?_⟩ <;> rintro x rfl
  · exact hD k (by omega)
  · omega
  · exact wd_fit (by rw [abs_le]; push_cast; omega)

theorem climb_safe' {H f s k : ℕ} (hH : (H : ℤ) ≤ Far σ) (hf : (f + k : ℕ) ≤ Far σ) (hs : (s : ℤ) ≤ 2 * Far σ) : C.RangeLIS.BelowHalf.Piece.climb.Safe σ H f s k := by
  refine ⟨fun H f s k => (H : ℤ) ≤ Far σ ∧ ((f + k : ℕ) : ℤ) ≤ Far σ ∧ (s : ℤ) ≤ 2 * Far σ, ⟨hH, hf, hs⟩, ?_⟩
  have := far_pos (σ := σ)
  rintro H f s k ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> rintro x rfl h
  · push_cast at *; omega
  · exact wd_fit (by rw [abs_le]; push_cast at *; omega)
  · exact wd_fit (by rw [abs_le]; push_cast at *; omega)

/-! ### Shelves -/

theorem shelf_put {T : Route.Shelf} (h : TabOk σ T) (z : Point) (up : Bool) : C.RangeLIS.BelowHalf.Route.Shelf.put.Safe σ T z up := table_put h _ _

theorem shelf_ok {a b : ℤ} (h1 : Wd σ a) (h2 : Wd σ (b + 1)) : ∀ Z : List Point, TabOk σ (Route.Shelf.fill a b Z).val
  | [] => ⟨h1, h2⟩
  | _ :: Z => shelf_ok h1 h2 Z

theorem shelf_fill {a b : ℤ} (h1 : Wd σ a) (h2 : Wd σ (b + 1)) (h3 : Wd σ b) (Z : List Point) : C.RangeLIS.BelowHalf.Route.Shelf.fill.Safe σ a b Z := by
  refine ⟨fun a b _ => Wd σ a ∧ Wd σ (b + 1) ∧ Wd σ b, ⟨h1, h2, h3⟩, ?_⟩
  rintro a b Z ⟨h1, h2, h3⟩
  exact ⟨fun _ => table_start h1 h3, fun _ _ _ => ⟨h1, h2, h3⟩, fun _ _ _ _ e => shelf_put (e ▸ shelf_ok h1 h2 _) _ _⟩

theorem shelf_list {T : Route.Shelf} (h : TabOk σ T) : C.RangeLIS.BelowHalf.Route.Shelf.list.Safe σ T := by
  refine ⟨wd_fit ?_, ?_⟩
  · have := h.2; have := far_pos (σ := σ); unfold Wd at *; omega
  refine ⟨fun _ a b _ => Wd σ a ∧ Wd σ b, h, ?_⟩
  rintro t a b acc ⟨h1, h2⟩
  exact ⟨fun _ _ _ => ⟨mid_wd h1 h2, h2⟩, fun _ _ _ => mid_ok h1 h2, fun _ _ _ _ _ => ⟨h1, mid_wd h1 h2⟩, fun _ _ _ => mid_ok h1 h2⟩

/-! ### Vectors -/

theorem vec_start {lo hi : ℤ} (h1 : Wd σ lo) (h2 : Wd σ hi) : C.RangeLIS.BelowHalf.Store.Vec.start.Safe σ lo hi := table_start (α := ℤ) h1 h2

variable {C₀ O V : ℤ} {K : Cold} {D : ℤ → Prop} {E : ℤ → ℤ → Prop}

/-- A reading, for a node with bounded numbers (`Node.Fits`, seen from the tag sum `s`). -/
theorem node_read (hC : K.Small C₀) (hV : C₀ + O ≤ V) (hF : V + O ≤ 2 ^ 50 * Far σ) {i : ℤ} (hD : D i) {t : Node} {a b s : ℤ} (ha : Wd σ a) (hb : Wd σ b) (ht : t.Fits O V s) :
    C.RangeLIS.BelowHalf.Store.Node.read.Safe σ K i t a b D E := by
  refine ⟨fun i t a b => D i ∧ Wd σ a ∧ Wd σ b ∧ ∃ s, t.Fits O V s, ⟨hD, ha, hb, s, ht⟩, ?_⟩
  have hp := far_pos (σ := σ)
  rintro i t a b ⟨hD, h1, h2, s, h3⟩
  refine ⟨fun _ => hD, fun _ _ _ _ _ => mid_ok h1 h2, ?_, fun _ _ _ _ _ _ => mid_ok h1 h2, ?_, ?_, fun _ _ _ _ _ _ => mid_ok h1 h2, ?_⟩
  · rintro k m l r rfl _; exact ⟨hD, h1, mid_wd h1 h2, _, h3.2.2.1⟩
  · rintro k m l r rfl _ v rfl
    have e := Node.read_size hC hV i l a (mid a b) _ h3.2.2.1
    have e' := h3.1
    exact wd_fit (by rw [abs_le] at *; omega)
  · rintro k m l r rfl _; exact ⟨hD, mid_wd h1 h2, h2, _, h3.2.2.2⟩
  · rintro k m l r rfl _ v rfl
    have e := Node.read_size hC hV i r (mid a b) b _ h3.2.2.2
    have e' := h3.1
    exact wd_fit (by rw [abs_le] at *; omega)

theorem node_top (hE : ∀ l h, E l h) {t : Node} {a b : ℤ} (hb : Wd σ b) : C.RangeLIS.BelowHalf.Store.Node.top.Safe σ K t a b D E := by
  have hp := far_pos (σ := σ)
  exact ⟨fun _ => wd_fit (by unfold Wd at hb; rw [abs_le] at *; omega), fun _ => hE _ _⟩

theorem node_whole (hC : K.Small C₀) (hV : C₀ + O ≤ V) (hE : ∀ l h, E l h) {t : Node} {a b s c : ℤ} (hF : 2 * V + 2 * O + |c| ≤ 2 ^ 50 * Far σ) (hb : Wd σ b) (ht : t.Fits O V s) :
    C.RangeLIS.BelowHalf.Store.Node.whole.Safe σ K false c a b t D E := by
  have hp := far_pos (σ := σ)
  have o := ht.above
  have z := (abs_nonneg _).trans (hC.2 0 0)
  have c1 := neg_abs_le c; have c2 := le_abs_self c
  refine ⟨fun _ _ => wd_fit (by unfold Wd at hb; rw [abs_le] at *; omega), fun _ _ => hE _ _, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl m rfl
    have := hC.2 a (b - 1)
    exact wd_fit (by rw [abs_le] at *; omega)
  · rintro _ v rfl; have := ht.2; exact wd_fit (by rw [abs_le] at *; omega)
  · rintro _ k m l r rfl; have := ht.2.2.1.above; exact wd_fit (by rw [abs_le] at *; omega)
  · rintro _ k m l r rfl; have := ht.2.1; exact wd_fit (by rw [abs_le] at *; omega)

/-- An addition on any interval. -/
theorem node_edit (hC : K.Small C₀) (hV : C₀ + O ≤ V) (hE : ∀ l h, E l h) {l h c : ℤ} (hF : 2 * V + 2 * O + 2 * |c| ≤ 2 ^ 50 * Far σ) (hh : Wd σ h) {d : ℕ} {a b s : ℤ} {t : Node} (ha : Wd σ a) (hb : Wd σ b)
    (ht : t.Fits O V s) : C.RangeLIS.BelowHalf.Store.Node.edit.Safe σ K false l h d c a b t D E := by
  refine ⟨fun set _ h _ c' a b t => set = false ∧ Wd σ h ∧ c' = c ∧ Wd σ a ∧ Wd σ b ∧ ∃ s, t.Fits O V s, ⟨rfl, hh, rfl, ha, hb, s, ht⟩, ?_⟩
  have hp := far_pos (σ := σ)
  have c0 := abs_nonneg c
  rintro set l h d c' a b t ⟨rfl, hh, rfl, h1, h2, s, h3⟩
  have m1 := mid_ok h1 h2
  have m2 := mid_wd h1 h2
  obtain ⟨hl, hr⟩ := Node.tagOf_fits h3
  have w := node_whole (D := D) (a := a) (c := c') hC hV hE (by omega) h2 h3
  refine ⟨fun _ _ => w, fun _ _ _ => wd_fit (by unfold Wd at hh; rw [abs_le] at *; omega), fun _ _ _ _ => w, fun _ _ _ _ => ⟨rfl, hh, rfl, h1, m2, _, hl⟩, fun _ _ _ _ e => absurd e (by simp),
    fun _ _ _ _ => m1, fun _ _ _ _ => ⟨rfl, hh, rfl, m2, h2, _, hr⟩, fun _ _ _ _ e => absurd e (by simp), fun _ _ _ _ => m1, fun _ _ _ _ => m1, fun _ _ _ _ _ _ => node_top hE m2, fun _ _ _ _ => m1,
    fun _ _ _ _ _ _ => node_top hE h2, ?_⟩
  rintro d rfl _ _ x rfl y rfl u rfl v rfl
  have x1 := Node.edit_add hC hV l h c' d a (mid a b) _ _ hl
  have x2 := Node.edit_add hC hV l h c' d (mid a b) b _ _ hr
  have y1 := Node.top_size hC (by omega) x1 a (mid a b)
  have y2 := Node.top_size hC (by omega) x2 (mid a b) b
  have o := h3.above
  exact wd_fit (by rw [abs_le] at o y1 y2 ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at *; omega)

/-- **A reading**, at any place. -/
theorem vec_get (hC : K.Small C₀) (hV : C₀ + O ≤ V) (hF : V + O ≤ 2 ^ 50 * Far σ) {v : Vec} {i : ℤ} (hD : D i) (h1 : Wd σ v.lo) (h2 : Wd σ (v.hi + 1)) (ht : v.t.Fits O V 0) :
    C.RangeLIS.BelowHalf.Store.Vec.get.Safe σ K v i D E := by
  have hp := far_pos (σ := σ)
  exact ⟨wd_fit (by unfold Wd at h2; omega), node_read hC hV hF hD h1 h2 ht⟩

/-- **An addition**, on any interval. -/
theorem vec_add (hC : K.Small C₀) (hV : C₀ + O ≤ V) (hE : ∀ l h, E l h) {v : Vec} {l h c : ℤ} (hF : 2 * V + 2 * O + 2 * |c| ≤ 2 ^ 50 * Far σ) (hh : Wd σ h) (h1 : Wd σ v.lo) (h2 : Wd σ (v.hi + 1))
    (ht : v.t.Fits O V 0) : C.RangeLIS.BelowHalf.Store.Vec.add.Safe σ K v l h c D E := by
  have hp := far_pos (σ := σ)
  exact ⟨wd_fit (by unfold Wd at h2; omega), node_edit hC hV hE hF hh h1 h2 ht⟩

end RangeLIS.Machine.BelowStart
