import RangeLIS.Short.AdvanceCold

/-!
# Short proof: right records of a term

**Paper:** `lem:advance`: "the live maxima of the terms that stay".  A record (`TRec`) is right in three respects, which change at different moments:

| | here |
|---|---|
| sizes, first name; never changes | `TRec.Fits` |
| the versions of one name `i`, for the weights `N` and the scores of the date `D` | `TRec.At` |
| (D3), the two structures of lem:one-column of each layer, for the date `D` | `TRec.Cols` |

All three depend on the view of the term only through its rectangle and its pivots (`Stays`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve
open RangeLIS.Curve.Ind (Truth)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf (Dual.Base Dual.Roots)
open Pass (mx)

/-- **The stored numbers of a cell**, without its functions: the versions, the first name (near `x`), the number of digits. -/
structure Cel.Sz (K : Cel) (a : ℕ) (x : ℤ) : Prop where
  first : |K.i₀ - x| ≤ a
  digits : K.d ≤ a
  got : K.got.All (Sm a)

theorem Cel.Sz.later {K : Cel} {a a' : ℕ} {x : ℤ} (h : K.Sz a x) (l : a ≤ a') : K.Sz a' x := ⟨h.first.trans (by exact_mod_cast l), h.digits.trans l, h.got.imp fun _ q => q.mono l⟩

def LRec.Sz (R : LRec) (a : ℕ) (x : ℤ) : Prop := R.one.Sz a x ∧ R.two.Sz a x
theorem LRec.Sz.later {R : LRec} {a a' : ℕ} {x : ℤ} (h : R.Sz a x) (l : a ≤ a') : R.Sz a' x := ⟨h.1.later l, h.2.later l⟩

/-- The same for a record, right or not: also those of terms that are no longer used. -/
def TRec.Sz (a : ℕ) (x : ℤ) : TRec → Prop
  | .ord K => K.Sz a x
  | .high Rs => ∀ R ∈ Rs, R.Sz a x

theorem TRec.Sz.later {r : TRec} {a a' : ℕ} {x : ℤ} (h : r.Sz a x) (l : a ≤ a') : r.Sz a' x := by
  cases r with
  | ord K => exact Cel.Sz.later h l
  | high Rs => exact fun R hR => (h R hR).later l

namespace LRec
variable (R : LRec) (n κ a : ℕ) (t : Pass.Term) (W : ℤ)

structure Fits (i₀ i₁ : ℤ) : Prop where
  one : R.one.Fits n κ a t.X₀ t.X₁ 1 W i₁ ∧ R.one.i₀ = i₀
  two : R.two.Fits n κ a 1 W t.C₀ t.C₁ i₁ ∧ R.two.i₀ = i₀

/-- The versions of the name `i` for the weights `N` of the sites and the legs `A`, `C`. -/
def At (i : ℤ) (N : ℤ → ℤ) (A C : Mat) : Prop := R.one.At κ a t.X₀ t.X₁ 1 W i N A ∧ R.two.At κ a 1 W t.C₀ t.C₁ i (fun p => mx t.X₀ t.X₁ fun x => N x + A x p) C

def Cols (A C : Mat) : Prop := ∀ x, t.Site x → Picks (R.lo x) (fun p => A x p + C p t.C₀) κ 1 W ∧ Picks (R.hi x) (fun p => A x p + C p t.C₁) κ 1 W

variable {R n κ a t W}

theorem At.congr {i : ℤ} {N N' : ℤ → ℤ} {A C A' C' : Mat} (hX : t.X₀ ≤ t.X₁) (h : R.At κ a t W i N A C) (eN : ∀ x, t.X₀ ≤ x → x ≤ t.X₁ → N' x = N x) (eA : ∀ x p, (full t.X₀ t.X₁ 1 W).Feas x p → A' x p = A x p)
    (eC : ∀ p z, (full 1 W t.C₀ t.C₁).Feas p z → C' p z = C p z) : R.At κ a t W i N' A' C' :=
  ⟨h.1.congr eN eA, h.2.congr (fun p p1 p2 => Pass.mx_congr hX fun x x1 x2 => by rw [eN x x1 x2, eA x p (feas_full.2 ⟨⟨x1, x2⟩, p1, p2⟩)]) eC⟩
end LRec

namespace TRec

/-- The sizes of a record. -/
def Fits (r : TRec) (n κ a : ℕ) (τ : TermView) (i₀ i₁ : ℤ) : Prop := match τ.body, r with
  | .ord _, .ord K => (K.Fits n κ a τ.box.X₀ τ.box.X₁ τ.box.C₀ τ.box.C₁ i₁ ∧ K.i₀ = i₀) ∧ K.Sz a i₁
  | .high ls, .high Rs => List.Forall₂ (fun (l : LayerView) R => R.Sz a i₁ ∧ (1 ≤ l.ps.size → LRec.Fits R n κ a τ.box l.W i₀ i₁)) ls Rs
  | _, _ => False

/-- The versions of the name `i`. -/
def At (r : TRec) (κ a : ℕ) (τ : TermView) (W : Truth) (I : Ind.Place) (D : ℕ) (i : ℤ) (N : ℤ → ℤ) : Prop := match τ.body, r with
  | .ord _, .ord K => K.At κ a τ.box.X₀ τ.box.X₁ τ.box.C₀ τ.box.C₁ i N (transAt W I D)
  | .high ls, .high Rs => List.Forall₂ (fun (l : LayerView) R => 1 ≤ l.ps.size → LRec.At R κ a τ.box l.W i N (l.at_ W I D).fl (l.at_ W I D).sl) ls Rs
  | _, _ => False

/-- (D3). -/
def Cols (r : TRec) (κ : ℕ) (τ : TermView) (W : Truth) (I : Ind.Place) (D : ℕ) : Prop := match τ.body, r with
  | .ord _, .ord _ => True
  | .high ls, .high Rs => List.Forall₂ (fun (l : LayerView) R => 1 ≤ l.ps.size → LRec.Cols R κ τ.box l.W (l.at_ W I D).fl (l.at_ W I D).sl) ls Rs
  | _, _ => False

/-- A property of all layers that looks only at the pivots. -/
theorem forall_pivots {P : LayerView → LRec → Prop} (hP : ∀ l l' R, LayerView.ps l' = LayerView.ps l → P l R → P l' R) : ∀ {ls ls' : List LayerView} {Rs : List LRec}, ls'.map LayerView.ps = ls.map LayerView.ps →
    List.Forall₂ P ls Rs → List.Forall₂ P ls' Rs
  | [], [], _, _, h => h
  | [], _ :: _, _, e, _ => by simp at e
  | _ :: _, [], _, e, _ => by simp at e
  | l :: ls, l' :: ls', _, e, .cons h hs => by
    simp only [List.map_cons, List.cons.injEq] at e
    exact .cons (hP l l' _ e.1 h) (forall_pivots hP e.2 hs)

theorem _root_.RangeLIS.Short.LayerView.same {l l' : LayerView} (e : l'.ps = l.ps) (W : Truth) (I : Ind.Place) (D : ℕ) : l'.W = l.W ∧ l'.at_ W I D = l.at_ W I D := by
  have m : l'.mk' = l.mk' := by funext p; simp only [LayerView.mk', e]
  have w : l'.W = l.W := by simp only [LayerView.W, e]
  exact ⟨w, by simp only [LayerView.at_, m, w]⟩

section stays
variable {r : TRec} {n κ a D : ℕ} {τ τ' : TermView} {W : Truth} {I : Ind.Place} {i i₀ i₁ : ℤ} {N : ℤ → ℤ}

theorem stays_cases (h : Stays τ τ') : τ'.box = τ.box ∧ ((∃ s s', τ.body = .ord s ∧ τ'.body = .ord s') ∨ ∃ ls ls', τ.body = .high ls ∧ τ'.body = .high ls' ∧ ls'.map LayerView.ps = ls.map LayerView.ps) := by
  obtain ⟨e, -, -, -, m⟩ := h
  refine ⟨e, ?_⟩
  split at m
  · rename_i s s' e1 e2; exact .inl ⟨s, s', e1, e2⟩
  · rename_i ls ls' e1 e2; exact .inr ⟨ls, ls', e1, e2, m⟩
  · exact m.elim

theorem Fits.stays (s : Stays τ τ') (h : r.Fits n κ a τ i₀ i₁) : r.Fits n κ a τ' i₀ i₁ := by
  obtain ⟨e, ⟨_, _, e1, e2⟩ | ⟨ls, ls', e1, e2, m⟩⟩ := stays_cases s <;> unfold Fits at h ⊢ <;> rw [e1] at h <;> rw [e2, e] <;> cases r <;> try exact h
  exact forall_pivots (fun l l' R q g => ⟨g.1, fun k => by rw [show LayerView.W l' = LayerView.W l by simp only [LayerView.W, q]]; exact g.2 (q ▸ k)⟩) m h

theorem At.stays (s : Stays τ τ') (h : r.At κ a τ W I D i N) : r.At κ a τ' W I D i N := by
  obtain ⟨e, ⟨_, _, e1, e2⟩ | ⟨ls, ls', e1, e2, m⟩⟩ := stays_cases s <;> unfold At at h ⊢ <;> rw [e1] at h <;> rw [e2, e] <;> cases r <;> try exact h
  exact forall_pivots (fun l l' R q g k => by obtain ⟨w, a⟩ := LayerView.same q W I D; rw [w, a]; exact g (q ▸ k)) m h

theorem Cols.stays (s : Stays τ τ') (h : r.Cols κ τ W I D) : r.Cols κ τ' W I D := by
  obtain ⟨e, ⟨_, _, e1, e2⟩ | ⟨ls, ls', e1, e2, m⟩⟩ := stays_cases s <;> unfold Cols at h ⊢ <;> rw [e1] at h <;> rw [e2] <;> cases r <;> try exact h
  rw [e]
  exact forall_pivots (fun l l' R q g k => by obtain ⟨w, a⟩ := LayerView.same q W I D; rw [w, a]; exact g (q ▸ k)) m h

/-- Other weights with the same values. -/
theorem At.weights {N' : ℤ → ℤ} (hX : τ.box.X₀ ≤ τ.box.X₁) (h : r.At κ a τ W I D i N) (e : ∀ x, τ.box.X₀ ≤ x → x ≤ τ.box.X₁ → N' x = N x) : r.At κ a τ W I D i N' := by
  unfold At at h ⊢
  split at h
  · exact h.congr e fun _ _ _ => rfl
  · exact h.imp fun l R g k => (g k).congr hX e (fun _ _ _ => rfl) fun _ _ _ => rfl
  · exact h.elim

theorem At.later {a' : ℕ} (h : r.At κ a τ W I D i N) (l : a ≤ a') : r.At κ a' τ W I D i N := by
  unfold At at h ⊢
  split at h
  · exact Cel.At.later h l
  · exact h.imp fun _ _ g k => ⟨(g k).1.later l, (g k).2.later l⟩
  · exact h.elim

theorem Fits.later {a' : ℕ} (h : r.Fits n κ a τ i₀ i₁) (l : a ≤ a') : r.Fits n κ a' τ i₀ i₁ := by
  unfold Fits at h ⊢
  split at h
  · exact ⟨⟨h.1.1.later l, h.1.2⟩, h.2.later l⟩
  · exact h.imp fun _ _ g => ⟨g.1.later l, fun k => ⟨⟨(g.2 k).one.1.later l, (g.2 k).one.2⟩, (g.2 k).two.1.later l, (g.2 k).two.2⟩⟩
  · exact h.elim

/-- A right record is small. -/
theorem Fits.sz (h : r.Fits n κ a τ i₀ i₁) : r.Sz a i₁ := by
  unfold Fits at h
  split at h
  · exact h.2
  · intro R hR
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hR
    exact ((List.forall₂_iff_get.1 h).2 q (h.length_eq ▸ hq) hq).1
  · exact h.elim
end stays
end TRec

end RangeLIS.Short
