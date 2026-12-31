import RangeLIS.PaperText.SweepKids

/-!
# The invariant of the sweeps

**Paper:** claims (i), (ii), (iii) of `lem:sweeps`.

| paper | Lean |
|---|---|
| (i) "a node of height `i` has at most `C_i` records" | `Num.cap`, `C i = F i + 2 τ (i+1)` (`Sizes.cap`); `fits_of` |
| (ii) "at most `τ_i` insertions arrive during one filling or one sweep" | `Node.ha`, `Node.hb`, from `Phase` (the debt) |
| (iii) "at most `k` targets, and each is empty at that time" | `Num.room` (`m + 3 ≤ k + 2`), `Num.next_empty` |

`Inv i q x`: `q = none`: the node is open; `q = some (δ, f, d)`: it is closed, has received `f` records in the direction `d`, and has the *debt* `δ`.  An insertion gives debt `r` to the closed nodes on its path; each of the `r` moves of the open node above them takes one away: `r a ≤ f + δ`.  Closed are exactly the targets of closed nodes and of unfinished sweeps, as long as they are not full (`kq`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

/-- What the numbers must satisfy ("sweep-numbers" in the text). -/
structure Sizes (p : Par) (C τ : ℕ → ℕ) : Prop where
  two : ∀ i, i < p.h → 2 * τ (i + 1) ≤ p.F i
  room : ∀ i, i < p.h → C (i + 1) + τ (i + 1) ≤ p.k * p.F i
  fill : ∀ i, i < p.h → p.F (i + 1) ≤ p.k * p.F i
  cap : ∀ i, i < p.h → p.F i + 2 * τ (i + 1) ≤ C i
  le : ∀ i, i ≤ p.h → p.F i ≤ C i
  few : ∀ i, i < p.h → ∀ a, (p.r - 1) * a ≤ C (i + 1) → a + 1 ≤ τ (i + 1)
  page : C 0 ≤ p.P
  one : 1 ≤ p.r

theorem Sizes.pos {p : Par} {C τ : ℕ → ℕ} (z : Sizes p C τ) {i : ℕ} (hi : i < p.h) : 0 < p.F i := by
  have := z.two i hi; have := z.few i hi 0 (by simp); omega

abbrev Q := Option (ℕ × ℕ × Bool)

/-- Closed or open, for the child number `l`. -/
def kq {β : Type} (F K : ℕ) (cl : Bool) (δ : ℕ) (x : Nd β) (l : ℕ) : Q :=
  if (cl = true ∨ x.sw = true) ∧ l = ab x.d K x.m ∧ x.g < F then some (δ, x.g, x.d) else none

/-- The node is closed, with `f` records received in the direction `d`; or in a sweep; or its sweep has ended. -/
def Phase (r K F C δ : ℕ) {i : ℕ} (x : Nd (T i)) : Option (ℕ × Bool) → Prop
  | some (f, d) => x.d = d ∧ x.sw = false ∧ x.b = 0 ∧ S (ch x.d x.sl) K = S (ch x.d x.sl) (x.m + 1) ∧ r * x.a ≤ f + δ ∧ x.m * F + x.g = f
  | none => (x.sw = true ∧ r * x.a ≤ x.m * F + x.g + δ ∧ x.m * F + x.g + S (ch x.d x.sl) K ≤ C + x.a + S (ch x.d x.sl) (x.m + 1)) ∨
      (x.sw = false ∧ S (ch x.d x.sl) K = S (ch x.d x.sl) (x.m + 1))

structure Node (r K F C τ : ℕ) {i : ℕ} (J : Q → T i → Prop) (δ : ℕ) (o : Option (ℕ × Bool)) (x : Nd (T i)) : Prop where
  len : x.sl.length = K
  tot : x.c = tot x.sl
  num : Num K F (ch x.d x.sl) x.m x.g x.a x.b
  ha : x.a ≤ τ
  hb : x.b ≤ τ
  phase : Phase r K F C δ x o
  kids : ∀ l y, x.sl[l]? = some y → J (kq F K o.isSome δ x l) y

def Inv (p : Par) (C τ : ℕ → ℕ) : (i : ℕ) → Q → T i → Prop
  | 0, _, _ => True
  | i + 1, none, x => Node p.r p.K (p.F i) (C (i + 1)) (τ (i + 1)) (Inv p C τ i) 0 none x
  | i + 1, some (δ, f, d), x => Node p.r p.K (p.F i) (C (i + 1)) (τ (i + 1)) (Inv p C τ i) δ (some (f, d)) x

variable {p : Par} {C τ : ℕ → ℕ}

/-- A closed node becomes open, with everything that is closed in it. -/
theorem Inv.opened : ∀ {i : ℕ} {q : Q} {x : T i}, Inv p C τ i q x → Inv p C τ i none x := by
  intro i
  induction i with
  | zero => intros; trivial
  | succ i ih =>
    intro q x h
    match q, h with
    | none, h => exact h
    | some (δ, f, d), h =>
      obtain ⟨-, h2, -, h4, -⟩ := h.phase
      refine ⟨h.len, h.tot, h.num, h.ha, h.hb, .inr ⟨h2, h4⟩, fun l y hy => ?_⟩
      have : kq (p.F i) p.K (none : Option (ℕ × Bool)).isSome 0 x l = none := if_neg (by simp [h2])
      rw [this]; exact ih (h.kids l y hy)

theorem Inv.mono {δ δ' : ℕ} (hδ : δ ≤ δ') : ∀ {i f : ℕ} {d : Bool} {x : T i}, Inv p C τ i (some (δ, f, d)) x → Inv p C τ i (some (δ', f, d)) x := by
  intro i
  induction i with
  | zero => intros; trivial
  | succ i ih =>
    intro f d x h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.phase
    refine ⟨h.len, h.tot, h.num, h.ha, h.hb, ⟨h1, h2, h3, h4, by omega, h6⟩, fun l y hy => ?_⟩
    have := h.kids l y hy
    unfold kq at this ⊢
    split_ifs at this ⊢ with q
    · exact ih this
    · exact this

theorem Node.kid_open {i r K F c' t δ : ℕ} {o : Option (ℕ × Bool)} {x : Nd (T i)} (h : Node r K F c' t (Inv p C τ i) δ o x) {l : ℕ} {y : T i} (hy : x.sl[l]? = some y) : Inv p C τ i none y :=
  (h.kids l y hy).opened

theorem Node.get {i r K F c' t δ : ℕ} {o : Option (ℕ × Bool)} {J : Q → T i → Prop} {x : Nd (T i)} (h : Node r K F c' t J δ o x) {l : ℕ} (hl : l < K) : ∃ y, x.sl[l]? = some y :=
  ⟨_, List.getElem?_eq_getElem (by rw [h.len]; exact hl)⟩

/-- `Inv` for an inner node, both cases at once. -/
def debt : Q → ℕ
  | none => 0
  | some (δ, _, _) => δ
def rest : Q → Option (ℕ × Bool)
  | none => none
  | some (_, f, d) => some (f, d)

theorem inv_succ {i : ℕ} (q : Q) (x : T (i + 1)) : Inv p C τ (i + 1) q x ↔ Node p.r p.K (p.F i) (C (i + 1)) (τ (i + 1)) (Inv p C τ i) (debt q) (rest q) x := by
  rcases q with _ | ⟨δ, f, d⟩ <;> exact Iff.rfl

/-! ### Records and positions -/

theorem Inv.length_recs : ∀ {i : ℕ} {q : Q} {x : T i}, Inv p C τ i q x → (recs i x).length = cnt i x := by
  intro i
  induction i with
  | zero => intros; rfl
  | succ i ih =>
    intro q x h
    have h := (inv_succ q x).1 h
    show ((Nd.sl x).flatMap (recs i)).length = Nd.c x
    rw [h.tot, List.length_flatMap, tot]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hy
    exact ih (h.kids l y hl)

/-- No page is too long, and the tree is complete. -/
def Fits (p : Par) : (i : ℕ) → T i → Prop
  | 0, l => List.length l ≤ p.P
  | i + 1, x => (Nd.sl x).length = p.K ∧ ∀ y ∈ Nd.sl x, Fits p i y

theorem Fits.length : ∀ {i : ℕ} {x : T i}, Fits p i x → (cells p i x).length = p.sz i := by
  intro i
  induction i with
  | zero =>
    intro x h
    have h : List.length (α := ℤ) x ≤ p.P := h
    have e : ∀ l : List ℤ, l.length ≤ p.P → (page p.P l).length = p.P := fun l hl => by simp only [page, List.length_append, List.length_map, List.length_replicate]; omega
    exact (e x h).trans (by simp [Par.sz])
  | succ i ih =>
    intro x h
    show ((Nd.sl x).flatMap (cells p i)).length = _
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => p.sz i) fun y hy => ih (h.2 y hy), List.map_const', List.sum_replicate, h.1, Par.sz, Par.sz, pow_succ, smul_eq_mul]
    ring

/-- **Claim (i)** for a child. -/
theorem Node.kid_cap (z : Sizes p C τ) {i : ℕ} (hi : i < p.h) {δ : ℕ} {o : Option (ℕ × Bool)} {x : Nd (T i)} {J : Q → T i → Prop} (h : Node p.r p.K (p.F i) (C (i + 1)) (τ (i + 1)) J δ o x)
    {l : ℕ} {y : T i} (hy : x.sl[l]? = some y) : cnt i y ≤ C i := by
  have hl : l < p.K := by rw [← h.len]; exact (List.getElem?_eq_some_iff.1 hy).1
  have h1 := h.num.cap (ab_lt (d := x.d) hl)
  rw [ch_get h.len (ab_lt hl) (by rw [ab_ab hl]; exact hy)] at h1
  have := h.ha; have := h.hb; have := z.cap i hi; omega

theorem Inv.fits (z : Sizes p C τ) : ∀ {i : ℕ} {q : Q} {x : T i}, i ≤ p.h → Inv p C τ i q x → cnt i x ≤ C i → Fits p i x := by
  intro i
  induction i with
  | zero => intro q x _ _ h; exact le_trans h z.page
  | succ i ih =>
    intro q x hi h _
    have h := (inv_succ q x).1 h
    refine ⟨h.len, fun y hy => ?_⟩
    obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hy
    exact ih (by omega) (h.kids l y hl) (h.kid_cap z hi hl)

end RangeLIS.PaperText.Sweep
