import RangeLIS.Curve.DoorSizeFixed

/-!
# The size of the stored numbers, part 11: the small tool, what is said

**Paper:** `sec:formal`, "The size of the numbers".

One predicate for each type of the state of a small triangle, by the pattern of its constructor; **a name that begins with `_` is a part without a condition**: the versions, which `DoorSizeVers.lean` adds.  `B`: the bound; `t`: the last date; `m`: a bound for the number of versions of one term.

| covered | not covered (`_`) |
|---|---|
| `Site`: all numbers | |
| `Part`, the terms with their numbers, boxes and birth points | the kind of a term (no number) |
| each `Log`: its range, its number of versions, **all dates** | |
| the trees of the present points, in all versions | |
| `Lay`: the pivots, the four end numbers, the numbers of the solver of T3 (`fix`) | its three functions |
| `Ordi`, `High`, `Fast`: the term, the log, `D` | `_ver`: the versions of the terms (states of the older programs, masks, changes, indices, trees) and of the selectors |
| the shelf, the transfer and the rectangles of the birth | |
| the numbers of the solvers of the closing (`fin`) | their functions; `_turned` |

No fact about the tape is used for the events; the birth asks that the points are a legal list.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Little

variable {σs σl α : Type}

/-- The range, the depth, and every entry, also one that no reading finds. -/
def TabIn (B : ℤ) (P : α → Prop) : Table α → Prop
  | ⟨lo, hi, d, t⟩ => (|lo| ≤ B ∧ |hi| ≤ B ∧ (d : ℤ) ≤ B) ∧ ∀ x ∈ t.leaves, P x

def LogIn' (B : ℤ) (t m : ℕ) (P : α → Prop) : Log α → Prop
  | ⟨size, tab⟩ => size ≤ m ∧ TabIn B (fun x => x.1 ≤ t ∧ P x.2) tab

def PtIn (B : ℤ) (z : Point) : Prop := |z.1| ≤ B ∧ |z.2| ≤ B

def trieIn (B : ℤ) : Trie → Prop
  | .nil => True
  | .leaf z => PtIn B z
  | .node l r => trieIn B l ∧ trieIn B r

def siteIn (B : ℤ) : Site → Prop
  | ⟨n, S, M, ws, a, b, d, e, L, η, deep, span⟩ => ((n : ℤ) ≤ B ∧ (S : ℤ) ≤ B ∧ (M : ℤ) ≤ B) ∧ (∀ w ∈ ws, (w : ℤ) ≤ B) ∧ (|a| ≤ B ∧ |b| ≤ B ∧ |d| ≤ B ∧ |e| ≤ B ∧ |L| ≤ B) ∧ (η : ℤ) ≤ B ∧ (deep : ℤ) ≤ B ∧ (span : ℤ) ≤ B

def tmIn (B : ℤ) : BelowHalf.Term → Prop
  | ⟨_kind, l, h, v, w⟩ => |l| ≤ B ∧ |h| ≤ B ∧ |v| ≤ B ∧ |w| ≤ B

def itemIn (B : ℤ) : Item → Prop
  | ⟨id, term, pts⟩ => (id : ℤ) ≤ B ∧ tmIn B term ∧ ∀ z ∈ pts, PtIn B z

def partIn (B : ℤ) : BelowHalf.Part → Prop
  | .leaf e => itemIn B e
  | .node c es L R => |c| ≤ B ∧ (∀ e ∈ es, itemIn B e) ∧ partIn B L ∧ partIn B R

def layIn (B : ℤ) : Lay → Prop
  | ⟨ps, x₀, x₁, z₀, z₁, _fix⟩ => (∀ z ∈ ps.toList, PtIn B z) ∧ |x₀| ≤ B ∧ |x₁| ≤ B ∧ |z₀| ≤ B ∧ |z₁| ≤ B

def highIn (B : ℤ) (t m : ℕ) : High σl → Prop
  | ⟨term, arr, log⟩ => tmIn B term ∧ (∀ l ∈ arr.toList, layIn B l ∧ fixIn B l.fix ∧ (l.ps.size : ℤ) + 1 ≤ B) ∧ LogIn' B t m (fun _ver => True) log

def ordIn (B : ℤ) (t m : ℕ) : Ordi σs → Prop
  | ⟨term, log⟩ => tmIn B term ∧ LogIn' B t m (fun _ver => True) log

def cellIn (B : ℤ) (t m : ℕ) : Little.Cell σs σl → Prop
  | .ord o => ordIn B t m o
  | .high c => highIn B t m c

def fastIn (B : ℤ) (t m : ℕ) : Few.Fast → Prop
  | ⟨D, log⟩ => (D : ℤ) ≤ B ∧ LogIn' B t m (fun _ver => True) log

def triIn (B : ℤ) (t m : ℕ) : Tri σs σl → Prop
  | ⟨s₀, part, cells, pts, (tr, rects)⟩ => s₀ ≤ t ∧ partIn B part ∧ TabIn B (cellIn B t m) cells ∧ TabIn B (fun o => ∀ h ∈ o, |h| ≤ B) pts ∧ transIn B tr ∧ ∀ r ∈ rects, Sized B [r.1.r₁, r.1.r₂, r.1.c₁, r.1.c₂, r.2]

def smallIn (B : ℤ) (t m : ℕ) : Small σs σl → Prop
  | .inl ⟨q, c, E, P, _turned, fin⟩ => siteIn B q ∧ highIn B t m c ∧ fastIn B t m E ∧ LogIn' B t m (trieIn B) P ∧ ∀ F ∈ fin.toList, fixIn B F
  | .inr ⟨q, o, P⟩ => siteIn B q ∧ ordIn B t m o ∧ LogIn' B t m (trieIn B) P

def smallStIn (B : ℤ) (t m : ℕ) : SmallSt σs σl → Prop
  | ⟨q, ⟨tri, fast⟩, W⟩ => siteIn B q ∧ triIn B t m tri ∧ TabIn B (fastIn B t m) fast ∧ TabIn B (smallIn B t m) W

/-! ### Tables and logs -/

variable {B : ℤ} {t t' m m' : ℕ} {P Q : α → Prop}

theorem TabIn.imp {T : Table α} (h : TabIn B P T) (k : ∀ x, P x → Q x) : TabIn B Q T := ⟨h.1, fun x hx => k x (h.2 x hx)⟩

theorem TabIn.put {T : Table α} (h : TabIn B P T) (i : ℤ) {x : α} (hx : P x) : TabIn B P (T.put i x).val :=
  ⟨h.1, fun y hy => (leaves_put _ _ _ _ _ _ y hy).elim (fun e => e ▸ hx) (h.2 y)⟩

theorem tab_start {lo hi : ℤ} (h1 : |lo| ≤ B) (h2 : |hi| ≤ B) (h3 : hi - lo + 3 ≤ B) (h4 : 3 ≤ B) : TabIn B P (Table.start (α := α) lo hi).val := by
  refine ⟨⟨h1, h2, ?_⟩, fun x hx => absurd hx List.not_mem_nil⟩
  have := wide_small (hi - lo).toNat
  change (((DynLIS.CubeBlock.K3.wide (hi - lo).toNat).val.1 : ℕ) : ℤ) ≤ B
  omega

theorem look_mem (i : ℤ) : ∀ (t : RangeLIS.BelowHalf.Store.Arr α) (a b : ℤ) (x : α), (t.look i a b).val = some x → x ∈ t.leaves
  | .nil, _, _, _, h => by simp [RangeLIS.BelowHalf.Store.Arr.look] at h
  | .leaf y, _, _, x, h => by simp only [RangeLIS.BelowHalf.Store.Arr.look, val_bind, val_pure, Option.some.injEq] at h; exact List.mem_singleton.2 h.symm
  | .node l r, a, b, x, h => by
    simp only [RangeLIS.BelowHalf.Store.Arr.look, val_bind, val_ite] at h
    split_ifs at h
    · exact List.mem_append_left _ (look_mem i l _ _ x h)
    · exact List.mem_append_right _ (look_mem i r _ _ x h)

theorem TabIn.get {T : Table α} (h : TabIn B P T) {i : ℤ} {x : α} (e : (T.get i).val = some x) : P x := h.2 x (look_mem i _ _ _ x e)

theorem LogIn'.mono {L : Log α} (h : LogIn' B t m P L) (ht : t ≤ t') (hm : m ≤ m') : LogIn' B t' m' P L := ⟨h.1.trans hm, h.2.imp fun _ k => ⟨k.1.trans ht, k.2⟩⟩

theorem LogIn'.push {L : Log α} (h : LogIn' B t m P L) {s : ℕ} (hs : s ≤ t) {x : α} (hx : P x) : LogIn' B t (m + 1) P (L.push s x).val := by
  obtain ⟨size, tab⟩ := L
  exact ⟨Nat.succ_le_succ h.1, h.2.put _ ⟨hs, hx⟩⟩

theorem log_start {n : ℕ} (hn : (n : ℤ) + 3 ≤ B) {x : α} (hx : P x) : LogIn' B t m P (Log.start n t x).val :=
  ⟨Nat.zero_le _, (tab_start (P := fun x : ℕ × α => x.1 ≤ t ∧ P x.2) (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; omega) (by omega) (by omega)).put 0 ⟨le_rfl, hx⟩⟩

theorem LogIn'.top {L : Log α} (h : LogIn' B t m P L) {x : α} (e : L.top.val = some x) : P x := by
  obtain ⟨size, tab⟩ := L
  simp only [Log.top, val_bind, val_pure, Option.map_eq_some_iff] at e
  obtain ⟨y, hy, rfl⟩ := e
  exact (h.2.get hy).2

/-! ### Growing -/

theorem highIn.mono {c : High σl} (h : highIn B t m c) (ht : t ≤ t') (hm : m ≤ m') : highIn B t' m' c := ⟨h.1, h.2.1, h.2.2.mono ht hm⟩
theorem ordIn.mono {o : Ordi σs} (h : ordIn B t m o) (ht : t ≤ t') (hm : m ≤ m') : ordIn B t' m' o := ⟨h.1, h.2.mono ht hm⟩
theorem cellIn.mono {c : Little.Cell σs σl} (h : cellIn B t m c) (ht : t ≤ t') (hm : m ≤ m') : cellIn B t' m' c := by
  cases c <;> [exact ordIn.mono h ht hm; exact highIn.mono h ht hm]
theorem fastIn.mono {E : Few.Fast} (h : fastIn B t m E) (ht : t ≤ t') (hm : m ≤ m') : fastIn B t' m' E := ⟨h.1, h.2.mono ht hm⟩
theorem triIn.mono {D : Tri σs σl} (h : triIn B t m D) (ht : t ≤ t') (hm : m ≤ m') : triIn B t' m' D := ⟨h.1.trans ht, h.2.1, h.2.2.1.imp fun _ k => k.mono ht hm, h.2.2.2⟩
theorem smallIn.mono {x : Small σs σl} (h : smallIn B t m x) (ht : t ≤ t') (hm : m ≤ m') : smallIn B t' m' x := by
  rcases x with x | x
  · exact ⟨h.1, h.2.1.mono ht hm, h.2.2.1.mono ht hm, h.2.2.2.1.mono ht hm, h.2.2.2.2⟩
  · exact ⟨h.1, h.2.1.mono ht hm, h.2.2.mono ht hm⟩
theorem smallStIn.mono {Y : SmallSt σs σl} (h : smallStIn B t m Y) (ht : t ≤ t') (hm : m ≤ m') : smallStIn B t' m' Y :=
  ⟨h.1, h.2.1.mono ht hm, h.2.2.1.imp fun _ k => k.mono ht hm, h.2.2.2.imp fun _ k => k.mono ht hm⟩

/-! ### The trees of points -/

theorem trie_put {z : Point} (hz : PtIn B z) : ∀ (d : ℕ) (a b : ℤ) (T : Trie), trieIn B T → trieIn B (Trie.put z d a b T).val
  | 0, _, _, _, _ => hz
  | d + 1, a, b, T, h => by
    have l : trieIn B T.left := by cases T <;> first | trivial | exact h.1
    have r : trieIn B T.right := by cases T <;> first | trivial | exact h.2
    simp only [Trie.put, val_bind, val_ite, val_pure]
    split_ifs <;> [exact ⟨trie_put hz d _ _ _ l, r⟩; exact ⟨l, trie_put hz d _ _ _ r⟩]

theorem trie_join {l r : Trie} (hl : trieIn B l) (hr : trieIn B r) : trieIn B (Trie.join l r) := by
  cases l <;> cases r <;> trivial

theorem trie_del (i : ℤ) : ∀ (d : ℕ) (a b : ℤ) (T : Trie), trieIn B T → trieIn B (Trie.del i d a b T).val
  | 0, _, _, _, _ => trivial
  | d + 1, a, b, T, h => by
    have l : trieIn B T.left := by cases T <;> first | trivial | exact h.1
    have r : trieIn B T.right := by cases T <;> first | trivial | exact h.2
    simp only [Trie.del, val_bind, val_ite, val_pure]
    split_ifs <;> [exact trie_join (trie_del i d _ _ _ l) r; exact trie_join l (trie_del i d _ _ _ r)]

theorem trie_fill (d : ℕ) (a b : ℤ) : ∀ Z : List Point, (∀ z ∈ Z, PtIn B z) → trieIn B (Trie.fill d a b Z).val
  | [], _ => trivial
  | z :: Z, h => by
    simp only [Trie.fill, val_bind]
    exact trie_put (h z List.mem_cons_self) _ _ _ _ (trie_fill d a b Z fun z hz => h z (List.mem_cons_of_mem _ hz))

end RangeLIS.Curve.Size
