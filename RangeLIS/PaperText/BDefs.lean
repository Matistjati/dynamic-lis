import RangeLIS.Corridor.Good

set_option linter.style.longLine false

/-!
# Sections "paths", "screening", "gains", "cost" of the paper: the words used in the statements

The library `RangeLIS/Corridor` has the definitions of the text. This file says which is which, and shows for the basic ones that
they are the usual ones. `rev` is the direction: `false` = forward, `true` = backward (`eq:reverse`: `flip n w` is `w̄`).

| Text | Lean |
|---|---|
| word (distinct heights in `1..n`) | `OnGrid n w` |
| transfer `T_w(x,z)` | `T w x z` (`T_usual`) |
| node with its children, their snapshot and present words, the snapshot words before and behind it | `v : View`, `NodeOK n v` |
| number of children `k`, number of edits `d` | `v.k`, `v.d` |
| `T_{t+1}`, `T⁰_{t+1}` (children are counted from 0 here) | `v.A n rev t`, `v.A₀ n rev t` |
| `P_t`, `P⁰_t`; `C`, `C⁰`; `B` | `v.P n rev t`, `v.P₀ n rev t`; `v.C n rev`, `v.C₀ n rev`; `T (v.next n rev)` |
| box; ordered list of boxes; `f = c` on a box | `Box`, `Box.Good`; `OrderedBoxes`; `Const f b c` |
| request `(X × Z, y, δ)`; its conditions; `ω(z) = B(z,y) + δ(z)` | `Req`; `ReqOK n q`; `wt (v.next n rev) q z` |
| ask | a pair `(q, x) : Req × ℕ` |
| `g`, `g⁰`, `free` | `gP`, `gS`, `freeV` |
| canonical path (def:canonical), present and snapshot | `CanP`, `CanS` |
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- `T w x z` is the largest length of an increasing subsequence of `w` with all heights in `(x, z]`. -/
theorem T_usual (w : Word) (x z : ℕ) :
    _root_.IsGreatest {m : ℤ | ∃ s : List ℕ, s.Sublist w ∧ s.Pairwise (· < ·) ∧ (∀ h ∈ s, x < h ∧ h ≤ z) ∧ (s.length : ℤ) = m}
      (T w x z) := by
  constructor
  · obtain ⟨c, hc, e⟩ := exists_T w x z
    exact ⟨c, hc.1, hc.2.1, hc.2.2, e⟩
  · rintro m ⟨s, h1, h2, h3, rfl⟩
    exact le_T ⟨h1, h2, h3⟩

/-- `opt f a b` is the maximum of `f` on `[a, b]`, for `a ≤ b`. -/
theorem opt_usual (f : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) : _root_.IsGreatest {m | ∃ s, a ≤ s ∧ s ≤ b ∧ f s = m} (opt f a b) := by
  constructor
  · obtain ⟨t, h1, h2, h3⟩ := exists_eq_opt f h
    exact ⟨t, h1, h2, h3⟩
  · rintro m ⟨s, h1, h2, rfl⟩
    exact le_opt f h1 h2

/-! ### Best elements of a set of heights -/

/-- `z` is the least element of `S` at which `f` is maximal on `S`. -/
def LeastBest (S : Set ℕ) (f : ℕ → ℤ) (z : ℕ) : Prop := _root_.IsLeast {s | s ∈ S ∧ ∀ r ∈ S, f r ≤ f s} z
/-- `z` is the greatest element of `S` at which `f` is maximal on `S`. -/
def GreatestBest (S : Set ℕ) (f : ℕ → ℤ) (z : ℕ) : Prop := _root_.IsGreatest {s | s ∈ S ∧ ∀ r ∈ S, f r ≤ f s} z

/-- For an interval this is the predicate of the library. -/
theorem leastBest_iff {f : ℕ → ℤ} {a b z : ℕ} : LeastBest (Set.Icc a b) f z ↔ Corridor.IsLeast f a b z := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun t t1 t2 => h2 t ⟨t1, t2⟩, fun t t1 t2 => ?_⟩
    have hz : z ≤ b := h1.2
    by_contra hc
    have h4 : f z ≤ f t := not_lt.1 hc
    exact absurd (h3 ⟨⟨t1, t2.le.trans hz⟩, fun r hr => (h2 r hr).trans h4⟩) (not_le.2 t2)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun r hr => h2 r hr.1 hr.2⟩, fun s hs => ?_⟩
    by_contra hc
    exact absurd (hs.2 z h1) (not_le.2 (h3 s hs.1.1 (not_le.1 hc)))

theorem greatestBest_iff {f : ℕ → ℤ} {a b z : ℕ} : GreatestBest (Set.Icc a b) f z ↔ Corridor.IsGreatest f a b z := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun t t1 t2 => h2 t ⟨t1, t2⟩, fun t t1 t2 => ?_⟩
    have hz : a ≤ z := h1.1
    by_contra hc
    have h4 : f z ≤ f t := not_lt.1 hc
    exact absurd (h3 ⟨⟨hz.trans t1.le, t2⟩, fun r hr => (h2 r hr).trans h4⟩) (not_le.2 t1)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun r hr => h2 r hr.1 hr.2⟩, fun s hs => ?_⟩
    by_contra hc
    exact absurd (hs.2 z h1) (not_le.2 (h3 s (not_le.1 hc) hs.1.2))

/-! ### A node -/

/-- The conditions of the text for a node: the snapshot words of the siblings before it, of its children and of the siblings behind it
form a word; the present words of its children form a word; it has children; and child `t` arises from its snapshot word by `d_t`
insertions and deletions of one height, with `d_1 + … + d_k ≤ d`. -/
structure NodeOK (n : ℕ) (v : Alg.View) : Prop where
  word0 : OnGrid n (v.pre ++ v.old ++ v.post)
  word : OnGrid n v.new
  ne : v.kids ≠ []
  edits : ∃ ds : List ℕ, ds.sum ≤ v.d ∧ List.Forall₂ (fun p e => Edits e p.1 p.2) v.kids ds

/-- An example: one child `4 1`, where `4` is deleted, and one empty child, where `2 3` comes in. -/
def exView : Alg.View := ⟨[([4, 1], [1]), ([], [2, 3])], [], [5], 3⟩
theorem exView_ok : NodeOK 5 exView := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, [1, 2], by decide, .cons ?_ (.cons ?_ .nil)⟩
  · exact .step (.refl _ (by decide)) (.del [] [1] 4 (by decide))
  · exact .step (.step (.refl _ (by decide)) (.ins [] [] 2 (by decide))) (.ins [2] [] 3 (by decide))

/-! ### Requests, asks, values -/

/-- An ordered list of boxes: `max X_i ≤ min X_{i+1}` and `max Z_i ≤ min Z_{i+1}` for consecutive boxes. -/
def OrderedBoxes (bs : List Box) : Prop := bs.IsChain Box.Before

section
variable (n : ℕ) (v : Alg.View) (rev : Bool)
/-- `g(x) = max_{z ∈ Z, z ≥ x} (C(x,z) + ω(z))`. -/
def gP (q : Req) (x : ℕ) : ℤ := gain (v.C n rev) (wt (v.next n rev) q) q.box x
/-- `g⁰(x)`, with `C⁰` in place of `C`. -/
def gS (q : Req) (x : ℕ) : ℤ := gain (v.C₀ n rev) (wt (v.next n rev) q) q.box x
/-- `free(x) = max_{x ≤ z ≤ y} (C⁰(x,z) + B(z,y))`. -/
def freeV (q : Req) (x : ℕ) : ℤ := opt (fun z => v.C₀ n rev x z + T (v.next n rev) z q.y) x q.y
/-- `Δ = C - C⁰`. -/
def dl (x z : ℕ) : ℤ := v.C n rev x z - v.C₀ n rev x z
/-- `p` is the canonical path of the ask `a` in the present (def:canonical): `p_0 = x`; `p_k` is the least end where `g(x)` is attained;
for `t = k-1, …, 1`, `p_t` is the greatest `s ∈ [x, p_{t+1}]` where `P_t(x,s) + T_{t+1}(s,p_{t+1})` is maximal. -/
def CanP (a : Req × ℕ) (p : ℕ → ℕ) : Prop := Canon (v.A n rev) v.k (v.P n rev) (wt (v.next n rev) a.1) a.1.box p a.2
/-- The canonical path in the snapshot. -/
def CanS (a : Req × ℕ) (p : ℕ → ℕ) : Prop := Canon (v.A₀ n rev) v.k (v.P₀ n rev) (wt (v.next n rev) a.1) a.1.box p a.2
end

/-- An ask that is allowed: the request is, and `x ∈ X`. -/
def AskIn (n : ℕ) (a : Req × ℕ) : Prop := ReqOK n a.1 ∧ a.1.box.x0 ≤ a.2 ∧ a.2 ≤ a.1.box.x1
/-- "A list of asks is *ordered* if the starts do not decrease, and any two consecutive asks have either the same request, or requests
whose boxes are ordered." -/
def OrderedAsks (as : List (Req × ℕ)) : Prop := as.IsChain fun a a' => a.2 ≤ a'.2 ∧ (a.1 = a'.1 ∨ a.1.box.Before a'.1.box)

/-! ### Consecutive and arbitrary pairs -/

theorem chain_pairwise {α : Type} {r : α → α → Prop} {P : α → Prop} (htr : ∀ a b c, P a → P b → P c → r a b → r b c → r a c) {l : List α}
    (hP : ∀ a ∈ l, P a) (h : l.IsChain r) : l.Pairwise r := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    have ih' := ih (fun b hb => hP b (List.mem_cons_of_mem _ hb)) h.tail
    refine List.pairwise_cons.2 ⟨fun b hb => ?_, ih'⟩
    cases l with
    | nil => cases hb
    | cons c l =>
      have h1 := (List.isChain_cons_cons.1 h).1
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact h1
      · exact htr a c b (hP a (by simp)) (hP c (by simp)) (hP b (by simp [hb'])) h1 ((List.pairwise_cons.1 ih').1 b hb')

theorem OrderedBoxes.pairwise {bs : List Box} (h : OrderedBoxes bs) (hb : ∀ b ∈ bs, b.Good) : bs.Pairwise Box.Before :=
  chain_pairwise (P := Box.Good) (fun _ _ _ _ hb _ h1 h2 => ⟨h1.1.trans (hb.1.trans h2.1), h1.2.trans (hb.2.1.trans h2.2)⟩) hb h

theorem OrderedAsks.pairwise {n : ℕ} {as : List (Req × ℕ)} (h : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a) :
    as.Pairwise fun a a' => a.2 ≤ a'.2 ∧ (a.1 = a'.1 ∨ a.1.box.Before a'.1.box) := by
  refine chain_pairwise (P := AskIn n) (fun a b c _ hb _ h1 h2 => ⟨h1.1.trans h2.1, ?_⟩) ha h
  rcases h1.2 with e | e
  · rw [e]; exact h2.2
  · rcases h2.2 with e' | e'
    · rw [← e']; exact .inr e
    · have hg := hb.1.1
      exact .inr ⟨e.1.trans (hg.1.trans e'.1), e.2.trans (hg.2.1.trans e'.2)⟩

/-! ### Facts about a node, from the library -/

theorem diff_of_edits {d : ℕ} {w w' : Word} (h : Edits d w w') : Diff d w w' := by
  induction h with
  | refl w _ => exact ⟨w, List.Sublist.refl _, List.Sublist.refl _, by simp⟩
  | step h e ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih
    cases e with
    | ins a b x _ =>
      refine ⟨m, h1, h2.trans ((List.Sublist.refl a).append (List.sublist_cons_self x b)), ?_⟩
      have := h2.length_le
      simp only [List.length_append, List.length_cons] at this h3 ⊢; omega
    | del a b x _ =>
      obtain ⟨m1, m2, rfl, k1, k2⟩ := List.sublist_append_iff.1 h2
      have l1 := k1.length_le; have l2 := k2.length_le; have l3 := h1.length_le
      rcases List.sublist_cons_iff.1 k2 with k3 | ⟨r, rfl, k3⟩
      · refine ⟨m1 ++ m2, h1, k1.append k3, ?_⟩
        have := k3.length_le
        simp only [List.length_append, List.length_cons] at *; omega
      · refine ⟨m1 ++ r, ((List.Sublist.refl m1).append (List.sublist_cons_self x r)).trans h1, k1.append k3, ?_⟩
        have := k3.length_le
        simp only [List.length_append, List.length_cons] at *; omega

/-- A block with the stored structures of the node. It is only used to ask the library for facts. -/
noncomputable def blk (n : ℕ) (v : Alg.View) : Block Unit :=
  ⟨0, v.d, (kerBuild (dirW n false v.old)).val, (kerBuild (dirW n true v.old)).val, (splitBuild (dirW n false v.old) (v.next n false)).val,
    (splitBuild (dirW n true v.old) (v.next n true)).val, ()⟩

theorem diff_kids : ∀ (ks : List (Word × Word)) (ds : List ℕ), List.Forall₂ (fun p e => Edits e p.1 p.2) ks ds →
    Diff ds.sum (ks.flatMap Prod.fst) (ks.flatMap Prod.snd)
  | [], _, .nil => ⟨[], by simp, by simp, by simp⟩
  | p :: ks, e :: ds, .cons h hs => by
    simpa using W3.diff_append (diff_of_edits h) (diff_kids ks ds hs)

theorem NodeOK.frame {n : ℕ} {v : Alg.View} (h : NodeOK n v) : Frame n (blk n v) v := by
  obtain ⟨ds, h1, h2⟩ := h.edits
  exact ⟨by rintro (_ | _) <;> rfl, by rintro (_ | _) <;> rfl, rfl, h.word0, h.word, W3.diff_mono (diff_kids _ _ h2) h1, h.ne⟩

/-- What the arguments need of a node, in one place. -/
structure Good (n : ℕ) (v : Alg.View) (rev : Bool) : Prop where
  k : 1 ≤ v.k
  A : ∀ t, IsTransfer (v.A n rev t)
  A₀ : ∀ t, IsTransfer (v.A₀ n rev t)
  P : ∀ t, IsTransfer (v.P n rev t)
  P₀ : ∀ t, IsTransfer (v.P₀ n rev t)
  J : ∀ t, 1 ≤ t → t ≤ v.k → Joins (v.A n rev) t (v.P n rev t)
  J₀ : ∀ t, 1 ≤ t → t ≤ v.k → Joins (v.A₀ n rev) t (v.P₀ n rev t)
  C : v.P n rev v.k = v.C n rev
  C₀ : v.P₀ n rev v.k = v.C₀ n rev

theorem good_of_frame {C : Type} {n : ℕ} {b : Block C} {v : Alg.View} (h : Frame n b v) (rev : Bool) : Good n v rev := by
  obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := factsStmt _ n _ v h rev
  exact ⟨h1, fun t => (h2 t).1, fun t => (h2 t).2.1, fun t => (h2 t).2.2.1, fun t => (h2 t).2.2.2, fun t a b => (h3 t a b).1,
    fun t a b => (h3 t a b).2, h4.1, h4.2⟩

theorem NodeOK.good {n : ℕ} {v : Alg.View} (h : NodeOK n v) (rev : Bool) : Good n v rev := good_of_frame h.frame rev

end RangeLIS.PaperText.B
