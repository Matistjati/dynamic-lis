import RangeLIS.Curve.BLog

/-!
# The versions of one term on the keys of the dates

**Paper:** `lem:joint`, `lem:layer-solvers`.

P1, the bullets on the reference `v`; B1: "Store the touched terms and their generation and clock versions by local event indices".

At one date first the geometry changes and then the incoming family ("Complete due adoptions on the old incoming inputs … then expose its new family").  So the date `D` has two **keys**: `2 D` before a new family, `2 D + 1` after it.  The period that starts at `π` is asked at a date `t` with the key `keyOf π t`: at `t = π` the family of this date is there already, later the last word has the geometry.

`KeyLine L a b H`: on the keys `a … b` the lookup in the log `L` gives a version `x` with `H k x` ("the version is right at the key `k`").  A key at which nothing changes for the term needs no step of a program: `KeyLine.wait`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price)

variable {α : Type} {N : ℕ} {L : Log α} {a b : ℕ} {H : ℕ → α → Prop}

/-- The key of the date `t` in the period that starts at `π`. -/
def keyOf (π t : ℕ) : ℕ := if t = π then 2 * t + 1 else 2 * t

/-- **A line of versions**: at most `N` pushes, on the keys `a … b`. -/
structure KeyLine (N : ℕ) (L : Log α) (a b : ℕ) (H : ℕ → α → Prop) : Prop where
  log : ∃ (date : ℕ → ℕ) (ver : ℕ → α), L.Is N date ver ∧ (date 0 = a ∧ date L.size ≤ b) ∧ (∀ i < L.size, ∀ k, date i ≤ k → k < date (i + 1) → H k (ver i)) ∧ ∀ k, date L.size ≤ k → k ≤ b → H k (ver L.size)

theorem KeyLine.span (h : KeyLine N L a b H) : a ≤ b := by
  obtain ⟨date, ver, h1, ⟨h2, h3⟩, -⟩ := h.log
  exact h2 ▸ (h1.mono.monotone (Nat.zero_le _)).trans h3

/-- **Lookup.** -/
theorem KeyLine.at_ (h : KeyLine N L a b H) {k : ℕ} (h1 : a ≤ k) (h2 : k ≤ b) : ∃ x, (L.at_ k).val = some x ∧ H k x ∧ (L.at_ k).cost ≤ 2 * Log.price.1.unit N 0 := by
  obtain ⟨date, ver, l1, ⟨l2, l3⟩, l4, l5⟩ := h.log
  obtain ⟨-, g, f⟩ := (Log.price.2 α N).2 L date ver l1
  obtain ⟨⟨f1, f2, f3⟩, f4⟩ := f k (l2.trans_le h1)
  obtain ⟨g1, g2⟩ := g _ f1
  refine ⟨ver (L.find k).val, ?_, ?_, ?_⟩
  · simp only [Log.at_, val_bind, val_pure, g1, Option.map_some]
  · rcases f1.eq_or_lt with e | e
    · rw [e] at f2 ⊢; exact l5 k f2 h2
    · refine l4 _ e k f2 ?_
      by_contra c
      have := Nat.le_findGreatest (P := fun i => date i ≤ k) (n := L.size) (m := (L.find k).val + 1) e (not_lt.1 c)
      rw [← f3] at this
      omega
  · simp only [Log.at_, cost_bind, cost_pure]; omega

/-- **The last version** holds at the present key. -/
theorem KeyLine.top (h : KeyLine N L a b H) : ∃ x, L.top.val = some x ∧ H b x ∧ L.top.cost ≤ Log.price.1.unit N 0 := by
  obtain ⟨date, ver, l1, ⟨l2, l3⟩, l4, l5⟩ := h.log
  obtain ⟨-, g, -⟩ := (Log.price.2 α N).2 L date ver l1
  obtain ⟨g1, g2⟩ := g _ le_rfl
  exact ⟨ver L.size, by simp only [Log.top, val_bind, val_pure, g1, Option.map_some], l5 b l3 le_rfl, by simp only [Log.top, cost_bind, cost_pure]; omega⟩

/-- **Nothing changes for the term** until the key `b'`. -/
theorem KeyLine.wait (h : KeyLine N L a b H) {b' : ℕ} (hb : b ≤ b') (hw : ∀ x, H b x → ∀ k, b < k → k ≤ b' → H k x) : KeyLine N L a b' H := by
  obtain ⟨date, ver, l1, ⟨l2, l3⟩, l4, l5⟩ := h.log
  refine ⟨date, ver, l1, ⟨l2, l3.trans hb⟩, l4, fun k k1 k2 => ?_⟩
  rcases Nat.lt_or_ge b k with c | c
  · exact hw _ (l5 b l3 le_rfl) k c k2
  · exact l5 k k1 c

/-- A line for `H` is one for every weaker claim. -/
theorem KeyLine.imp (h : KeyLine N L a b H) {H' : ℕ → α → Prop} (hw : ∀ k x, a ≤ k → k ≤ b → H k x → H' k x) : KeyLine N L a b H' := by
  obtain ⟨date, ver, l1, ⟨l2, l3⟩, l4, l5⟩ := h.log
  have m := l1.mono.monotone
  refine ⟨date, ver, l1, ⟨l2, l3⟩, fun i hi k k1 k2 => hw k _ (l2 ▸ (m (Nat.zero_le i)).trans k1) (k2.le.trans ((m (show i + 1 ≤ L.size by omega)).trans l3)) (l4 i hi k k1 k2),
    fun k k1 k2 => hw k _ (l2 ▸ (m (Nat.zero_le _)).trans k1) k2 (l5 k k1 k2)⟩

/-- The new list of dates. -/
def putAt {β : Type} (f : ℕ → β) (n : ℕ) (g : ℕ → β) (i : ℕ) : β := if i ≤ n then f i else g i

/-- **A new version** at a key after the present one; the old log stays. -/
theorem KeyLine.push (h : KeyLine N L a b H) {s : ℕ} {x : α} (hs : b < s) (hx : H s x) (hw : ∀ y, H b y → ∀ k, b < k → k < s → H k y) (room : L.size < N) :
    KeyLine N (L.push s x).val a s H ∧ (L.push s x).val.size = L.size + 1 ∧ (L.push s x).cost ≤ Log.price.1.unit N 0 := by
  obtain ⟨date, ver, l1, ⟨l2, l3⟩, l4, l5⟩ := (h.wait (b' := s - 1) (by omega) fun y hy k k1 k2 => hw y hy k k1 (by omega)).log
  set date' := putAt date L.size fun i => s + (i - (L.size + 1)) with ed
  set ver' := putAt ver L.size fun _ => x with ev
  have m := l1.mono
  have dl : ∀ i ≤ L.size, date' i = date i := fun i hi => if_pos hi
  have vl : ∀ i ≤ L.size, ver' i = ver i := fun i hi => if_pos hi
  have dn : date' (L.size + 1) = s := by simp only [ed, putAt]; rw [if_neg (by omega)]; omega
  have vn : ver' (L.size + 1) = x := if_neg (by omega)
  have mono : StrictMono date' := strictMono_nat_of_lt_succ fun i => by
    rcases lt_trichotomy i L.size with c | c | c
    · rw [dl i c.le, dl (i + 1) c]; exact m (Nat.lt_succ_self i)
    · rw [c, dl _ le_rfl, dn]; omega
    · simp only [ed, putAt]; rw [if_neg (by omega), if_neg (by omega)]; omega
  have l1' : L.Is N date' ver' := ⟨l1.few, mono, by obtain ⟨F, t1, t2⟩ := l1.tab; exact ⟨F, t1, fun i hi => by rw [t2 i hi, dl i hi, vl i hi]⟩⟩
  obtain ⟨p, -, -⟩ := (Log.price.2 α N).2 L date' ver' l1'
  obtain ⟨p1, p2, p3⟩ := p s x room dn vn
  refine ⟨⟨date', ver', p1, ⟨by rw [dl 0 (Nat.zero_le _)]; exact l2, by rw [p2, dn]⟩, fun i hi k k1 k2 => ?_, fun k k1 k2 => ?_⟩, p2, p3⟩
  · rw [p2] at hi
    rw [dl i (by omega)] at k1
    rw [vl i (by omega)]
    rcases (show i ≤ L.size by omega).eq_or_lt with c | c
    · rw [c] at k1 k2 ⊢
      rw [dn] at k2
      exact l5 k k1 (by omega)
    · rw [dl (i + 1) c] at k2
      exact l4 i c k k1 k2
  · rw [p2, dn] at k1
    rw [p2, vn, show k = s by omega]; exact hx

/-- **The birth.** -/
theorem KeyLine.start (N a : ℕ) {x : α} (hx : H a x) : KeyLine N (Log.start N a x).val a a H ∧ (Log.start N a x).val.size = 0 ∧ (Log.start N a x).cost ≤ Log.price.1.unit N 0 := by
  obtain ⟨p1, p2, p3⟩ := (Log.price.2 α N).1 a x (fun i => a + i) (fun _ => x) (fun i j h => by simp only; omega) (by simp) rfl
  refine ⟨⟨_, _, p1, ⟨by simp, by rw [p2]; simp⟩, fun i hi => by rw [p2] at hi; omega, fun k k1 k2 => ?_⟩, p2, p3⟩
  rw [p2] at k1
  rw [show k = a by omega]; exact hx

end RangeLIS.Curve.Quest
