import RangeLIS.Machine.Rename
import RangeLIS.Machine.HeapSpace

/-!
# Programs whose equal parts are stored only once

`Final.Play` loads the programs as trees, each pair with an address of its own. A heap `T` in which a pair of the program stands for many equal parts is much smaller. `Play.share`: **if the words `c`, `p` of `T`
stand for `init` and `prog`, then every run from the start is also a run that starts in `T`**, with the same operations, answers, steps and with the same bound for the pairs in use.

The proof is `steps_rename` with a relation `R` that is a function: many addresses on the left are one on the right. So not more pairs can be reached on the right (`Within.share`).
-/

set_option autoImplicit false

namespace RangeLIS.Final

open Word
open RangeLIS.Machine.Sim (Rep)

variable {M : Machine} {R : ℕ → ℕ → Prop} {h h' g T : Heap} {S t : ℕ} {p p' x x' v c : Word}

theorem steps_share : ∀ (t : ℕ) {R : ℕ → ℕ → Prop} {s₁ s₁' s₂ : State}, Alike R s₁ s₂ → Single R → steps M t s₁ = some s₁' →
    ∃ s₂' R', steps M t s₂ = some s₂' ∧ (∀ a b, R a b → R' a b) ∧ Single R' ∧ Alike R' s₁' s₂'
  | 0, R, _, _, s₂, a, f, e => by cases e; exact ⟨s₂, R, rfl, fun _ _ r => r, f, a⟩
  | t + 1, _, _, _, _, a, f, e => by
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u', R1, f1, le1, s1, a1⟩ := step_rename a e1
    obtain ⟨s', R2, f2, le2, s2, a2⟩ := steps_share t a1 (s1 f) e2
    exact ⟨s', R2, Option.bind_eq_some_iff.2 ⟨u', f1, f2⟩, fun a b r => le2 a b (le1 a b r), s2, a2⟩

theorem steps_some {s' : State} (i : ℕ) : ∀ (t : ℕ) (s : State), i ≤ t → steps M t s = some s' → ∃ s₁, steps M i s = some s₁ := by
  induction i with
  | zero => exact fun _ s _ _ => ⟨s, rfl⟩
  | succ i ih =>
    intro t s le e
    obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨s₁, h⟩ := ih t u (by omega) e2
    exact ⟨s₁, Option.bind_eq_some_iff.2 ⟨u, e1, h⟩⟩

theorem Word.Rel.ptr {u : Word} {b : ℕ} (r : u.Rel R (ptr b)) : ∃ a, u = .ptr a ∧ R a b := by
  cases u with
  | num z => cases r
  | ptr a => obtain ⟨b', e, r⟩ := r; cases e; exact ⟨a, rfl, r⟩

/-- **Not more pairs can be reached.** -/
theorem Within.share {ds ds' : List Word} (w : Within h ds S) (s : Same R h g) (f : Single R) (e : ∀ w' ∈ ds', ∃ w ∈ ds, w.Rel R w') : Within g ds' S := by
  classical
  obtain ⟨F, h1, h2, h3⟩ := w
  let φ : ℕ → ℕ := fun a => if k : ∃ b, R a b then k.choose else 0
  have hφ : ∀ a b, R a b → φ a = b := fun a b r => by
    have k : ∃ b, R a b := ⟨b, r⟩
    simp only [φ, dif_pos k]
    exact f _ _ _ k.choose_spec r
  have mem : ∀ a b, a ∈ F → R a b → b ∈ (F.filter fun a => ∃ b, R a b).image φ := fun a b ha r => Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, b, r⟩, hφ _ _ r⟩
  refine ⟨(F.filter fun a => ∃ b, R a b).image φ, Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans h1), fun b hb => ?_, fun b hb p hp c hc => ?_⟩
  · obtain ⟨w, hw, r⟩ := e _ hb
    obtain ⟨a, ea, r'⟩ := r.ptr
    exact mem a b (h2 a (ea ▸ hw)) r'
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨ha, b, r⟩ := Finset.mem_filter.1 ha
    rw [hφ _ _ r] at hp
    obtain ⟨q, p', e1, e2, r1, r2⟩ := s a b r
    cases hp.symm.trans e2
    obtain hc | hc := hc
    · obtain ⟨a', ea, r'⟩ := Word.Rel.ptr (hc ▸ r1)
      exact mem a' c (h3 a ha q e1 a' (.inl ea)) r'
    · obtain ⟨a', ea, r'⟩ := Word.Rel.ptr (hc ▸ r2)
      exact mem a' c (h3 a ha q e1 a' (.inr ea)) r'

/-- A run of a program, in two heaps. -/
theorem Runs.share (s : Same R h g) (f : Single R) (rp : p.Rel R p') (rx : x.Rel R x') (run : Runs M S t h p x h' v) :
    ∃ g' v' R', Runs M S t g p' x' g' v' ∧ (∀ a b, R a b → R' a b) ∧ Single R' ∧ Same R' h' g' ∧ v.Rel R' v' := by
  obtain ⟨⟨c, z, e⟩, w⟩ := run
  have a : Alike R ⟨h, true, p, x, num 0⟩ ⟨g, true, p', x', num 0⟩ := ⟨s, rfl, rp, rx, rfl⟩
  obtain ⟨⟨g', b, c', v', k⟩, R', e', le, f', a'⟩ := steps_share t a f e
  obtain ⟨s', hb, -, rv, rk⟩ := a'
  cases (show b = false from hb)
  cases (show k = num z from rk)
  refine ⟨g', v', R', ⟨⟨c', z, e'⟩, fun i hi s₂ es => ?_⟩, le, f', s', rv⟩
  obtain ⟨s₁, hs⟩ := steps_some i t _ hi e
  obtain ⟨s₂', R1, e1, le1, f1, a1⟩ := steps_share i a f hs
  cases e1.symm.trans es
  refine (w i hi s₁ hs).share a1.heap f1 fun w' hw => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  exacts [⟨p, by simp, rp.mono le1⟩, ⟨s₁.code, by simp, a1.code⟩, ⟨s₁.val, by simp, a1.val⟩, ⟨s₁.stack, by simp, a1.stack⟩]

/-! ### Trees -/

/-- A new pair on the left, for one that is there on the right. -/
theorem Same.left (s : Same R h g) {u v u' v' : Word} {b : ℕ} (r1 : u.Rel R u') (r2 : v.Rel R v') (e : g[b]? = some (u', v')) : Same (Also R h.size b) (h.push (u, v)) g := by
  rintro a b' (r | ⟨rfl, rfl⟩)
  · obtain ⟨q, r, hq, hr, t1, t2⟩ := s a b' r
    have la := (Array.getElem?_eq_some_iff.1 hq).1
    exact ⟨q, r, by rw [Array.getElem?_push, ite_eq_right (by omega), hq], hr, t1.also, t2.also⟩
  · exact ⟨(u, v), (u', v'), by simp, e, r1.also, r2.also⟩

/-- The tree `t` is loaded on the left; on the right `w` stands for it already. -/
theorem load_left : ∀ (t : Tree) {R : ℕ → ℕ → Prop} {h : Heap} {w : Word}, Same R h g → Single R → Rep g w t.val →
    ∃ R', (∀ a b, R a b → R' a b) ∧ Single R' ∧ Same R' (t.load h).1 g ∧ (t.load h).2.Rel R' w
  | .num _, R, _, _, s, f, r => ⟨R, fun _ _ r => r, f, s, r⟩
  | .pair a b, _, _, _, s, f, ⟨p, _, _, e, hp, ru, rv⟩ => by
    subst e
    obtain ⟨R1, l1, f1, s1, r1⟩ := load_left a s f ru
    obtain ⟨R2, l2, f2, s2, r2⟩ := load_left b s1 f1 rv
    exact ⟨Also R2 _ p, fun a b r => .inl (l2 _ _ (l1 _ _ r)), f2.also s2 p, s2.left (r1.mono l2) r2 hp, rel_new _ _ _⟩

/-- The tree `t` is loaded on both sides. -/
theorem load_both : ∀ (t : Tree) {R : ℕ → ℕ → Prop} {h g : Heap}, Same R h g → Single R →
    ∃ R', (∀ a b, R a b → R' a b) ∧ Single R' ∧ Same R' (t.load h).1 (t.load g).1 ∧ (t.load h).2.Rel R' (t.load g).2
  | .num _, R, _, _, s, f => ⟨R, fun _ _ r => r, f, s, rfl⟩
  | .pair a b, _, _, _, s, f => by
    obtain ⟨R1, l1, f1, s1, r1⟩ := load_both a s f
    obtain ⟨R2, l2, f2, s2, r2⟩ := load_both b s1 f1
    exact ⟨Also R2 _ _, fun a b r => .inl (l2 _ _ (l1 _ _ r)), f2.also s2 _, s2.push (r1.mono l2) r2, rel_new _ _ _⟩

/-! ### Runs from the start -/

theorem Run.share {policy : List ℤ → Op} : ∀ (s : ℕ) {R : ℕ → ℕ → Prop} {h g : Heap} {d d' : Word} {seen : List ℤ} {es : List Event}, Same R h g → Single R → p.Rel R p' → d.Rel R d' →
    Run M p policy S s h d seen es → Run M p' policy S s g d' seen es
  | 0, _, _, _, _, _, _, _, _, _, _, _, r => r
  | s + 1, _, _, _, _, _, seen, _, sa, f, rp, rd, ⟨t, h', v, d₁, z, es', h1, h2, h3, h4⟩ => by
    obtain ⟨R1, l1, f1, s1, r1⟩ := load_both (policy seen).tree sa f
    obtain ⟨g', v', R3, run, l3, f3, s3, rv⟩ := h1.share (s1.push (rd.mono l1) r1) (f1.also s1 _) (rp.mono l1).also (rel_new _ _ _)
    obtain ⟨d₁', z', e, r3, r4⟩ := s3.at rv h2
    cases (show z' = num z from r4)
    exact ⟨t, g', v', d₁', z, es', run, e, h3, Run.share s s3 f3 (((rp.mono l1).also).mono l3) r3 h4⟩

/-- **The run in the small heap.** -/
theorem Play.share {L t₀ s : ℕ} {tape₀ tape : List ℕ} {init prog i : Tree} {A : List (Option ℤ)} {policy : List ℤ → Op} {es : List Event} (hc : Rep T c init.val) (hp : Rep T p prog.val)
    (play : Play L tape₀ tape init prog i A policy t₀ S s es) :
    ∃ h' d, Runs ⟨L, tape₀⟩ S t₀ ((Tree.pair (listOf (A.map cell)) i).load T).1 c ((Tree.pair (listOf (A.map cell)) i).load T).2 h' d ∧ Run ⟨L, tape⟩ p policy S s h' d [] es := by
  obtain ⟨-, -, -, h', d, run, runs⟩ := play
  obtain ⟨R1, l1, f1, s1, r1⟩ := load_left init (R := fun _ _ => False) (h := #[]) (fun _ _ r => r.elim) (fun _ _ _ r => r.elim) hc
  obtain ⟨R2, l2, f2, s2, r2⟩ := load_left prog s1 f1 hp
  obtain ⟨R3, l3, f3, s3, r3⟩ := load_both (Tree.pair (listOf (A.map cell)) i) s2 f2
  obtain ⟨g', d', R4, run', l4, f4, s4, rd⟩ := run.share s3 f3 ((r1.mono l2).mono l3) r3
  exact ⟨g', d', run', runs.share s s4 f4 ((r2.mono l3).mono l4) rd⟩

end RangeLIS.Final
