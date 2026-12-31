import RangeLIS.Curve.HonestEvent
import RangeLIS.Curve.HonestExpose

/-!
# What the loops of the searches write

**Paper:** `thm:levels`.

`change_vals`, `start_vals`: after a loop that changes (or starts) the searches of the generations of a list with different names, each of them has the value of its call, and all others are as before.  Every call reads the same desk: a loop changes only searches (`Tagged.ask`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {A A' : Maker}

/-- The generation number `i` with other searches. -/
theorem retag_val {s : GroupSt T A A'} {i : ℕ} {x : GenRec T} (hx : s.gens[i]? = some x) (n : Option T.name.St) : ({ s with gens := s.gens.setIfInBounds i { x with names := n } } : GroupSt T A A').searches i = n := by
  show ((s.gens.setIfInBounds i { x with names := n })[i]?).bind _ = _
  rw [(set_this hx _).2.2]; rfl

theorem change_val (f : T.name.St → Steps T.name.St) (g : Gen) (s : GroupSt T A A') : (changeT f g s).val.searches g.name = (s.searches g.name).map fun n => (f n).val := by
  rcases hx : s.gens[g.name]? with _ | ⟨b, t, _ | n⟩
  · have e : changeT f g s = return s := by unfold changeT; rw [hx]
    have h : s.searches g.name = none := by unfold GroupSt.searches; rw [hx]; rfl
    rw [e, val_pure, h]; rfl
  · have e : changeT f g s = return s := by unfold changeT; rw [hx]
    have h : s.searches g.name = none := by unfold GroupSt.searches; rw [hx]; rfl
    rw [e, val_pure, h]; rfl
  · have e : changeT f g s = (do let n' ← f n; let G ← writeA s.gens g.name ⟨b, t, some n'⟩; return { s with gens := G }) := by unfold changeT; rw [hx]
    have h : s.searches g.name = some n := by unfold GroupSt.searches; rw [hx]; rfl
    rw [e, h]
    exact retag_val hx (some (f n).val)

theorem start_val (q : Lent) (f : Bool × ℕ) (D : ℕ) (g : Gen) (s : GroupSt T A A') (h : g.name < s.gens.size) :
    (startT q f D g s).val.searches g.name = some (T.name.start (s.ask q) f.1 f.2 g D).val ∧ ∀ j, j ≠ g.name → (startT q f D g s).val.searches j = s.searches j := by
  have hx : s.gens[g.name]? = some s.gens[g.name] := Array.getElem?_eq_getElem h
  have e : startT q f D g s = (do let n ← T.name.start (s.ask q) f.1 f.2 g D; let G ← writeA s.gens g.name { s.gens[g.name] with names := some n }; return { s with gens := G }) := by unfold startT; rw [hx]
  rw [e]
  exact ⟨retag_val hx _, (retag hx _).2⟩

/-- **A loop of changes**: `F` is the program, with what it may read; `k` is the body of the loop. -/
theorem change_vals (q : Lent) (F : Desk₀ → Gen → T.name.St → Steps T.name.St) (k : Gen → GroupSt T A A' → Steps (GroupSt T A A')) (hk : ∀ g s, (k g s).val = (changeT (F (s.ask q) g) g s).val) :
    ∀ (L : List Gen) (s : GroupSt T A A'), (L.map Gen.name).Nodup → let r := (eachT k L s).val
      Tagged s r ∧ (∀ g ∈ L, r.searches g.name = (s.searches g.name).map fun n => (F (s.ask q) g n).val) ∧ ∀ i, i ∉ L.map Gen.name → r.searches i = s.searches i
  | [], s, _ => ⟨.refl s, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | g :: L, s, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨⟨a1, a2⟩, -⟩ := change_one (F (s.ask q) g) g s
    have a3 := change_val (F (s.ask q) g) g s
    rw [← hk g s] at a1 a2 a3
    obtain ⟨b1, b2, b3⟩ := change_vals q F k hk L (k g s).val hn.2
    refine ⟨a1.trans b1, fun g' hg' => ?_, fun i hi => ?_⟩
    · show (eachT k L (k g s).val).val.searches g'.name = _
      by_cases e : g'.name = g.name
      · have : g' = g := (List.mem_cons.1 hg').resolve_right fun h => hn.1 (e ▸ List.mem_map_of_mem h)
        subst this
        rw [b3 _ hn.1, a3]
      · have h := (List.mem_cons.1 hg').resolve_left fun h => e (h ▸ rfl)
        rw [b2 g' h, a2 _ e, a1.ask q]
    · rw [List.map_cons, List.mem_cons, not_or] at hi
      show (eachT k L (k g s).val).val.searches i = _
      rw [b3 i hi.2, a2 i hi.1]

/-- **A loop of first searches.** -/
theorem start_vals (q : Lent) (f : Bool × ℕ) (D : ℕ) : ∀ (L : List Gen) (s : GroupSt T A A'), (L.map Gen.name).Nodup → (∀ g ∈ L, g.name < s.gens.size) → let r := (eachT (startT q f D) L s).val
    Tagged s r ∧ (∀ g ∈ L, r.searches g.name = some (T.name.start (s.ask q) f.1 f.2 g D).val) ∧ ∀ i, i ∉ L.map Gen.name → r.searches i = s.searches i
  | [], s, _, _ => ⟨.refl s, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | g :: L, s, hn, hl => by
    rw [List.map_cons, List.nodup_cons] at hn
    have a1 := (start_one q f D g s).1
    obtain ⟨a3, a2⟩ := start_val q f D g s (hl g List.mem_cons_self)
    obtain ⟨b1, b2, b3⟩ := start_vals q f D L (startT q f D g s).val hn.2 fun g' h => by rw [a1.size]; exact hl g' (List.mem_cons_of_mem _ h)
    refine ⟨a1.trans b1, fun g' hg' => ?_, fun i hi => ?_⟩
    · show (eachT (startT q f D) L (startT q f D g s).val).val.searches g'.name = _
      by_cases e : g'.name = g.name
      · have : g' = g := (List.mem_cons.1 hg').resolve_right fun h => hn.1 (e ▸ List.mem_map_of_mem h)
        subst this
        rw [b3 _ hn.1, a3]
      · have h := (List.mem_cons.1 hg').resolve_left fun h => e (h ▸ rfl)
        rw [b2 g' h, a1.ask q]
    · rw [List.map_cons, List.mem_cons, not_or] at hi
      show (eachT (startT q f D) L (startT q f D g s).val).val.searches i = _
      rw [b3 i hi.2, a2 i hi.1]

end RangeLIS.Curve.Ind.Comp.Honest
