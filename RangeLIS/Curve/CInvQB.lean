import RangeLIS.Curve.CInvQA
import RangeLIS.Curve.HonestLogs

/-!
# The searches after one event, and after a new family of real names

**Paper:** `thm:levels`.

`event_vals`: a generation that sees the event and does not close is moved, a new one is started if there is a family, all others stay.  `next_vals`, `first_vals`: the same for `exposeT`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open DynLIS.CubeOuter (Price)
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Store

variable {T : Tools} {A A' : Maker}

theorem searches_same {s s' : GroupSt T A A'} (h : s'.gens = s.gens) (i : ℕ) : s'.searches i = s.searches i := by unfold GroupSt.searches; rw [h]

/-- **One event.** -/
theorem event_vals (q : Lent) (D : ℕ) (v : Ev) {s : GroupSt T A A'} {h : Hist} (ha : All s h) : let o := (T.log.event s.fx D v s.logs).val.2; let r := (eventT q D v s).val
    (∀ g ∈ o.1, Open s h g) → (o.1.map Gen.name).Nodup → (o.2.map Prod.fst).Sublist o.1 →
    let R := o.1.filter fun g => decide (g.name ∉ o.2.map fun x => x.1.name)
    ∃ N : List Base, bases r = bases s ++ N ∧ r.opens = s.opens ∧ (∀ g ∈ R, r.searches g.name = (s.searches g.name).map fun n => (T.name.move (r.ask q) g D v n).val) ∧
      (∀ i < s.gens.size, i ∉ R.map Gen.name → r.searches i = s.searches i) ∧
      ∀ f, s.fam = some f → ∀ b ∈ N, r.searches b.g.name = some (T.name.start (r.ask q) f.1 f.2 b.g D).val := by
  intro o r h1 h2 h3 R
  let s₀ : GroupSt T A A' := { s with logs := (T.log.event s.fx D v s.logs).val.1, clock := s.clock + 1 }
  have a0 : All s₀ h := ⟨ha.base, ha.kept, ha.apart, ha.fresh⟩
  obtain ⟨h', ⟨b1, b2⟩, b3, -⟩ := events_loop D v o.1 s₀ h a0 h1 h2
  have xn : (o.2.map fun x => x.1.name).Sublist (o.1.map Gen.name) := by
    have := h3.map Gen.name; rwa [List.map_map] at this
  obtain ⟨h'', c1, ⟨N, c2, c3⟩, -, -⟩ := closes_loop D o.2 _ h' b1 (fun x hx => by
    have hg : x.1 ∈ o.1 := h3.subset (List.mem_map_of_mem hx)
    obtain ⟨⟨k, e1, e2⟩, _⟩ := h1 _ hg
    exact ⟨⟨k, b2.keys ▸ e1, e2⟩, by rw [b3, if_pos (List.mem_map_of_mem hg)]⟩) (xn.nodup h2)
  let s₁ := (eachT (genEventT D v) o.1 s₀).val
  let u := closesT D o.2 s₁
  let s₂ : GroupSt T A A' := { u.val.2 with logs := (T.log.put u.val.1 u.val.2.logs).val }
  have c1' : All s₂ h'' := ⟨c1.base, c1.kept, c1.apart, c1.fresh⟩
  have g2 := b2.grow c2
  have d1 : (staysT o.2 o.1).val = R := (staysT_spec o.2 o.1).1
  have rn : (R.map Gen.name).Nodup := h2.sublist (List.filter_sublist.map _)
  let M := (eachT (fun g s' => changeT (T.name.move (s'.ask q) g D v) g s') R s₂).val
  obtain ⟨e1, e2, e3⟩ : Tagged s₂ M ∧ (∀ g ∈ R, M.searches g.name = (s₂.searches g.name).map fun n => (T.name.move (s₂.ask q) g D v n).val) ∧ ∀ i, i ∉ R.map Gen.name → M.searches i = s₂.searches i :=
    change_vals q (fun K g => T.name.move K g D v) _ (fun _ _ => rfl) R s₂ rn
  have hr : r = (match (eachT (fun g s' => changeT (T.name.move (s'.ask q) g D v) g s') (staysT o.2 o.1).val s₂).val.fam with
      | none => (return (eachT (fun g s' => changeT (T.name.move (s'.ask q) g D v) g s') (staysT o.2 o.1).val s₂).val : Steps (GroupSt T A A'))
      | some f => eachT (startT q f D) u.val.1 (eachT (fun g s' => changeT (T.name.move (s'.ask q) g D v) g s') (staysT o.2 o.1).val s₂).val).val := rfl
  rw [d1] at hr
  change r = (match M.fam with
      | none => (return M : Steps (GroupSt T A A'))
      | some f => eachT (startT q f D) u.val.1 M).val at hr
  have fam : M.fam = s.fam := e1.rest.2.2.2.1.trans g2.rest.2.2.2.1
  -- the old keys
  have k₂ : keys s₂ = keys s ++ N.map fun b => (b, none) := g2.keys
  have old : ∀ i < s.gens.size, s₂.searches i = s.searches i := fun i hi => by
    refine searches_keys ?_
    rw [k₂, List.getElem?_append_left (by rw [keys_length]; exact hi)]
  have bs : bases s₂ = bases s ++ N := g2.bases_eq
  have un : u.val.1 = N.map Base.g := c3
  have sz : ∀ g ∈ R, g.name < s.gens.size := fun g hg => by
    obtain ⟨⟨k, e1, _⟩, _⟩ := h1 g (List.mem_filter.1 hg).1
    have := (List.getElem?_eq_some_iff.1 e1).1
    rwa [keys_length] at this
  -- the numbers of the new ones
  have num : ∀ j b, N[j]? = some b → b.g.name = s.gens.size + j := fun j b hb => by
    have : (bases s₂)[s.gens.size + j]? = some b := by
      rw [bs, List.getElem?_append_right (by rw [bases_len]; omega), bases_len, Nat.add_sub_cancel_left]; exact hb
    rw [bases_get, Option.map_eq_some_iff] at this
    obtain ⟨x, x1, rfl⟩ := this
    exact (c1'.base _ x x1).1
  have nn : ((N.map Base.g).map Gen.name).Nodup := by
    rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij e
    have h1 := num i _ (List.getElem?_eq_getElem hi)
    have h2 := num j _ (List.getElem?_eq_getElem hj)
    simp only [Function.comp_apply] at e
    omega
  have nl : ∀ g ∈ N.map Base.g, s.gens.size ≤ g.name ∧ g.name < M.gens.size := fun g hg => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
    have := num j b hj
    have hj' := (List.getElem?_eq_some_iff.1 hj).1
    have l1 : (bases s₂).length = s.gens.size + N.length := by rw [bs, List.length_append, bases_len]
    rw [bases_len] at l1
    rw [e1.size]
    omega
  have op : M.opens = s.opens := e1.rest.2.2.2.2.1.trans g2.rest.2.2.2.2
  refine ⟨N, ?_⟩
  rcases hf : s.fam with _ | f
  · have er : r = M := by rw [hr, fam, hf]; rfl
    rw [er]
    refine ⟨e1.bases_eq.trans bs, op, fun g hg => ?_, fun i hi hn => ?_, fun f hf' => by cases hf'⟩
    · rw [e2 g hg, old _ (sz g hg), e1.ask q]
    · rw [e3 i hn, old i hi]
  · have er : r = (eachT (startT q f D) (N.map Base.g) M).val := by rw [hr, fam, hf, un]
    obtain ⟨t1, t2, t3⟩ := start_vals q f D (N.map Base.g) M nn fun g hg => (nl g hg).2
    rw [← er] at t1 t2 t3
    have out : ∀ i < s.gens.size, i ∉ (N.map Base.g).map Gen.name := fun i hi hn => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
      exact absurd (nl g hg).1 (by omega)
    refine ⟨(e1.trans t1).bases_eq.trans bs, t1.rest.2.2.2.2.1.trans op, fun g hg => ?_, fun i hi hn => ?_, fun f' hf' b hb => ?_⟩
    · rw [t3 _ (out _ (sz g hg)), e2 g hg, old _ (sz g hg), (e1.trans t1).ask q]
    · rw [t3 i (out i hi), e3 i hn, old i hi]
    · cases hf'
      rw [t2 b.g (List.mem_map_of_mem hb), t1.ask q]

/-- **The next family of real names.** -/
theorem next_vals {P : Price} (hP : TableGood Table.Is P) {s : GroupSt T A A'} {V : List Gen} {w κ : ℕ} (h : Seer s V w κ) (q : Lent) (D : ℕ) (L : List Shift) {f : Bool × ℕ} (hf : s.fam = some f) : let r := (exposeT q D L s).val
    r.opens = s.opens ∧ (∀ g ∈ V, cutting L g ≠ [] → r.searches g.name = (s.searches g.name).map fun n => (T.name.set (r.ask q) g D (cutting L g) n).val) ∧
      ∀ i, (∀ g ∈ V, cutting L g ≠ [] → g.name ≠ i) → r.searches i = s.searches i := by
  intro r
  obtain ⟨F, a1, a2, -, -⟩ := deal hP h L
  let B := (dealT s L).val.1
  let M := (dealT s L).val.2
  let s₀ : GroupSt T A A' := { s with fam := some (true, D) }
  have e : r = (eachT (fun g s' => do
      let l ← B.get g.name
      changeT (T.name.set (s'.ask q) g D (l.getD [])) g s') M s₀).val := by show (exposeT q D L s).val = _; unfold exposeT; rw [hf]; rfl
  obtain ⟨b1, b2, b3⟩ := change_vals q (fun K g => T.name.set K g D ((B.get g.name).val.getD [])) (fun g s' => do
      let l ← B.get g.name
      changeT (T.name.set (s'.ask q) g D (l.getD [])) g s') (fun g s' => rfl) M s₀ a2.nodup
  rw [← e] at b1 b2 b3
  refine ⟨b1.rest.2.2.2.2.1, fun g hg hc => ?_, fun i hi => ?_⟩
  · have gb : (B.get g.name).val.getD [] = cutting L g := by
      have c1 := ((hP (List Shift) s.gens.size 0 s.gens.size (Int.natCast_nonneg _) (by omega)).2 B F a1 g.name (Int.natCast_nonneg _) (by exact_mod_cast h.names.2 g hg)).1.1
      rw [c1, a2.get g hg, if_neg hc]; rfl
    rw [b2 g ((a2.mem g).2 ⟨hg, hc⟩), gb, b1.ask q]; rfl
  · rw [b3 i fun hn => ?_]; · rfl
    obtain ⟨g, hg, e⟩ := List.mem_map.1 hn
    exact hi g ((a2.mem g).1 hg).1 ((a2.mem g).1 hg).2 e

/-- **The first family of real names.** -/
theorem first_vals {s : GroupSt T A A'} (q : Lent) (D : ℕ) (L : List Shift) (hf : s.fam = none) {V : List Gen} (hV : ((T.log.kit s.logs).all D).val = V) (hn : (V.map Gen.name).Nodup) (hl : ∀ g ∈ V, g.name < s.gens.size) : let r := (exposeT q D L s).val
    r.opens = s.opens ∧ ∀ g ∈ V, r.searches g.name = some (T.name.start (r.ask q) true D g D).val := by
  intro r
  have e : r = (eachT (startT q (true, D) D) V { s with fam := some (true, D) }).val := by show (exposeT q D L s).val = _; unfold exposeT; rw [hf, ← hV]; rfl
  obtain ⟨b1, b2, -⟩ := start_vals q (true, D) D V { s with fam := some (true, D) } hn hl
  rw [← e] at b1 b2
  exact ⟨b1.rest.2.2.2.2.1, fun g hg => by rw [b2 g hg, b1.ask q]⟩

end RangeLIS.Curve.Ind.Comp.Honest
