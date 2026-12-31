import RangeLIS.Curve.AStep

/-!
# The invariant after the next event (`inv_step`) and after the birth (`inv_start`)

**Paper:** `lem:regions`, `def:group`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.PaperText.Below (Ev)

variable {n N S Qs K m : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {st : LogSt}

theorem range_push {α : Type} (f : ℕ → α) (k : ℕ) (x : α) (h : x = f k) : ((List.range k).map f).toArray.push x = ((List.range (k + 1)).map f).toArray := by
  rw [List.push_toArray, List.range_succ, List.map_append, h]; rfl

theorem inv_step (L : Live n N fx Q v) (hm : m < N) (I : Inv n S Qs K fx Q v m st) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : 1 ≤ Qs) {E : List Gen}
    (hE : Born K (m + 1) st.gens.size (eventT fx (v m).1 (v m).2 st).val.1.wait E) : let st' := (putT E (eventT fx (v m).1 (v m).2 st).val.1).val
    Inv n S Qs K fx Q v (m + 1) st' ∧ (∀ s ≤ m, st'.tree s = st.tree s) ∧ (∀ i < st.gens.size, genOf st'.gens i = genOf st.gens i) ∧
      st'.gens.size = st.gens.size + E.length ∧ (∀ i (h : i < E.length), genOf st'.gens (st.gens.size + i) = E[i]) := by
  obtain ⟨s0, s1, s2, s3, s4, _⟩ := mid_see L hm I
  obtain ⟨u1, _, _, t⟩ := mid_turn L hm I hS.2
  have fr := fresh_step L hm I hS.2
  have ev := (event_val I).1
  set z := (v m).2.c
  set P := ((st.tree m).pathT z.2 fx.I.d fx.I.e).val
  set G := (seeT z (v m).2.ins P st.gens).val
  set R := (st.recs.addT fx.b 0 z.2).val
  set tt := (turnT fx.N.S fx.b R G z.2 (st.tree m) fx.I.d fx.I.e st.gens.size).val
  have shV : ∀ x ∈ tt.2.1, x.i ∈ (st.tree m).list := fun x hx => t.moved.shut_mem (List.mem_map_of_mem hx)
  have ran := (I.fits m le_rfl).2.2
  obtain ⟨e1, e2, e3, _⟩ := end_spec fx.I.b (m + 1) tt.2.1 G (t.moved.order.nodup ((I.fits m le_rfl).2.1.filter _)) fun x hx => by rw [show G.size = _ from s1]; exact ran _ (shV x hx)
  set G₂ := (endT fx.I.b (m + 1) tt.2.1 G).val
  have wt : (eventT fx (v m).1 (v m).2 st).val.1.wait = newOf tt.2.1 := by rw [ev]
  rw [wt] at hE fr
  obtain ⟨n1, n2, n3, _⟩ := enters_spec fx Qs (newOf tt.2.1) E G₂ hE.len
  set G₃ := (entersT fx Qs (newOf tt.2.1) E G₂).val
  have z2 : G₂.size = st.gens.size := e1.trans s1
  have z3 : G₃.size = st.gens.size + (newOf tt.2.1).length := by rw [show G₃.size = _ from n1, z2]
  have ev' : (putT E (eventT fx (v m).1 (v m).2 st).val.1).val = { st with ys := st.ys.push z.2, dates := st.dates.push ((v m).1 : ℤ), trees := st.trees.push tt.1, recs := R, gens := G₃, wait := [] } := by
    rw [ev]; simp only [putT, val_bind, val_pure, I.fix.1, I.fix.2.1]; rfl
  intro st'
  have hst : st' = _ := ev'
  have hg : st'.gens = G₃ := by rw [hst]
  have tr : ∀ s ≤ m, st'.tree s = st.tree s := fun s hs => by rw [hst]; exact tree_push (by rw [I.trees]; omega)
  have tn : st'.tree (m + 1) = tt.1 := by
    rw [hst]; show (st.trees.push tt.1).getD (m + 1) _ = _
    rw [← I.trees, Array.getD_eq_getD_getElem?, Array.getElem?_push_size]; rfl
  -- old and new records
  have old : ∀ i < st.gens.size, G₃[i]? = G₂[i]? := fun i hi => n2 i (by omega)
  have new : ∀ i (h : i < (newOf tt.2.1).length) (h' : i < E.length), G₃[st.gens.size + i]? = some (enterT fx Qs (newOf tt.2.1)[i] E[i]).val := fun i h h' => by have := n3 i h h'; rwa [z2] at this
  have newOk := fun i (h : i < (newOf tt.2.1).length) (h' : i < E.length) => enter_ok L hm hS hQ (fr _ (List.getElem_mem h)) (hE.each i h h')
  have go : ∀ i < st.gens.size, genOf G₃ i = genOf st.gens i := fun i hi => by
    rw [← s3 i]
    unfold genOf
    rw [old i hi]
    by_cases q : i ∈ tt.2.1.map Shut.i
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 q
      rw [e2 x hx]; cases G[x.i]? <;> rfl
    · rw [e3 i q]
  have gn : ∀ i (h : i < E.length), genOf G₃ (st.gens.size + i) = E[i] := fun i h => by
    rw [genOf_some (new i (by rw [hE.len]; exact h) h)]; exact (newOk i (by rw [hE.len]; exact h) h).1
  have fed : Fed (genOf G₃) (m + 1) st.gens.size (newOf tt.2.1) := fun i h => by
    have h' : i < E.length := by rw [← hE.len]; exact h
    rw [gn i h']; exact (hE.each i h h').1
  have agr : ∀ i ∈ (st.tree m).list, genOf G₃ i = genOf G i := fun i hi => by rw [go i (ran i hi), s3 i]
  have nx := t.moved.next
  refine ⟨⟨by rw [hst]; exact ⟨I.fix.1, I.fix.2.1, rfl⟩, ?_, ?_, ?_, by rw [hst]; exact u1, fun i r hr => ?_, fun s hs => ?_, fun s hs => ?_⟩, tr, fun i hi => by rw [hg]; exact go i hi, by rw [hg, z3, hE.len], fun i h => by rw [hg]; exact gn i h⟩
  · rw [hst]; show st.ys.push z.2 = _
    rw [I.ys]; exact range_push _ _ _ (yOf_succ _ _ _).symm
  · rw [hst]; show st.dates.push _ = _
    rw [I.dates]; exact range_push (fun i => ((v i).1 : ℤ)) _ _ rfl
  · rw [hst]; show (st.trees.push _).size = _
    rw [Array.size_push, I.trees]
  · -- one record
    rw [hg] at hr
    have mem' : ∀ j, j ∈ (st'.tree (m + 1)).list ↔ (j ∈ (st.tree m).list ∧ j ∉ tt.2.1.map Shut.i) ∨ (st.gens.size ≤ j ∧ j < tt.2.2) := fun j => by rw [tn]; exact t.moved.mem j
    by_cases hi : i < st.gens.size
    · rw [old i hi] at hr
      by_cases hT : i ∈ (st.tree m).list
      · obtain ⟨r₁, a1, M⟩ := s4 i hT
        have bi : ∀ s ≤ m, i ∈ (st.tree s).list ↔ r₁.g.birth ≤ s := by
          obtain ⟨_, b⟩ := I.logs i _ (Array.getElem?_eq_getElem hi)
          have eg : (st.gens[i]).g = r₁.g := by rw [← genOf_some (Array.getElem?_eq_getElem hi), ← s3 i, genOf_some a1]
          rcases b with b | ⟨w, b, c⟩
          · rw [← eg]; exact b.2.2
          · have := (c m le_rfl).1 hT; have := b.dates; omega
        by_cases q : i ∈ tt.2.1.map Shut.i
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 q
          have sh := t.moved.shut x hx
          obtain ⟨r₂, b1, b2, b3, b4⟩ := sh.gen
          rw [a1] at b1; obtain rfl := Option.some.inj b1
          rw [e2 x hx, a1] at hr
          obtain rfl := Option.some.inj hr
          have se := sh.sees
          rw [b2] at se
          refine ⟨⟨M.log.name, M.log.dom, M.log.birth, M.log.cut, M.log.quota, M.log.size, M.log.base, M.log.tabs⟩, Or.inr ⟨m + 1, ⟨rfl, ⟨Nat.lt_succ_of_le M.born, le_rfl⟩, by rw [yOf_succ]; exact se, M.before, ?_, ?_⟩, fun s hs => ?_⟩⟩
          · show r₁.quota ≤ cnt fx.I.d v r₁.g.dom r₁.g.birth (m + 1)
            rw [← M.alive.seen]; exact b4
          · show some _ = some _
            rw [b3, (M.alive.list L hm).1]; rfl
          · show _ ↔ r₁.g.birth ≤ s ∧ s < m + 1
            rcases Nat.lt_or_ge m s with h | h
            · obtain rfl : s = m + 1 := by omega
              rw [mem']; constructor
              · rintro (h | h)
                · exact absurd q h.2
                · omega
              · omega
            · rw [tr s h, bi s h]; omega
        · rw [e3 i q, a1] at hr
          obtain rfl := Option.some.inj hr
          have lt : r₁.seen < r₁.quota := by
            by_contra c
            by_cases se : r₁.g.dom.Sees z.2
            · exact q (t.moved.all i hT r₁ a1 se (not_lt.1 c))
            · have := M.alive.seen
              rw [cnt_succ _ _ M.born, if_neg se] at this
              have := M.before; omega
          refine ⟨M.log, Or.inl ⟨M.alive, lt, fun s hs => ?_⟩⟩
          rcases Nat.lt_or_ge m s with h | h
          · obtain rfl : s = m + 1 := by omega
            exact ⟨fun _ => M.log.birth, fun _ => (mem' i).2 (Or.inl ⟨hT, q⟩)⟩
          · rw [tr s h, bi s h]
      · have q : i ∉ tt.2.1.map Shut.i := fun q => hT (t.moved.shut_mem q)
        rw [e3 i q, show G[i]? = _ from s2 i hT] at hr
        obtain ⟨a, b⟩ := I.logs i r hr
        rcases b with b | ⟨w, b, c⟩
        · exact absurd ((b.2.2 m le_rfl).2 a.birth) hT
        · refine ⟨a.later (Nat.le_succ _), Or.inr ⟨w, ⟨b.stop, ⟨b.dates.1, b.dates.2.trans (Nat.le_succ _)⟩, b.sees, b.before, b.after, b.index⟩, fun s hs => ?_⟩⟩
          rcases Nat.lt_or_ge m s with h | h
          · obtain rfl : s = m + 1 := by omega
            rw [mem']; have := b.dates; constructor
            · rintro (h | h)
              · exact absurd h.1 hT
              · omega
            · omega
          · rw [tr s h, c s h]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
      have h3 : st.gens.size + j < G₃.size := by
        by_contra c
        rw [Array.getElem?_eq_none (not_lt.1 c)] at hr; cases hr
      have h1 : j < (newOf tt.2.1).length := by omega
      have h2 : j < E.length := by rw [← hE.len]; exact h1
      rw [new j h1 h2] at hr
      obtain rfl := Option.some.inj hr
      obtain ⟨a, b, c, d⟩ := newOk j h1 h2
      have bi : ((enterT fx Qs (newOf tt.2.1)[j] E[j]).val).g.birth = m + 1 := by rw [a]; exact (hE.each j h1 h2).1.2
      refine ⟨b, Or.inl ⟨c, d, fun s hs => ?_⟩⟩
      rw [bi]
      rcases Nat.lt_or_ge m s with h | h
      · obtain rfl : s = m + 1 := by omega
        exact ⟨fun _ => le_rfl, fun _ => (mem' _).2 (Or.inr ⟨by omega, by omega⟩)⟩
      · rw [tr s h]
        exact ⟨fun q => absurd ((I.fits s h).2.2 _ q) (by omega), fun q => by omega⟩
  · -- the trees
    rcases Nat.lt_or_ge m s with h | h
    · obtain rfl : s = m + 1 := by omega
      rw [tn]
      refine ⟨?_, t.moved.nodup, fun i hi => ?_⟩
      · have := t.fits (genOf G₃) (m + 1) agr fed
        unfold boxAt; rw [hg]; exact this
      · rw [hg, z3]
        rcases (t.moved.mem i).1 hi with q | q
        · have := ran i q.1; omega
        · omega
    · rw [tr s h]
      obtain ⟨a, b, c⟩ := I.fits s h
      refine ⟨a.congr fun i hi => ?_, b, fun i hi => by rw [hg, z3]; have := c i hi; omega⟩
      unfold boxAt; rw [hg, go i (c i hi)]
  · have vs : ∀ s ≤ m, st'.V s = st.V s := fun s h => by
      unfold LogSt.V; rw [tr s h, hg]; exact List.map_congr_left fun i hi => go i ((I.fits s h).2.2 i hi)
    rw [vs s (by omega)]
    rcases Nat.lt_or_ge s m with h | h
    · rw [vs (s + 1) (by omega)]; exact I.turn s h
    · obtain rfl : s = m := by omega
      rw [yOf_succ]
      have := t.moved.step (genOf G₃) (s + 1) agr fed
      unfold LogSt.V; rw [tn, hg]
      rwa [List.map_congr_left (g := genOf st.gens) fun i _ => s3 i] at this

end RangeLIS.Curve.Ind.Logs
