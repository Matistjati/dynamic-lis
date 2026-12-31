import RangeLIS.PaperText.EAnswersExample

/-!
# `E*.lean`, part 41: one epoch in which everything occurs: a high rectangle, a log that is not empty, pieces that were built again

So the theorem on the answers (`text_answers`) speaks of these cases.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open Finset

namespace Whole

open RangeLIS.Gap (slotN)
open E (gridPts lisT)

namespace Occur

/-- the point `c` disappears and appears again, in turns (`b`: it appears first) -/
def tog (c : Pt) : ℕ → Bool → List Ev
  | 0, _ => []
  | k + 1, b => ⟨c, b⟩ :: tog c k (!b)

theorem tog_length (c : Pt) : ∀ k b, (tog c k b).length = k
  | 0, _ => rfl
  | k + 1, b => by rw [tog, List.length_cons, tog_length c k]

theorem tog_c {c : Pt} : ∀ {k b} {e : Ev}, e ∈ tog c k b → e.c = c
  | 0, _, e, h => by simp [tog] at h
  | k + 1, b, e, h => by
    rw [tog, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact tog_c h

theorem tog_ok {c : Pt} : ∀ (k : ℕ) (b : Bool) (P : Finset Pt), OneEach P → (if b then c ∉ P ∧ OneEach (insert c P) else c ∈ P) → OkRun P (tog c k b)
  | 0, _, _, _, _ => trivial
  | k + 1, true, P, h, h2 => by
    simp only [ite_true] at h2
    exact ⟨by simpa [Ev.Ok] using h2, tog_ok k false _ (by simpa [Ev.app] using h2.2) (by simp [Ev.app])⟩
  | k + 1, false, P, h, h2 => by
    have h3 : c ∈ P := by simpa using h2
    refine ⟨by simpa [Ev.Ok] using h3, tog_ok k true _ (by simpa [Ev.app] using h.subset (erase_subset _ _)) ?_⟩
    simpa [Ev.app, insert_erase h3] using h

/-- the piece `L` was built again, or it had all `j` events since the start of the epoch -/
def J {r : ℕ} (S : ℕ) (L : ℤ × ℤ) (j : ℕ) (st : RouteSt r) : Prop := 1 ≤ st.built L ∨ (st.age L = j ∧ j < S)

theorem J_step {r Q : ℕ} {D : RouteData r} {χ : Fin Q → ℕ} {L : ℤ × ℤ} {j : ℕ} {st : RouteSt r} {e : Ev} (h1 : D.inRange e) (h2 : RouteData.meets e L) (h : J D.S L j st) : J D.S L (j + 1) (D.step χ st e) := by
  unfold J RouteData.step at *
  rw [ite_eq_left h1]
  dsimp only
  simp only [h2, true_and, ite_true]
  by_cases a : st.age L + 1 = D.S
  · simp only [a, ite_true]; left; omega
  · simp only [a, ite_false]; omega

theorem J_run {r Q : ℕ} {D : RouteData r} {χ : Fin Q → ℕ} {L : ℤ × ℤ} : ∀ (es : List Ev) (j : ℕ) (st : RouteSt r), (∀ e ∈ es, D.inRange e ∧ RouteData.meets e L) → J D.S L j st → J D.S L (j + es.length) (D.run χ st es)
  | [], j, st, _, h => h
  | e :: es, j, st, h1, h => by
    have := J_run (χ := χ) es (j + 1) (D.step χ st e) (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (J_step (h1 e List.mem_cons_self).1 (h1 e List.mem_cons_self).2 h)
    rw [List.length_cons, show j + (es.length + 1) = j + 1 + es.length by omega]; exact this

theorem J_renew {D : LowData} {L : ℤ × ℤ} {j : ℕ} {st : LowSt} (h : J D.S L j st.f) : J D.S L j (D.renew st) := by
  unfold J LowData.renew at *
  dsimp only
  by_cases a : D.S ≤ 2 * st.f.age L
  · simp only [a, ite_true]; left; omega
  · simp only [a, ite_false]; exact h

/-- the log has `j mod G` entries -/
def K (G j : ℕ) (st : LowSt) : Prop := st.log.length < G ∧ ∃ q, j = q * G + st.log.length

theorem low_step {D : LowData} {Q : ℕ} {χ : Fin Q → ℕ} {L : ℤ × ℤ} {j : ℕ} {st : LowSt} {e : Ev} (hG : 1 ≤ D.G) (h1 : D.fwd.inRange e) (h2 : RouteData.meets e L)
    (h : J D.S L j st.f ∧ K D.G j st) : J D.S L (j + 1) (D.step χ st e).f ∧ K D.G (j + 1) (D.step χ st e) := by
  obtain ⟨a, b, q, c⟩ := h
  have a' : J D.S L (j + 1) (D.fwd.step χ st.f e) := J_step h1 h2 a
  unfold LowData.step
  simp only [ite_eq_left h1]
  by_cases f : st.log.length + 1 = D.G
  · rw [ite_eq_left f]
    refine ⟨J_renew a', ?_, q + 1, ?_⟩
    · exact hG
    · change j + 1 = (q + 1) * D.G + 0; rw [add_mul, one_mul]; omega
  · rw [ite_eq_right f]
    refine ⟨a', ?_, q, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton]; omega

theorem low_run {D : LowData} {Q : ℕ} {χ : Fin Q → ℕ} {L : ℤ × ℤ} (hG : 1 ≤ D.G) : ∀ (es : List Ev) (j : ℕ) (st : LowSt), (∀ e ∈ es, D.fwd.inRange e ∧ RouteData.meets e L) →
    J D.S L j st.f ∧ K D.G j st → J D.S L (j + es.length) (D.run χ st es).f ∧ K D.G (j + es.length) (D.run χ st es)
  | [], j, st, _, h => h
  | e :: es, j, st, h1, h => by
    have := low_run (χ := χ) hG es (j + 1) (D.step χ st e) (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (low_step hG (h1 e List.mem_cons_self).1 (h1 e List.mem_cons_self).2 h)
    rw [List.length_cons, show j + (es.length + 1) = j + 1 + es.length by omega]; exact this

theorem path_meets {S : ℕ} {X c : ℤ} : ∀ (Ls : List (ℤ × ℤ)) (a : ℤ), PathOk S X a Ls → a < c → c ≤ X → ∃ L ∈ Ls, L.1 < c ∧ c ≤ L.2
  | [], a, h, h1, h2 => by have : a = X := h; omega
  | L :: Ls, a, h, h1, h2 => by
    obtain ⟨e, l, -, h'⟩ := h
    by_cases q : c ≤ L.2
    · exact ⟨L, List.mem_cons_self, by omega, q⟩
    · obtain ⟨L', m, k⟩ := path_meets Ls L.2 h' (by omega) h2
      exact ⟨L', List.mem_cons_of_mem _ m, k⟩

theorem par27 {n : ℕ} (hn : n = 2 ^ 27) : textPar n = ⟨8, 512, n, slotN n⟩ := by
  have : Nat.find (exists_size n) = 3 := by
    refine (Nat.find_eq_iff _).2 ⟨⟨by norm_num, by rw [hn]; norm_num⟩, fun m hm h => ?_⟩
    have := h.2
    interval_cases m <;> (rw [hn] at this; norm_num at this)
  unfold textPar; rw [this]; norm_num

end Occur
open Occur

/-- **One epoch in which everything occurs**, with the sizes of the text for `n = 2^27` and the increasing array, for *every* `χ`. There are `S + 2 = 4098` possible events, fewer than `E` (one point disappears and appears in turns), after which the first epoch still goes on, and
* the outer partition has a high rectangle, and in the forward routes of its layers every piece that contains the slot of this point has been built again;
* the search sends some pair `(x,z)` to a low rectangle whose log is not empty, and whose forward route has built a piece again.
The events are given as events of points. That assignments can produce them (the same value again to the position `2^26`) is by argument, not in Lean. -/
theorem all_occur {n : ℕ} (hn : n = 2 ^ 27) {Q : ℕ} (χ : Fin Q → ℕ) : let g := textPar n
    let P₀ := gridPts n g.X (E.cont (fileAt n (fun i => (i : ℤ)) []).slots)
    ∃ es : List Ev, OkRun P₀ es ∧ (∀ e ∈ es, EvIn g.X g.n e) ∧ es.length = g.S + 2 ∧ es.length < g.E ∧
      es.foldl Mem.event (Mem.new g χ P₀) = ⟨P₀, (Epoch.start g χ P₀).run es⟩ ∧
      (∃ η ∈ terms P₀ 0 g.X (g.S ^ 2) g.H 0 n, η.isHigh ∧ ∀ q L, (∀ e ∈ es, RouteData.meets e L) → 1 ≤ (((Epoch.start g χ P₀).run es).fwd η q).built L) ∧
      ∃ x z : ℤ, 0 ≤ x ∧ x ≤ z ∧ z ≤ n ∧ find P₀ 0 g.X (g.S ^ 2) g.H g.n 0 g.n x z = .low 0 n ∧ (((Epoch.start g χ P₀).run es).low 0 n).log ≠ [] ∧
        ∃ L ∈ (lowData g P₀ 0 n).pathF, 1 ≤ (((Epoch.start g χ P₀).run es).low 0 n).f.built L := by
  intro g P₀
  have n1 : 1 ≤ n := by rw [hn]; exact Nat.one_le_two_pow
  have ok : g.Ok := textPar_ok n1
  have hg : g = ⟨8, 512, n, slotN n⟩ := par27 hn
  have gn : g.n = n := rfl
  have gX : g.X = slotN n := rfl
  have hS : g.S = 4096 := by rw [hg]; norm_num [Par.S]
  have hE : g.E = 32768 := by rw [hg]; norm_num [Par.E, Par.S]
  have hH : g.H = 262144 := by rw [hg]; norm_num [Par.H]
  have hG : g.G = 512 := by rw [hg]
  have fact := ((file_facts n1 fun i => (i : ℤ)).2 [] fun _ h => by cases h).1
  have one : OneEach P₀ := one_grid fact.1
  have grid : InGrid g.X n P₀ := in_grid fact.1
  have up : ∀ k : ℕ, k ≤ n → k ≤ tr P₀ 0 g.X 0 k := by
    intro k hk
    have h1 := E.eq_below_answer fact.1 fact.2 le_rfl hk
    rw [ch_same] at h1
    refine lisT_id.trans (h1.le.trans_eq ?_)
    simp only [Nat.cast_one, sub_self]; rfl
  have hm : mid 0 n = ((2 ^ 26 : ℕ) : ℤ) := by unfold mid; rw [hn]; norm_num
  have k2 : 2 ^ 26 ≤ n := by rw [hn]; norm_num
  have h1 := up _ k2
  have h3 : ¬ (btw P₀ (0, 0) (g.X, n)).card ≤ g.S ^ 2 := by
    have := (up n le_rfl).trans (ch_le_card _ _)
    rw [hS]; intro h; have := this.trans h; rw [hn] at this; norm_num at this
  have h4 : ¬ (tr P₀ 0 g.X 0 (mid 0 n) < 256 * g.H ∧ tr P₀ 0 g.X (mid 0 n) n < 256 * g.H) := by
    rw [hm, hH]; intro h; have := h.1; omega
  have root : ∀ η ∈ insert (Term.low 0 n) (highs P₀ 0 g.X g.H 0 n), η ∈ terms P₀ 0 g.X (g.S ^ 2) g.H 0 n := by
    intro η hη
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' n1
    unfold terms
    rw [show ((n : ℤ) - 0).toNat = k + 1 by omega, termsAux, ite_eq_right h3]
    exact mem_union_left _ hη
  have low := root _ (mem_insert_self _ _)
  have V1 : 1 ≤ g.H := by rw [hH]; norm_num
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := low_shape V1 (by positivity) low
  -- the point with the height `2^26`
  obtain ⟨c, hc, hc2⟩ : ∃ c ∈ P₀, c.2 = mid 0 n := by
    obtain ⟨j, hj⟩ := fact.2 (2 ^ 26) (Nat.one_le_two_pow) k2
    exact ⟨((j : ℤ), ((2 ^ 26 : ℕ) : ℤ)), (E.mem_gridPts fact.1).2 ⟨j, _, hj, rfl⟩, hm.symm⟩
  have cg := grid c hc
  set es := tog c (g.S + 2) false with hes
  have len : es.length = g.S + 2 := tog_length _ _ _
  have ec : ∀ e ∈ es, e.c = c := fun e he => tog_c he
  have hlen : es.length < g.E := by rw [len, hS, hE]; norm_num
  obtain ⟨-, -, -, pl, pf, -⟩ := Epoch.run_parts es (Epoch.start g χ P₀)
  refine ⟨es, tog_ok _ _ _ one (by simpa using hc), fun e he => ?_, len, hlen, ?_, ?_, ?_⟩
  · unfold EvIn; rw [ec e he]; exact cg
  · -- no new epoch
    have key : ∀ (l : List Ev) (M : Epoch g χ P₀), M.age + l.length < g.E → l.foldl Mem.event (⟨P₀, M⟩ : Mem g χ) = ⟨P₀, M.run l⟩ := by
      intro l
      induction l with
      | nil => intro M _; rfl
      | cons e l ih =>
        intro M h
        rw [List.length_cons] at h
        rw [List.foldl_cons, Mem.event_old (by change ¬ M.age + 1 = g.E; omega)]
        exact ih (M.step e) (by change M.age + 1 + l.length < g.E; omega)
    exact key es (Epoch.start g χ P₀) (by change 0 + es.length < g.E; omega)
  · set η := Term.high 0 n (cls g.H (tr P₀ 0 g.X 0 (mid 0 n))) (cls g.H (tr P₀ 0 g.X (mid 0 n) n)) with hη
    have mη : η ∈ highs P₀ 0 g.X g.H 0 n := mem_highs.2 ⟨0, n, le_rfl, by rw [hm]; positivity, by rw [hm]; exact_mod_cast k2, le_rfl, h4, rfl⟩
    refine ⟨η, root η (mem_insert_of_mem mη), rfl, fun q L hL => ?_⟩
    have r0 : (0 : ℤ) ∈ η.rows P₀ 0 g.X g.H := by
      simp only [hη, Term.rows, mem_filter, mem_Ico]; exact ⟨⟨le_rfl, by rw [hm]; positivity⟩, trivial⟩
    have e0 : (n : ℤ) ∈ η.ends P₀ 0 g.X g.H := by
      simp only [hη, Term.ends, mem_filter, mem_Icc]; exact ⟨⟨by rw [hm]; exact_mod_cast k2, le_rfl⟩, trivial⟩
    have b1 : η.x₁ P₀ 0 g.X g.H ≤ 0 := lo_le r0
    have b2 : (n : ℤ) ≤ η.z₂ P₀ 0 g.X g.H := le_hi e0
    rw [pf η q]
    have := J_run (D := routeO g χ P₀ η q) (χ := χ) (L := L) es 0 ((Epoch.start g χ P₀).fwd η q) (fun e he => ⟨by
      change η.x₁ P₀ 0 g.X g.H < e.c.2 ∧ e.c.2 ≤ η.z₂ P₀ 0 g.X g.H
      rw [ec e he]; have := cg.2.2.1; have := cg.2.2.2; omega, hL e he⟩) (.inr ⟨rfl, by change 0 < g.S; omega⟩)
    rcases this with h | h
    · exact h
    · have : 0 + es.length < g.S := h.2
      omega
  · refine ⟨mid 0 n - 1, mid 0 n, by rw [hm]; norm_num, by omega, by rw [hm]; exact_mod_cast k2, ?_, ?_⟩
    · have m0 : (0 : ℤ) ≤ mid 0 n - 1 := by rw [hm]; norm_num
      have mn : mid 0 n ≤ n := by rw [hm]; exact_mod_cast k2
      obtain ⟨f1, f2⟩ := find_spec (P₀ := P₀) (a := 0) (b := g.X) (Pm := g.S ^ 2) (V := g.H) (x := mid 0 n - 1) (z := mid 0 n) g.n 0 g.n (by rw [gn]; omega) m0 (by omega) mn
      have t : terms P₀ 0 g.X (g.S ^ 2) g.H 0 n = termsAux P₀ 0 g.X (g.S ^ 2) g.H g.n 0 g.n := by unfold terms; rw [gn]; congr 1
      refine (terms_unique (P₀ := P₀) (a := 0) (b := g.X) (Pm := g.S ^ 2) V1 m0 (by omega) mn).unique ⟨by rw [t]; exact f1, f2⟩ ⟨low, (a5 _).2 ⟨by omega, by omega⟩, (a6 _).2 ⟨le_rfl, a3⟩, by omega⟩
    · have pathOk : PathOk g.S (g.X : ℤ) 0 (lowData g P₀ 0 n).pathF := by
        refine divide_path (by omega) (by positivity) (fun t ht => ?_) (mem_singleton_self 0)
        rw [mem_singleton] at ht; subst ht; exact ⟨le_rfl, by positivity⟩
      obtain ⟨L, hL, hL2⟩ := path_meets (c := c.1) _ _ pathOk (by omega) cg.2.1
      have st0 : J g.S L 0 ((Epoch.start g χ P₀).low 0 n).f ∧ K g.G 0 ((Epoch.start g χ P₀).low 0 n) :=
        ⟨J_renew (D := lowData g P₀ 0 n) (.inr ⟨rfl, by change 0 < g.S; omega⟩), by change 0 < g.G; omega, 0, by change 0 = 0 * g.G + 0; omega⟩
      have := low_run (D := lowData g P₀ 0 n) (χ := χ) (L := L) (by change 1 ≤ g.G; omega) es 0 ((Epoch.start g χ P₀).low 0 n) (fun e he => ⟨by
        change (Term.low 0 n).x₁ P₀ 0 g.X g.H < e.c.2 ∧ e.c.2 ≤ (Term.low 0 n).z₂ P₀ 0 g.X g.H
        rw [ec e he]; omega, by unfold RouteData.meets; rw [ec e he]; exact hL2⟩) st0
      rw [← pl 0 n] at this
      obtain ⟨u, -, q, v⟩ := this
      refine ⟨fun e => ?_, L, hL, ?_⟩
      · rw [e, len] at v
        have v' : 0 + (g.S + 2) = q * g.G + 0 := v
        rw [hS, hG] at v'; omega
      · rcases u with h | h
        · exact h
        · have : 0 + es.length < g.S := h.2
          omega

end Whole
end RangeLIS.PaperText.Below
