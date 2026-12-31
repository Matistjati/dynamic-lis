import RangeLIS.Curve.HonestAll

/-!
# D6: the loops over the searches

**Paper:** `lem:setup`.

`Tagged`: only searches have changed; then all lives are as before, and a search program reads the same (`ask`).  `change_loop`, `start_loop`: the loops of `eventT`, `exposeT` cost the calls, each once, read off the state **before** the loop, and at most 2 steps besides (and what `k` does itself).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {A A' : Maker}

/-- Only the searches may differ. -/
structure Tagged (s s' : GroupSt T A A') : Prop where
  rest : s'.fx = s.fx ∧ s'.clock = s.clock ∧ s'.logs = s.logs ∧ s'.fam = s.fam ∧ s'.opens = s.opens ∧ s'.cells = s.cells
  size : s'.gens.size = s.gens.size
  gens : ∀ i : ℕ, (s'.gens[i]?).map (fun x : GenRec T => (x.b, x.tri)) = (s.gens[i]?).map fun x : GenRec T => (x.b, x.tri)

theorem Tagged.refl (s : GroupSt T A A') : Tagged s s := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩
theorem Tagged.trans {s s' s'' : GroupSt T A A'} (h : Tagged s s') (h' : Tagged s' s'') : Tagged s s'' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8⟩ := h; obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, b7, b8⟩ := h'
  exact ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩, b7.trans a7, fun i => (b8 i).trans (a8 i)⟩

theorem Tagged.back {s s' : GroupSt T A A'} (h : Tagged s s') {i : ℕ} {x : GenRec T} (hx : s'.gens[i]? = some x) : ∃ y : GenRec T, s.gens[i]? = some y ∧ x.b = y.b ∧ x.tri = y.tri := by
  have := h.gens i
  rw [hx, Option.map_some, eq_comm, Option.map_eq_some_iff] at this
  obtain ⟨y, h1, h2⟩ := this
  exact ⟨y, h1, (congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩

theorem Tagged.bases {s s' : GroupSt T A A'} (h : Tagged s s') (i : ℕ) : (s'.gens[i]?).map GenRec.b = (s.gens[i]?).map GenRec.b := by
  have := congrArg (Option.map Prod.fst) (h.gens i)
  simpa only [Option.map_map, Function.comp_def] using this

theorem Tagged.all {s s' : GroupSt T A A'} (h : Tagged s s') {H : Hist} (ha : All s H) : All s' H ∧ pot s' H = pot s H := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.rest
  refine ⟨⟨fun i x hx => ?_, fun i x hx => ?_, fun i j x y hij hx hy => ?_, fun i hi => ha.fresh i (h.size ▸ hi)⟩, ?_⟩
  · obtain ⟨y, h1, h2, _⟩ := h.back hx
    rw [h2, a1]; exact ha.base i y h1
  · obtain ⟨y, h1, h2, h3⟩ := h.back hx
    rw [a1, a6]
    exact (ha.kept i y h1).congr h2 h3 le_rfl (fun _ _ _ => rfl) fun a => ((ha.base i y h1).2.cut a).1
  · obtain ⟨x', h1, h2, _⟩ := h.back hx
    obtain ⟨y', h3, h4, _⟩ := h.back hy
    rw [h2, h4]; exact ha.apart i j x' y' hij h1 h3
  · unfold pot
    rw [h.size, a1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (Option.map fun b => pay T A A' s.fx b (H i)) (h.bases i)
    simp only [Option.map_map, Function.comp_def] at this
    rw [this]

theorem Tagged.ask {s s' : GroupSt T A A'} (h : Tagged s s') (q : Lent) : s'.ask q = s.ask q := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.rest
  have hi : s'.hi = s.hi := by funext C; unfold GroupSt.hi; rw [a6]
  have fl : s'.fl = s.fl := by funext C; unfold GroupSt.fl; rw [a6]
  unfold GroupSt.ask GroupSt.kit; rw [a1, a3, hi, fl]

/-- The generation number `i` of `s` with other searches. -/
theorem retag {s : GroupSt T A A'} {i : ℕ} {x : GenRec T} (hx : s.gens[i]? = some x) (n : Option T.name.St) : let s' : GroupSt T A A' := { s with gens := s.gens.setIfInBounds i { x with names := n } }
    Tagged s s' ∧ ∀ j, j ≠ i → s'.searches j = s.searches j := by
  obtain ⟨g1, g2, g3⟩ := set_this hx { x with names := n }
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, g1, fun j => ?_⟩, fun j hj => ?_⟩
  · by_cases hj : j = i
    · subst hj
      show Option.map _ (s.gens.setIfInBounds j _)[j]? = _
      rw [g3, hx]; rfl
    · show Option.map _ (s.gens.setIfInBounds i _)[j]? = _
      rw [g2 j hj]
  · show ((s.gens.setIfInBounds i _)[j]?).bind _ = _
    rw [g2 j hj]; rfl

theorem change_one (f : T.name.St → Steps T.name.St) (g : Gen) (s : GroupSt T A A') : let r := changeT f g s
    (Tagged s r.val ∧ ∀ j, j ≠ g.name → r.val.searches j = s.searches j) ∧ r.cost ≤ ((s.searches g.name).map fun n => (f n).cost).getD 0 + 1 := by
  intro r
  rcases hx : s.gens[g.name]? with _ | ⟨b, t, _ | n⟩
  · have e : r = return s := by show changeT f g s = _; unfold changeT; rw [hx]
    rw [e]; exact ⟨⟨.refl s, fun _ _ => rfl⟩, Nat.zero_le _⟩
  · have e : r = return s := by show changeT f g s = _; unfold changeT; rw [hx]
    rw [e]; exact ⟨⟨.refl s, fun _ _ => rfl⟩, Nat.zero_le _⟩
  · have e : r = (do let n' ← f n; let G ← writeA s.gens g.name ⟨b, t, some n'⟩; return { s with gens := G }) := by show changeT f g s = _; unfold changeT; rw [hx]
    rw [e]
    refine ⟨retag hx (some (f n).val), ?_⟩
    have : s.searches g.name = some n := by unfold GroupSt.searches; rw [hx]; rfl
    rw [this]; exact le_rfl

theorem start_one (q : Lent) (f : Bool × ℕ) (D : ℕ) (g : Gen) (s : GroupSt T A A') : let r := startT q f D g s
    Tagged s r.val ∧ r.cost ≤ (T.name.start (s.ask q) f.1 f.2 g D).cost + 1 := by
  intro r
  rcases hx : s.gens[g.name]? with _ | x
  · have e : r = (do let _ ← T.name.start (s.ask q) f.1 f.2 g D; return s) := by show startT q f D g s = _; unfold startT; rw [hx]
    rw [e]; exact ⟨.refl s, Nat.le_succ _⟩
  · have e : r = (do let n ← T.name.start (s.ask q) f.1 f.2 g D; let G ← writeA s.gens g.name { x with names := some n }; return { s with gens := G }) := by show startT q f D g s = _; unfold startT; rw [hx]
    rw [e]; exact ⟨(retag hx (some _)).1, le_rfl⟩

/-- **Each of the generations of `L` changes its searches**, by the program `F` with what it may read; `k` is this change, and `c g` steps more. -/
theorem change_loop (q : Lent) (F : Desk₀ → Gen → T.name.St → Steps T.name.St) (c : Gen → ℕ) (k : Gen → GroupSt T A A' → Steps (GroupSt T A A')) (hk : ∀ g s, (k g s).val = (changeT (F (s.ask q) g) g s).val ∧ (k g s).cost = c g + (changeT (F (s.ask q) g) g s).cost) :
    ∀ (L : List Gen) (s : GroupSt T A A'), (L.map Gen.name).Nodup → let r := eachT k L s
      Tagged s r.val ∧ r.cost ≤ (L.map fun g => ((s.searches g.name).map fun n => (F (s.ask q) g n).cost).getD 0).sum + (L.map c).sum + 2 * L.length + 1
  | [], s, _ => ⟨.refl s, by simp [eachT]⟩
  | g :: L, s, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨⟨a1, a2⟩, a3⟩ := change_one (F (s.ask q) g) g s
    rw [← (hk g s).1] at a1 a2
    have a4 := (hk g s).2
    obtain ⟨b1, b2⟩ := change_loop q F c k hk L (k g s).val hn.2
    refine ⟨a1.trans b1, ?_⟩
    have e : (L.map fun g' => (((k g s).val.searches g'.name).map fun n => (F ((k g s).val.ask q) g' n).cost).getD 0) = L.map fun g' => ((s.searches g'.name).map fun n => (F (s.ask q) g' n).cost).getD 0 :=
      List.map_congr_left fun g' hg' => by rw [a1.ask q, a2 g'.name fun e => hn.1 (e ▸ List.mem_map_of_mem hg')]
    rw [e] at b2
    show 1 + ((k g s).cost + (eachT k L (k g s).val).cost) ≤ _
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    try simp only at a3
    try simp only at b2
    omega

/-- **Each of the generations of `L` gets its first searches.** -/
theorem start_loop (q : Lent) (f : Bool × ℕ) (D : ℕ) : ∀ (L : List Gen) (s : GroupSt T A A'), let r := eachT (startT q f D) L s
    Tagged s r.val ∧ r.cost ≤ (L.map fun g => (T.name.start (s.ask q) f.1 f.2 g D).cost).sum + 2 * L.length + 1
  | [], s => ⟨.refl s, by simp [eachT]⟩
  | g :: L, s => by
    obtain ⟨a1, a2⟩ := start_one q f D g s
    obtain ⟨b1, b2⟩ := start_loop q f D L (startT q f D g s).val
    refine ⟨a1.trans b1, ?_⟩
    rw [a1.ask q] at b2
    show 1 + ((startT q f D g s).cost + (eachT (startT q f D) L (startT q f D g s).val).cost) ≤ _
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    try simp only at a2
    try simp only at b2
    omega

/-- If there are no searches, nothing changes. -/
theorem change_none (k : Gen → GroupSt T A A' → Steps (GroupSt T A A')) (F : GroupSt T A A' → Gen → T.name.St → Steps T.name.St) (hk : ∀ g s, k g s = changeT (F s g) g s) :
    ∀ (L : List Gen) (s : GroupSt T A A'), (∀ i, s.searches i = none) → (eachT k L s).val = s
  | [], _, _ => rfl
  | g :: L, s, hs => by
    have e : (k g s).val = s := by
      rw [hk]; unfold changeT
      have h := hs g.name
      unfold GroupSt.searches at h
      rcases hx : s.gens[g.name]? with _ | ⟨b, t, _ | n⟩
      · rfl
      · rfl
      · rw [hx] at h; exact absurd h (Option.some_ne_none _)
    show (eachT k L (k g s).val).val = s
    rw [e]; exact change_none k F hk L s hs

end RangeLIS.Curve.Ind.Comp.Honest
