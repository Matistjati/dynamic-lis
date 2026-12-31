import RangeLIS.Curve.HonestLogs

/-!
# D6: `Stand` goes over one command

**Paper:** `lem:setup`.

`stand_event`: an event; with `event_cost` for this command.  `stand_change`: a new family.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {m D S κ₀ K w : ℕ} {h : Hist} {Z : Spec (composeMake T B N A A')}

/-- The history after the event `m`. -/
def nextH (W : Truth) (r : Script (composeMake T B N A A')) (m D : ℕ) (v : Ev) (h : Hist) : Hist := let s := r.play W.seed m; let o := (T.log.event s.fx D v s.logs).val.2
  after h D v (o.1.map Gen.name) (o.2.map fun x => x.1.name)

/-- What `event_cost` says of the command `m`; `N'`: the new generations. -/
structure Paid₁ (W : Truth) (r : Script (composeMake T B N A A')) (m D : ℕ) (v : Ev) (h : Hist) (N' : List Base) : Prop where
  bases_eq : bases (r.play W.seed (m + 1)) = bases (r.play W.seed m) ++ N'
  date : ∀ b ∈ N', b.D = D
  fam : (r.play W.seed (m + 1)).fam = (r.play W.seed m).fam
  cost : let s := r.play W.seed m; let s' := r.play W.seed (m + 1); let o := (T.log.event s.fx D v s.logs).val.2; pot s h + r.price W.seed m ≤ pot s' (nextH W r m D v h) + logCost W r m +
    ((o.1.filter fun g => decide (g.name ∉ o.2.map fun x => x.1.name)).map fun g => ((GroupSt.searches s g.name).map fun n => (T.name.move (GroupSt.ask s' (r.Q (m + 1))) g D v n).cost).getD 0).sum +
    (match s.fam with
      | none => 0
      | some f => (N'.map fun b => (T.name.start (GroupSt.ask s' (r.Q (m + 1))) f.1 f.2 b.g D).cost).sum) + 3 * (o.1.map loopOf).sum + slack o.1.length

theorem names_nodup {G : History} (hG : G.Good w) (c : ℕ) : ((G.V c).map Gen.name).Nodup :=
  (hG.nodup c).map_on fun g hg g' hg' e => hG.names c c g hg g' hg' e

theorem stand_event (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r) {v : Ev} (hm : r.cs[m]? = some (D, .event v)) (hs : Stand W r m h) :
    ∃ N', Paid₁ W r m D v h N' ∧ Stand W r (m + 1) (nextH W r m D v h) := by
  classical
  obtain ⟨d1, d2, d3, d4, d5⟩ := event_clock hr hsh hm
  obtain ⟨⟨l1, l2, l3⟩, l4, _⟩ := hL.event m D v hm
  obtain ⟨p1, p2⟩ := play_succ (W := W) hm
  have da : r.dateAt (m + 1) = D := Script.dateAt_succ hm
  have ge := (Script.dateAt_ge hr (List.getElem?_eq_some_iff.1 hm).1.le).1
  set G := (meaning₀ W r).G with eG
  set s : GroupSt T A A' := r.play W.seed m with es
  set s' : GroupSt T A A' := r.play W.seed (m + 1) with es'
  set o := (T.log.event s.fx D v s.logs).val.2 with eo
  set c := r.I.loc W (r.dateAt m) with ec
  have in1 : ∀ g, g ∈ o.1 ↔ g ∈ G.V c ∧ g.dom.Sees v.c.2 := fun g => by rw [l1, List.mem_filter, decide_eq_true_eq]
  have nd : (o.1.map Gen.name).Nodup := by rw [l1]; exact (names_nodup hG c).sublist (List.filter_sublist.map _)
  obtain ⟨N', ⟨e1, e2, e3⟩, ⟨e4, e5, e6⟩, e7⟩ := event_cost (r.Q (m + 1)) D v hs.all (fun g hg => hs.open_ ((in1 g).1 hg).1) nd l2
  have p1 : s' = (eventT (r.Q (m + 1)) D v s).val := p1
  rw [← p1] at e1 e2 e4 e5 e6 e7
  have lc : logCost W r m = (T.log.event s.fx D v s.logs).cost + (T.log.put (N'.map Base.g) (T.log.event s.fx D v s.logs).val.1).cost := by
    unfold logCost; simp only [hm]
    have : ((r.play W.seed (m + 1)).gens.toList.drop (r.play W.seed m).gens.size).map (fun x => x.b.g) = N'.map Base.g := by
      have h0 : (bases s').drop (bases s).length = N' := by rw [e2, List.drop_left]
      rw [bases_len] at h0
      rw [← h0]; unfold bases; rw [← List.map_drop, List.map_map]; rfl
    rw [this]
  have paid : Paid₁ W r m D v h N' := by
    refine ⟨e2, e3, e5, ?_⟩
    have p2 : r.price W.seed m = (eventT (r.Q (m + 1)) D v s).cost := p2
    rw [lc, p2]
    exact e7
  have new : ∀ g, g ∈ G.V (c + 1) ∧ g ∉ G.V c ↔ g ∈ N'.map Base.g := fun g => by
    rw [← d3, l4 g]
    have : (bases s').drop s.gens.size = N' := by rw [e2, ← bases_len, List.drop_left]
    rw [this]
  -- the number of an old generation, seen or closed
  have old : ∀ (i : ℕ) (b : Base), (bases s)[i]? = some b → ∀ l : List Gen, (∀ g ∈ l, g ∈ o.1) → (i ∈ l.map Gen.name ↔ b.g ∈ l) := fun i b hb l hl => by
    constructor
    · intro hi
      obtain ⟨g, h1, rfl⟩ := List.mem_map.1 hi
      obtain ⟨b', h2, h3⟩ := hs.all.find ((hs.made g).1 (History.mem_made.2 ⟨_, le_rfl, ((in1 g).1 (hl g h1)).1⟩))
      have : b' = b := Option.some.inj (h2.symm.trans hb)
      rw [← this, h3]; exact h1
    · intro hi
      rw [← (hs.all.num hb).1]; exact List.mem_map_of_mem hi
  have xm : (o.2.map fun x => x.1.name) = (o.2.map Prod.fst).map Gen.name := by rw [List.map_map]; rfl
  have aft : ∀ (i : ℕ) (b : Base), (bases s)[i]? = some b → nextH W r m D v h i = if b.g ∈ o.2.map Prod.fst then ((h i).1 ++ [(D, v)], some D) else if b.g ∈ o.1 then ((h i).1 ++ [(D, v)], none) else h i := fun i b hb => by
    show after h D v (o.1.map Gen.name) (o.2.map fun x => x.1.name) i = _
    unfold after
    rw [xm]
    simp only [old i b hb _ (fun g hg => l2.subset hg), old i b hb _ (fun g hg => hg)]
  have fresh : ∀ (i : ℕ), (bases s).length ≤ i → nextH W r m D v h i = ([], none) := fun i hi => by
    have lt : ∀ g ∈ o.1, g.name < (bases s).length := fun g hg => by
      obtain ⟨b', h2, _⟩ := hs.all.find ((hs.made g).1 (History.mem_made.2 ⟨_, le_rfl, ((in1 g).1 hg).1⟩))
      exact (List.getElem?_eq_some_iff.1 h2).1
    have n1 : i ∉ o.1.map Gen.name := fun hh => by
      obtain ⟨g, h1, h2⟩ := List.mem_map.1 hh
      have := lt g h1; omega
    have n2 : i ∉ o.2.map fun x => x.1.name := fun hh => by
      rw [xm] at hh
      obtain ⟨g, h1, h2⟩ := List.mem_map.1 hh
      have := lt g (l2.subset h1); omega
    show after h D v (o.1.map Gen.name) (o.2.map fun x => x.1.name) i = _
    unfold after
    rw [if_neg n2, if_neg n1]
    exact hs.all.fresh i (by rw [bases_len] at hi; exact hi)
  have split : ∀ (i : ℕ) (b : Base), (bases s')[i]? = some b → (bases s)[i]? = some b ∨ ((bases s).length ≤ i ∧ b ∈ N') := fun i b hb => by
    rw [e2, List.getElem?_append] at hb
    split_ifs at hb with hi
    · exact .inl hb
    · exact .inr ⟨Nat.le_of_not_lt hi, List.mem_of_getElem? hb⟩
  have hc1 : c + 1 = r.I.loc W D := d3.symm
  refine ⟨N', paid, ⟨e1, fun b hb => ?_, fun g => ?_, fun i b hb hg => ?_, fun i b hb hg => ?_, ?_, fun hf => ?_, e4.trans hs.fx⟩⟩
  · rw [da]
    have hb : b ∈ bases s' := hb
    rw [e2] at hb
    rcases List.mem_append.1 hb with hb | hb
    · have := hs.date b hb; exact ⟨this.1, this.2.trans d1.le⟩
    · rw [e3 b hb]; exact ⟨ge.trans d1.le, le_rfl⟩
  · rw [da, ← hc1, mem_made_succ]
    show _ ↔ g ∈ (bases s').map Base.g
    rw [e2, List.map_append, List.mem_append, ← new g]
    constructor
    · rintro (h0 | h0)
      · exact .inl ((hs.made g).1 h0)
      · by_cases h1 : g ∈ G.V c
        · exact .inl ((hs.made g).1 (History.mem_made.2 ⟨_, le_rfl, h1⟩))
        · exact .inr ⟨h0, h1⟩
    · rintro (h0 | h0)
      · exact .inl ((hs.made g).2 h0)
      · exact .inr h0.1
  · -- in use after the event
    rw [da, ← hc1] at hg
    rw [da]
    rcases split i b hb with h0 | ⟨h0, h1⟩
    · have hbs := List.mem_of_getElem? h0
      have hV : b.g ∈ G.V c := by
        obtain ⟨s₀, h1, h2⟩ := History.mem_made.1 ((hs.made b.g).2 (List.mem_map_of_mem hbs))
        exact hG.since hg ((hG.birth_le h2).trans h1) (Nat.le_succ c)
      have hx : b.g ∉ o.2.map Prod.fst := fun hx => (l3 _ (l2.subset hx)).1 hx (hc1 ▸ hg)
      rw [aft i b h0, if_neg hx, hs.live i b h0 hV, sawTo_step b (hs.date b hbs).2 d1.le, d2]
      have dm : b.g.dom = b.P.dom := (hs.all.num h0).2.dom
      by_cases hv : b.P.dom.Sees v.c.2
      · rw [if_pos ((in1 _).2 ⟨hV, dm ▸ hv⟩)]; simp [seenBy, hv]
      · rw [if_neg fun hh => hv (dm ▸ ((in1 _).1 hh).2)]; simp [seenBy, hv]
    · rw [fresh i h0, ← e3 b h1]
      unfold sawTo; rw [Place.dated_birth]; rfl
  · -- closed
    rw [da, ← hc1] at hg
    rw [da]
    rcases split i b hb with h0 | ⟨h0, h1⟩
    · have hbs := List.mem_of_getElem? h0
      have dm : b.g.dom = b.P.dom := (hs.all.num h0).2.dom
      by_cases hV : b.g ∈ G.V c
      · have hv : b.g.dom.Sees v.c.2 := by
          rcases (hG.turn c).keep hV with h2 | h2
          · exact absurd h2 hg
          · rw [← d4]; exact h2
        have ho := (in1 _).2 ⟨hV, hv⟩
        have hx := (l3 _ ho).2 (hc1 ▸ hg)
        have un : r.I.until_ W G b.g D = D := by
          unfold Place.until_
          rw [if_neg (hc1 ▸ hg), hG.last_ends ⟨c, d3, hV, hc1 ▸ hg⟩ le_rfl]; exact d5
        simp only
        rw [un]
        refine ⟨⟨(hs.date b hbs).2.trans d1.le, le_rfl⟩, ?_⟩
        rw [aft i b h0, if_pos hx, hs.live i b h0 hV, sawTo_step b (hs.date b hbs).2 d1.le, d2]
        simp [seenBy, dm ▸ hv]
      · obtain ⟨⟨q1, q2⟩, q3⟩ := hs.shut i b h0 hV
        have un : r.I.until_ W G b.g D = r.I.until_ W G b.g (r.dateAt m) := by
          obtain ⟨s₀, h1, h2⟩ := History.mem_made.1 ((hs.made b.g).2 (List.mem_map_of_mem hbs))
          obtain ⟨u, u1, _, u3⟩ := hG.ends_exists h1 h2 hV
          unfold Place.until_
          rw [if_neg (hc1 ▸ hg), if_neg hV, hG.last_ends u1 ((u3.trans (Nat.le_succ c)).trans hc1.le), hG.last_ends u1 u3]
        simp only
        rw [un]
        refine ⟨⟨q1, q2.trans d1.le⟩, ?_⟩
        rw [aft i b h0, if_neg fun hx => hV ((in1 _).1 (l2.subset hx)).1, if_neg fun hx => hV ((in1 _).1 hx).1]
        exact q3
    · exact absurd ((new b.g).2 (List.mem_map_of_mem h1)).1 hg
  · rw [starts_succ hm]
    show s'.fam = none ↔ _
    rw [e5, hs.fam]; simp [Cmd.change]
  · exact e6 (e5.symm.trans hf) (hs.quiet (e5.symm.trans hf))

/-- A command that is not an event. -/
theorem stand_change (hr : r.Right Z W S κ₀) {c : Cmd Took} (hm : r.cs[m]? = some (D, c)) (hc : c.change = true) (hs : Stand W r m h) {f : Bool × ℕ} {s₀ : GroupSt T A A'} (h0 : s₀.fx = (r.play W.seed m).fx ∧ s₀.gens = (r.play W.seed m).gens ∧ s₀.cells = (r.play W.seed m).cells ∧ s₀.fam = some f) (ht : Tagged s₀ (r.play W.seed (m + 1))) :
    Stand W r (m + 1) h ∧ pot (r.play W.seed (m + 1)) h = pot (r.play W.seed m) h ∧ bases (r.play W.seed (m + 1)) = bases (r.play W.seed m) := by
  obtain ⟨d1, d2⟩ := r.change_step hr hm hc
  have da : r.dateAt (m + 1) = D := Script.dateAt_succ hm
  have ge := (Script.dateAt_ge hr (List.getElem?_eq_some_iff.1 hm).1.le).1
  have lc : r.I.loc W D = r.I.loc W (r.dateAt m) := by rw [Script.loc_step ge d1, d2]; rfl
  obtain ⟨z1, z2, z3, z4⟩ := h0
  have a0 : All s₀ h := ⟨by rw [z1, z2]; exact hs.all.base, by rw [z1, z2, z3]; exact hs.all.kept, by rw [z2]; exact hs.all.apart, by rw [z2]; exact hs.all.fresh⟩
  have b0 : bases (r.play W.seed (m + 1)) = bases (r.play W.seed m) := by rw [ht.bases_eq]; unfold bases; rw [z2]
  have p0 : pot s₀ h = pot (r.play W.seed m) h := by unfold pot; rw [z1, z2]
  obtain ⟨a1, a2⟩ := ht.all a0
  have saw : ∀ b ∈ bases (r.play W.seed m), sawTo W r.I b D = sawTo W r.I b (r.dateAt m) := fun b hb => by rw [sawTo_step b (hs.date b hb).2 d1, d2]; simp [seenBy]
  have un : ∀ b ∈ bases (r.play W.seed m), b.g ∉ (meaning₀ W r).G.V (r.I.loc W (r.dateAt m)) → r.I.until_ W (meaning₀ W r).G b.g D = r.I.until_ W (meaning₀ W r).G b.g (r.dateAt m) := fun b _ hg => by
    unfold Place.until_; rw [lc, if_neg hg, if_neg hg]
  have fm : (r.play W.seed (m + 1)).fam = some f := ht.rest.2.2.2.1.trans z4
  refine ⟨⟨a1, fun b hb => ?_, fun g => ?_, fun i b hb hg => ?_, fun i b hb hg => ?_, ?_, fun hf => ?_, (ht.rest.1.trans z1).trans hs.fx⟩, a2.trans p0, b0⟩
  · rw [b0] at hb; rw [da]; exact ⟨(hs.date b hb).1, (hs.date b hb).2.trans d1⟩
  · rw [b0, da, lc]; exact hs.made g
  · rw [b0] at hb; rw [da, lc] at hg; rw [da, saw b (List.mem_of_getElem? hb)]; exact hs.live i b hb hg
  · rw [b0] at hb; rw [da, lc] at hg; rw [da]; simp only
    rw [un b (List.mem_of_getElem? hb) hg]
    obtain ⟨⟨q1, q2⟩, q3⟩ := hs.shut i b hb hg
    exact ⟨⟨q1, q2.trans d1⟩, q3⟩
  · rw [starts_succ hm, fm]; exact ⟨fun h => absurd h (Option.some_ne_none _), fun h => absurd (List.append_eq_nil_iff.1 h).2 (by rw [if_pos (by exact hc)]; exact List.cons_ne_nil _ _)⟩
  · rw [fm] at hf; exact absurd hf (Option.some_ne_none _)

theorem Tagged.each {k : Gen → GroupSt T A A' → Steps (GroupSt T A A')} (hk : ∀ g s, Tagged s (k g s).val) : ∀ (L : List Gen) (s : GroupSt T A A'), Tagged s (eachT k L s).val
  | [], s => .refl s
  | g :: L, s => (hk g s).trans (Tagged.each hk L (k g s).val)

/-- A new family notes itself and only touches the searches. -/
theorem tagged_change {c : Cmd Took} (hc : r.cs[m]? = some (D, c)) (h0 : c.change = true) : ∃ (f : Bool × ℕ) (s₀ : GroupSt T A A'), (s₀.fx = (r.play W.seed m).fx ∧ s₀.gens = (r.play W.seed m).gens ∧ s₀.cells = (r.play W.seed m).cells ∧ s₀.fam = some f) ∧
    Tagged s₀ (r.play W.seed (m + 1)) := by
  obtain ⟨p1, _⟩ := play_succ (W := W) hc
  cases c with
  | event v => cases h0
  | expose L =>
    have p1 : r.play W.seed (m + 1) = (exposeT (r.Q (m + 1)) D L (r.play W.seed m)).val := p1
    refine ⟨(true, D), { (r.play W.seed m : GroupSt T A A') with fam := some (true, D) }, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [p1]
    unfold exposeT
    rcases GroupSt.fam (r.play W.seed m) with _ | f
    · exact (start_loop _ _ _ _ _).1
    · refine Tagged.each (k := fun g s' => do
          let l ← (dealT (r.play W.seed m) L).val.1.get g.name
          changeT (T.name.set (s'.ask (r.Q (m + 1))) g D (l.getD [])) g s') (fun g s' => ?_) (dealT (r.play W.seed m) L).val.2 _
      exact (change_one (T.name.set (GroupSt.ask s' (r.Q (m + 1))) g D (((dealT (r.play W.seed m) L).val.1.get g.name).val.getD [])) g s').1.1
  | open_ C V => exact ⟨(false, D), { (r.play W.seed m : GroupSt T A A') with opens := (GroupSt.opens (r.play W.seed m)).push (D, C, V), fam := some (false, D) }, ⟨rfl, rfl, rfl, rfl⟩, by rw [p1]; exact .refl _⟩

/-- **Generations are only added.** -/
theorem bases_grow (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r) {k : ℕ} : ∀ n, k + n ≤ r.cs.length → Stand W r k h → bases (r.play W.seed k) <+: bases (r.play W.seed (k + n)) ∧ ∃ h', Stand W r (k + n) h'
  | 0, _, hs => ⟨List.prefix_rfl, h, hs⟩
  | n + 1, hn, hs => by
    obtain ⟨a1, h', a2⟩ := bases_grow hr hG hsh hL n (by omega) hs
    have hc := List.getElem?_eq_getElem (show k + n < r.cs.length by omega)
    rcases hx : r.cs[k + n] with ⟨D, c⟩
    rw [hx] at hc
    by_cases h0 : c.change = true
    · obtain ⟨f, s₀, h1, h2⟩ := tagged_change (W := W) hc h0
      obtain ⟨b1, _, b3⟩ := stand_change hr hc h0 a2 h1 h2
      exact ⟨by rw [← Nat.add_assoc, b3]; exact a1, h', b1⟩
    · cases c with
      | event v =>
        obtain ⟨N', p, st⟩ := stand_event hr hG hsh hL hc a2
        exact ⟨a1.trans ⟨N', p.bases_eq.symm⟩, _, st⟩
      | expose L => exact absurd rfl h0
      | open_ C V => exact absurd rfl h0

end RangeLIS.Curve.Ind.Comp.Honest
