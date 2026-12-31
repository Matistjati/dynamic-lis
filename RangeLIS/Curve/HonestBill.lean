import RangeLIS.Curve.HonestCount

/-!
# D6: from the potential to the bill

**Paper:** `lem:setup`.

`life_cost`: `lifeCost` of the bill, for both kinds of cells together, is the cost `gcost` of the lives in the state.
`accounts`: `pot` and the shares are at most the accounts `own`, `names`, `paid` of all generations and `ended` of the closed ones.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {k D S κ₀ K w : ℕ} {h : Hist} {Z : Spec (composeMake T B N A A')}

/-- A cell of the box `c`, inside the region of the generation, has heard the same events in the file. -/
theorem seen_eq {I : Place} {P c : Box} (hP : I.d ≤ P.r₁ ∧ P.c₂ ≤ I.e) (hc : P.r₁ ≤ c.r₁ ∧ c.c₂ ≤ P.c₂) (u v : ℕ) : (I.sub c u).dated W u v = seenBy c (seenBy P (I.dated W u v)) := by
  refine (Place.dated_sub ⟨hP.1.trans hc.1, hc.2.trans hP.2⟩ u u v).trans ?_
  unfold seenBy
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  rw [← Bool.decide_and, decide_eq_decide]
  unfold Box.Sees
  constructor
  · intro h; exact ⟨h, by omega⟩
  · exact And.left

theorem life_cost {b : Base} (hb : born (final W r) b.g = some (b.P, b.D)) (hP : r.I.d ≤ b.P.dom.r₁ ∧ b.P.dom.c₂ ≤ r.I.e)
    (hc : ¬ b.P.dom.Small → ∀ c ∈ cutOf T (final W r).fx b, b.P.dom.r₁ ≤ c.1.r₁ ∧ c.1.c₂ ≤ b.P.dom.c₂) (v : ℕ) (shut : Bool) :
    lifeCost W r b.g true v shut + lifeCost W r b.g false v shut = gcost T A A' (final W r).fx b (sawTo W r.I b v) (if shut then some v else none) := by
  unfold lifeCost gcost
  rw [hb]
  simp only
  by_cases hS : b.P.dom.Small
  · rw [if_pos hS, if_pos hS, if_pos hS]
    simp only [if_true, Bool.false_eq_true, if_false, Nat.add_zero]
    unfold SmallTool.at triL sawTo
    rw [lifeT_eq]
    congr 2
    exact Place.dated_sub hP _ _ _
  · rw [if_neg hS, if_neg hS, if_neg hS, ← sum_map_add']
    unfold plotsOf
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c hc' => ?_)
    have e := seen_eq (W := W) hP (hc hS c hc') b.D v
    unfold cellL HighTool.at LowTool.at sawTo
    rcases hk : c.2.1 with _ | _
    · simp only [Function.comp, hk, Bool.false_eq_true, if_false, if_true, Nat.zero_add]
      rw [lifeT_eq, e]; rfl
    · simp only [Function.comp, hk, Bool.true_eq_false, if_false, if_true, Nat.add_zero]
      rw [lifeT_eq, e]; rfl

theorem inside_tri {b : Box} {d e : ℤ} (h : b.Within (tri d e)) (_ : b.Proper) : d ≤ b.r₁ ∧ b.c₂ ≤ e := ⟨h.1.1, h.2.2⟩

/-- A term that owns pairs of a region only is inside. -/
theorem inside_cell {P c : Box} (p : c.Proper) (h : ∀ x j, c.Owns x j → P.Owns x j) : P.r₁ ≤ c.r₁ ∧ c.c₂ ≤ P.c₂ := by
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := p
  have a := h c.r₁ c.c₁ ⟨⟨⟨le_rfl, p1⟩, le_rfl, p2⟩, p3⟩
  have b := h c.r₂ c.c₂ ⟨⟨⟨p1, le_rfl⟩, p2, le_rfl⟩, p4⟩
  exact ⟨a.1.1.1, b.1.2.2⟩

theorem pot_list (s : GroupSt T A A') (h : Hist) (ha : All s h) : pot s h = ((bases s).map fun b => pay T A A' s.fx b (h b.g.name)).sum := by
  unfold pot
  rw [← bases_len, Finset.sum_range, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.length_ofFn] at h1
  have hb := List.getElem?_eq_getElem h1
  rw [List.getElem_ofFn, List.getElem_map, (ha.num hb).1]
  rw [bases_get, Option.map_eq_some_iff] at hb
  obtain ⟨x, h3, h4⟩ := hb
  simp only [h3, Option.map_some, Option.getD_some, h4]

theorem closed_date (hG : (meaning₀ W r).G.Good w) {b : Base} {c D' : ℕ} (hm : b.g ∈ (meaning₀ W r).G.made c) (hV : b.g ∉ (meaning₀ W r).G.V c) (h1 : c ≤ r.I.loc W D') : b.g ∉ (meaning₀ W r).G.V (r.I.loc W D') ∧ (meaning₀ W r).G.last b.g (r.I.loc W D') = (meaning₀ W r).G.last b.g c := by
  obtain ⟨s₀, h2, h3⟩ := History.mem_made.1 hm
  obtain ⟨u, u1, _, u3⟩ := hG.ends_exists h2 h3 hV
  refine ⟨fun h => ?_, by rw [hG.last_ends u1 (u3.trans h1), hG.last_ends u1 u3]⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h1
  exact hG.gone ((hG.birth_le h3).trans h2) hV n (hn ▸ h)

theorem close_up {a s f f' t t' p q : ℕ} (e1 : f + f' = p) (e2 : t + t' = q) : a + 4 * q + s ≤ a + s + 4 * p + (4 * (t - f) + 4 * (t' - f')) := by omega

/-- **The potential is in the accounts.** -/
theorem accounts (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r) (hk : r.Upto k D) (hs : Stand W r k h) : let G := (meaning₀ W r).G; let b := billOf W r
    pot (r.play W.seed k) h + ((bases (r.play W.seed k)).map fun b => side W r k b.g).sum ≤ ∑ g ∈ G.made (r.I.loc W D), (b.own k g + b.names k g + (b.paid k g true + b.paid k g false)) + ∑ g ∈ G.closed (r.I.loc W D), (b.ended g true + b.ended g false) := by
  classical
  intro G b
  have hl : k ≤ r.cs.length := hk.le.1
  have hd := Script.rest_step hr hk
  have ge := Script.dateAt_ge hr hl
  have lc : r.I.loc W D = r.I.loc W (r.dateAt k) := by rw [Script.loc_step ge.1 hd.1, hd.2]; rfl
  rw [lc]
  set s : GroupSt T A A' := r.play W.seed k with es
  -- the final state knows the same generations
  obtain ⟨⟨M, hM⟩, h', hf⟩ := bases_grow hr hG hsh hL (r.cs.length - k) (by omega) hs
  rw [Nat.add_sub_cancel' hl] at hM hf
  have fx : s.fx = (final W r).fx := hs.fx.trans hf.fx.symm
  have bo : ∀ x ∈ bases s, born (final W r) x.g = some (x.P, x.D) := fun x hx => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    have h1 : (bases (final W r))[i]? = some x := by
      show (bases (r.play W.seed r.cs.length))[i]? = _
      rw [← hM, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi
    rw [bases_get, Option.map_eq_some_iff] at h1
    obtain ⟨y, h2, h3⟩ := h1
    unfold born
    rw [(hs.all.num hi).1, h2, Option.map_some, h3]
  rw [pot_list s h hs.all, ← sum_map_add']
  have nd : ((bases s).map Base.g).Nodup := List.Nodup.of_map Gen.name (by rw [List.map_map]; exact hs.all.gens_nodup)
  have em : G.made (r.I.loc W (r.dateAt k)) = ((bases s).map Base.g).toFinset := Finset.ext fun g => by rw [List.mem_toFinset]; exact hs.made g
  unfold History.closed
  rw [Finset.sum_filter, ← Finset.sum_add_distrib, em, List.sum_toFinset _ nd, List.map_map]
  refine sum_map_le_sum_map fun x hx => ?_
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  obtain ⟨n1, n2⟩ := hs.all.num hi
  have hmade := (hs.made x.g).2 (List.mem_map_of_mem hx)
  obtain ⟨s₀, m1, m2⟩ := History.mem_made.1 hmade
  have hin := (hG.proper m2).2
  have hP : r.I.d ≤ x.P.dom.r₁ ∧ x.P.dom.c₂ ≤ r.I.e := by
    rw [← n2.dom, ← hsh.ends.1, ← hsh.ends.2]; exact inside_tri hin (hG.proper m2).1
  have hcut : ¬ x.P.dom.Small → ∀ c ∈ cutOf T (final W r).fx x, x.P.dom.r₁ ≤ c.1.r₁ ∧ c.1.c₂ ≤ x.P.dom.c₂ := fun hS c hc => by
    rw [← fx] at hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have ht : (⟨x.o + j, c.1⟩ : Term) ∈ x.g.terms := by
      rw [(n2.cut hS).2]; refine List.mem_of_getElem? (i := j) ?_; rw [List.getElem?_mapIdx, hj]; rfl
    have p := (hG.cut s₀ x.g m2).proper _ ht
    rw [← n2.dom]
    exact inside_cell p ((hG.cut s₀ x.g m2).sub _ ht)
  have own : b.own k x.g + b.names k x.g = 8 * (x.g.terms.length + 1) + (if x.P.dom.Small then 0 else (T.cut (plot s.fx x)).cost) + side W r k x.g := by
    show 8 * (x.g.terms.length + 1) + _ + _ + _ = _
    rw [bo x hx, Option.map_some, Option.getD_some, fx]
    unfold side
    exact (Nat.add_assoc _ _ _)
  have pd : ∀ v, r.I.until_ W G x.g (r.dateAt k) = v → b.paid k x.g true + b.paid k x.g false = 4 * gcost T A A' s.fx x (sawTo W r.I x v) none := fun v hv => by
    show 4 * lifeCost W r x.g true (r.I.until_ W G x.g (r.dateAt k)) false + 4 * lifeCost W r x.g false (r.I.until_ W G x.g (r.dateAt k)) false = _
    have := life_cost (bo x hx) hP hcut v false
    rw [hv, ← Nat.mul_add, this, fx]; rfl
  show pay T A A' s.fx x (h x.g.name) + side W r k x.g ≤ b.own k x.g + b.names k x.g + (b.paid k x.g true + b.paid k x.g false) + if x.g ∉ G.V (r.I.loc W (r.dateAt k)) then b.ended x.g true + b.ended x.g false else 0
  rw [own, n1]
  unfold pay
  by_cases hV : x.g ∈ G.V (r.I.loc W (r.dateAt k))
  · have u : r.I.until_ W G x.g (r.dateAt k) = r.dateAt k := by unfold Place.until_; rw [if_pos hV]
    rw [pd _ u, hs.live i x hi hV, if_neg (not_not.2 hV)]
    simp only
    omega
  · obtain ⟨_, q⟩ := hs.shut i x hi hV
    have up : r.I.until_ W G x.g r.now = r.I.until_ W G x.g (r.dateAt k) := by
      obtain ⟨g1, g2⟩ := closed_date hG hmade hV (Place.loc_mono ge.1 ge.2)
      unfold Place.until_
      rw [if_neg g1, if_neg hV, g2]
    have e1 := life_cost (bo x hx) hP hcut (r.I.until_ W G x.g (r.dateAt k)) false
    have e2 := life_cost (bo x hx) hP hcut (r.I.until_ W G x.g (r.dateAt k)) true
    have en : ∀ c, b.ended x.g c = 4 * (lifeCost W r x.g c (r.I.until_ W G x.g (r.dateAt k)) true - lifeCost W r x.g c (r.I.until_ W G x.g (r.dateAt k)) false) := fun c => by rw [← up]; rfl
    rw [pd _ rfl, q, if_pos hV, en, en, fx]
    simp only [if_true, Bool.false_eq_true, if_false] at e1 e2 ⊢
    exact close_up e1 e2

end RangeLIS.Curve.Ind.Comp.Honest
