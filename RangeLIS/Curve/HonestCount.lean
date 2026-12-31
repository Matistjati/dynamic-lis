import RangeLIS.Curve.HonestStep

/-!
# D6: all steps until the command `k`

**Paper:** `lem:setup`.

`spent`: the birth and all events are paid by `pot` (the terms and the births), by the shares in the logs, by the searches, and by `E₀ + E · clock`, the steps that belong to no generation.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {m k D S κ₀ K w t₀ E₀ : ℕ} {h : Hist} {Z : Spec (composeMake T B N A A')}

/-! ### The birth -/

theorem clogT_cost (m : ℕ) : ∀ (f k p : ℕ), p = 2 ^ k → (clogT m f k p).cost ≤ Nat.clog 2 m - k + 2
  | 0, k, p, _ => by simp [clogT]
  | f + 1, k, p, hp => by
    by_cases h : m ≤ p
    · have : (clogT m (f + 1) k p).cost = 1 := by simp [clogT, h]
      omega
    · have e : (clogT m (f + 1) k p).cost = 1 + (clogT m f (k + 1) (2 * p)).cost := by simp [clogT, h]
      have := clogT_cost m f (k + 1) (2 * p) (by rw [hp, pow_succ]; ring)
      have lt : k < Nat.clog 2 m := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by rw [← hp]; omega)
      omega

/-- **After the birth.** -/
theorem stand_birth (hG : (meaning₀ W r).G.Good w) (hL : LogFacts K W r) : let h₀ : Hist := fun _ => ([], none)
    (Stand W r 0 h₀ ∧ (r.play W.seed 0).fx.N = N) ∧ r.work W.seed 0 ≤ pot (r.play W.seed 0) h₀ + (K * (r.Z.length + N.S) + bits W.n + 3) := by
  intro h₀
  let m₀ := PaperText.Below.NN W.seed.n
  let b := clogT m₀ m₀ 0 1
  let fx : Fix := ⟨N, W.seed, b.val, r.I⟩
  let R := T.log.birth fx r.Z
  let e₀ : GroupSt T A A' := ⟨fx, 0, R.val.1, #[], #[], none, #[]⟩
  let u := bornT r.I.D₀ R.val.2 e₀
  let P := T.log.put u.val.1 u.val.2.logs
  have ae : All e₀ h₀ := ⟨fun i x hx => by simp [e₀] at hx, fun i x hx => by simp [e₀] at hx, fun i j x y _ hx => by simp [e₀] at hx, fun _ _ => rfl⟩
  obtain ⟨a1, ⟨N', a2, a3⟩, a4⟩ := born_loop r.I.D₀ R.val.2 e₀ h₀ ae
  have pe : pot e₀ h₀ = 0 := rfl
  have p0 : r.play W.seed 0 = { u.val.2 with logs := P.val } := rfl
  have c0 : r.work W.seed 0 = b.cost + (R.cost + (u.cost + (P.cost + 0))) := by unfold Script.work; rw [Finset.range_zero, Finset.filter_empty, Finset.sum_empty]; rfl
  have b0 : bases (r.play W.seed 0) = N' := by
    have : bases u.val.2 = N' := by rw [a2.bases_eq]; rfl
    exact this
  have fx0 : (r.play W.seed 0).fx = fx := a2.rest.1
  have da : r.dateAt 0 = r.I.D₀ := rfl
  have l0 : r.I.loc W (r.dateAt 0) = 0 := Place.loc_birth
  have m0 : ∀ g, g ∈ (meaning₀ W r).G.made 0 ↔ g ∈ (meaning₀ W r).G.V 0 := fun g => by
    rw [History.mem_made]
    exact ⟨fun ⟨s, h1, h2⟩ => by obtain rfl : s = 0 := by omega
                                 exact h2, fun h => ⟨0, le_rfl, h⟩⟩
  have hb := hL.birth
  simp only at hb
  rw [fx0, b0] at hb
  refine ⟨⟨⟨⟨a1.base, a1.kept, a1.apart, a1.fresh⟩, fun x hx => ?_, fun g => ?_, fun i x hx _ => ?_, fun i x hx hg => ?_, ?_, fun _ i => ?_, rfl⟩, by rw [fx0]⟩, ?_⟩
  · rw [b0] at hx; rw [a2.date x hx]; exact ⟨le_rfl, le_rfl⟩
  · rw [l0, m0]; exact hL.first g
  · rw [b0] at hx
    unfold sawTo; rw [a2.date x (List.mem_of_getElem? hx), da, Place.dated_birth]; rfl
  · rw [l0] at hg
    exact absurd ((hL.first x.g).2 (List.mem_map_of_mem (List.mem_of_getElem? hx))) hg
  · have : (r.play W.seed 0).fam = none := a2.rest.2.2.2.1
    rw [this]; simp [Script.starts]
  · have e : GroupSt.searches (r.play W.seed 0) i = ((keys u.val.2)[i]?).bind Prod.snd := by rw [keys_get, Option.bind_map]; rfl
    rw [e, a2.keys]
    have : keys e₀ = [] := rfl
    rw [this, List.nil_append, List.getElem?_map, Option.bind_map]
    cases N'[i]? <;> rfl
  · have q1 := clogT_cost m₀ m₀ 0 1 rfl
    have q2 : Nat.clog 2 m₀ = bits W.n := rfl
    have q3 : pot (r.play W.seed 0) h₀ = pot u.val.2 h₀ := rfl
    have q4 : P.cost = (T.log.put (N'.map Base.g) R.val.1).cost := by show (T.log.put u.val.1 u.val.2.logs).cost = _; rw [a2.rest.2.2.1, show u.val.1 = N'.map Base.g from a3]
    have q5 : u.cost ≤ pot u.val.2 h₀ + 1 := by
      have a4 : pot e₀ h₀ + u.cost + 4 * u.val.1.length ≤ pot u.val.2 h₀ + 1 := a4
      omega
    have q1 : b.cost ≤ Nat.clog 2 m₀ - 0 + 2 := q1
    have hb : R.cost + (T.log.put (N'.map Base.g) R.val.1).cost ≤ K * (r.Z.length + N.S) := hb
    rw [c0, q3, q4]; omega

/-! ### The accounts of one command -/

/-- The shares add up to the whole. -/
theorem floor_sum (L : ℕ) (X : List Gen) (f : Gen → ℕ) (hf : ∀ g ∈ X, 1 ≤ f g) (hX : X ≠ []) : L ≤ (X.map fun g => L * f g / (X.map f).sum + 1).sum := by
  set V := (X.map f).sum with hV
  have pos : 0 < V := by
    obtain ⟨g, X', rfl⟩ := List.exists_cons_of_ne_nil hX
    have := hf g List.mem_cons_self
    rw [hV, List.map_cons, List.sum_cons]; omega
  refine Nat.le_of_mul_le_mul_left ?_ pos
  calc V * L = (X.map fun g => L * f g).sum := by rw [List.sum_map_mul_left, ← hV, Nat.mul_comm]
    _ ≤ (X.map fun g => V * (L * f g / V + 1)).sum := sum_map_le_sum_map fun g _ => by
      have := Nat.lt_div_mul_add (a := L * f g) pos
      rw [Nat.mul_add, Nat.mul_comm V, Nat.mul_one]; omega
    _ = _ := by rw [List.sum_map_mul_left]

variable {v : Ev}

theorem share_sum (hm : r.cs[m]? = some (D, .event v)) (hS : 1 ≤ (r.play W.seed m).fx.N.S) : let s := r.play W.seed m; let X := (T.log.event s.fx D v s.logs).val.2.2.map Prod.fst
    X.Nodup → X ≠ [] → ∀ L : List Gen, (∀ g ∈ X, g ∈ L) → logCost W r m ≤ (L.map fun g => shareOf W r g m).sum := by
  classical
  intro s X hn hX L hL
  refine (floor_sum (logCost W r m) X (fun x => s.fx.N.S + held (r.I.recs W r.now (r.I.loc W D)) x.dom) (fun g _ => hS.trans (Nat.le_add_right _ _)) hX).trans ?_
  refine le_trans (le_of_eq ?_) (sum_subset_le hn hL _)
  congr 1
  refine List.map_congr_left fun g hg => ?_
  unfold shareOf; simp only [hm]
  rw [if_pos hg]

theorem name_new {s' : GroupSt T A A'} (es : r.play W.seed (m + 1) = s') (hm : r.cs[m]? = some (D, .event v)) (ha : All s' h) {f : Bool × ℕ} (hf : s'.fam = some f) {b : Base} (hb : b ∈ bases s') (hD : b.D = D) :
    nameCost W r m b.g = (T.name.start (s'.ask (r.Q (m + 1))) f.1 f.2 b.g D).cost := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
  have h1 := (ha.num hi).1
  rw [bases_get, Option.map_eq_some_iff] at hi
  obtain ⟨x, h2, h3⟩ := hi
  unfold nameCost; subst es
  simp only [hm, hf, h1, h2]
  rw [if_pos (by rw [h3]; exact hD)]

theorem name_old {s' : GroupSt T A A'} (es : r.play W.seed (m + 1) = s') (hm : r.cs[m]? = some (D, .event v)) (ha : All s' h) {f : Bool × ℕ} (hf : s'.fam = some f) {b : Base} (hb : b ∈ bases s') (hD : b.D ≠ D) (hv : b.g.dom.Sees v.c.2)
    (hg : b.g ∈ (meaning₀ W r).G.V (r.I.loc W D)) : nameCost W r m b.g = ((GroupSt.searches (r.play W.seed m) b.g.name).map fun n => (T.name.move (s'.ask (r.Q (m + 1))) b.g D v n).cost).getD 0 := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
  have h1 := (ha.num hi).1
  rw [bases_get, Option.map_eq_some_iff] at hi
  obtain ⟨x, h2, h3⟩ := hi
  unfold nameCost; subst es
  simp only [hm, hf, h1, h2]
  rw [if_neg (by rw [h3]; exact hD), if_pos ⟨hv, hg⟩]

/-- What the accounts of the logs and the searches have after `k` commands. -/
noncomputable def side (W : Truth) (r : Script (composeMake T B N A A')) (k : ℕ) (g : Gen) : ℕ := by
  classical exact ∑ m ∈ Finset.range k, shareOf W r g m + ∑ m ∈ (Finset.range k).filter (fun m => ∃ c ∈ r.cs[m]?, c.2.change = false), nameCost W r m g

theorem side_event (hm : r.cs[m]? = some (D, .event v)) (g : Gen) : side W r (m + 1) g = side W r m g + (shareOf W r g m + nameCost W r m g) := by
  classical
  unfold side
  rw [Finset.sum_range_succ, Finset.range_add_one, Finset.filter_insert, if_pos ⟨_, hm, rfl⟩, Finset.sum_insert (by simp)]
  omega

theorem side_mono (g : Gen) : side W r m g ≤ side W r (m + 1) g := by
  classical
  unfold side
  exact Nat.add_le_add (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ m))) (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ m))))

/-- The steps of one event that belong to no generation. -/
def eventK (K w t₀ S : ℕ) : ℕ := K * S + 3 * (w * t₀) + slack w

/-- **One event in the accounts.** -/
theorem spent_event (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r) (hw : (meaning₀ W r).G.levels ≤ w)
    (ht : ∀ s, ∀ g ∈ (meaning₀ W r).G.V s, ¬ g.dom.Small → g.terms.length ≤ t₀) (hN : (r.play W.seed 0).fx.N = N) (hS : 1 ≤ N.S) (hm : r.cs[m]? = some (D, .event v)) (hs : Stand W r m h) : ∃ h', Stand W r (m + 1) h' ∧
    pot (r.play W.seed m) h + ((bases (r.play W.seed m)).map fun b => side W r m b.g).sum + r.price W.seed m ≤ pot (r.play W.seed (m + 1)) h' + ((bases (r.play W.seed (m + 1))).map fun b => side W r (m + 1) b.g).sum + eventK K w t₀ N.S := by
  classical
  obtain ⟨N', p, st⟩ := stand_event hr hG hsh hL hm hs
  refine ⟨_, st, ?_⟩
  obtain ⟨d1, _, d3, _, _⟩ := event_clock hr hsh hm
  obtain ⟨⟨l1, l2, l3⟩, _, l5⟩ := hL.event m D v hm
  have cost := p.cost
  have be := p.bases_eq
  have hf := p.fam
  simp only at l1 l2 l3 l5 cost
  generalize eh : nextH W r m D v h = h' at st cost ⊢
  set G := (meaning₀ W r).G
  generalize es : r.play W.seed m = s at *
  generalize es' : r.play W.seed (m + 1) = s' at *
  set o := (T.log.event s.fx D v s.logs).val.2 with eo
  -- the searches
  have q1 : ((o.1.filter fun g => decide (g.name ∉ o.2.map fun x => x.1.name)).map fun g => ((GroupSt.searches s g.name).map fun n => (T.name.move (GroupSt.ask s' (r.Q (m + 1))) g D v n).cost).getD 0).sum ≤
      ((bases s).map fun b => nameCost W r m b.g).sum := by
    rcases hfam : GroupSt.fam s with _ | f
    · have hq := hs.quiet (by rw [es]; exact hfam)
      rw [es] at hq
      refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      rw [List.map_congr_left fun g _ => by rw [hq g.name]]
      simp
    · have hsub : ∀ g ∈ o.1.filter (fun g => decide (g.name ∉ o.2.map fun x => x.1.name)), (g ∈ G.V (r.I.loc W (r.dateAt m)) ∧ g.dom.Sees v.c.2) ∧ g ∈ G.V (r.I.loc W D) := fun g hg => by
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hg
        refine ⟨by rw [l1, List.mem_filter] at h1; exact ⟨h1.1, of_decide_eq_true h1.2⟩, ?_⟩
        by_contra h3
        have := (l3 g h1).2 h3
        obtain ⟨x, h4, rfl⟩ := List.mem_map.1 this
        exact (of_decide_eq_true h2) (List.mem_map_of_mem (f := fun x : Gen × List Plan => x.1.name) h4)
      have old : ∀ g, g ∈ G.V (r.I.loc W (r.dateAt m)) → ∃ b ∈ bases s, b.g = g := fun g hg => by
        have := (hs.made g).1 (History.mem_made.2 ⟨_, le_rfl, hg⟩)
        rw [es] at this
        exact List.mem_map.1 this
      have nd : (o.1.filter fun g => decide (g.name ∉ o.2.map fun x => x.1.name)).Nodup := by rw [l1]; exact ((hG.nodup _).filter _).filter _
      rw [show ((bases s).map fun b => nameCost W r m b.g) = ((bases s).map Base.g).map (nameCost W r m) from by rw [List.map_map]; rfl]
      refine le_trans (le_of_eq ?_) (sum_subset_le nd (fun g hg => ?_) (nameCost W r m))
      · congr 1
        refine List.map_congr_left fun g hg => ?_
        obtain ⟨⟨h1, h2⟩, h3⟩ := hsub g hg
        obtain ⟨b, h4, rfl⟩ := old g h1
        have := hs.date b (by rw [es]; exact h4)
        rw [name_old es' hm (es' ▸ st.all) (hf.trans hfam) (by rw [be]; exact List.mem_append_left _ h4) (by omega) h2 h3, es]
      · obtain ⟨b, h4, h5⟩ := old g (hsub g hg).1.1
        exact List.mem_map.2 ⟨b, h4, h5⟩
  have q2 : (match GroupSt.fam s with
      | none => 0
      | some f => (N'.map fun b => (T.name.start (GroupSt.ask s' (r.Q (m + 1))) f.1 f.2 b.g D).cost).sum) ≤ (N'.map fun b => nameCost W r m b.g).sum := by
    rcases hfam : GroupSt.fam s with _ | f
    · exact Nat.zero_le _
    · refine le_of_eq (congrArg List.sum (List.map_congr_left fun b hb => ?_))
      exact (name_new es' hm (es' ▸ st.all) (hf.trans hfam) (by rw [be]; exact List.mem_append_right _ hb) (p.date b hb)).symm
  -- the logs
  have q3 : logCost W r m ≤ ((bases s).map fun b => shareOf W r b.g m).sum + K * N.S := by
    by_cases hX : o.2.map Prod.fst = []
    · have : o.2 = [] := List.map_eq_nil_iff.1 hX
      rw [this] at l5; simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at l5
      exact l5.trans (Nat.le_add_left _ _)
    · refine le_trans ?_ (Nat.le_add_right _ _)
      rw [show ((bases s).map fun b => shareOf W r b.g m) = ((bases s).map Base.g).map (fun g => shareOf W r g m) from by rw [List.map_map]; rfl]
      have fN : (r.play W.seed m).fx.N.S = N.S := by rw [hs.fx, hN]
      refine share_sum hm (by rw [fN]; exact hS) ?_ (by rw [es]; exact hX) _ fun g hg => ?_
      · rw [es]; exact l2.nodup (by rw [l1]; exact (hG.nodup _).filter _)
      · rw [es] at hg
        have h1 := l2.subset hg
        rw [l1, List.mem_filter] at h1
        have := (hs.made g).1 (History.mem_made.2 ⟨_, le_rfl, h1.1⟩)
        rw [es] at this; exact this
  -- the generations on the way
  have q4 : o.1.length ≤ w := by
    rw [l1, ← List.countP_eq_length_filter]; exact (hG.path_length _ _).trans hw
  have q5 : (o.1.map loopOf).sum ≤ w * t₀ := by
    refine (List.sum_le_card_nsmul _ t₀ fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ q4)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    rw [l1, List.mem_filter] at hg
    unfold loopOf; split_ifs with hc
    · exact Nat.zero_le _
    · exact ht _ g hg.1 hc
  have q6 : slack o.1.length ≤ slack w := by unfold slack; have := Nat.mul_le_mul q4 q4; omega
  -- together
  have q7 : ((bases s).map fun b => side W r m b.g).sum + ((bases s).map fun b => shareOf W r b.g m).sum + (((bases s).map fun b => nameCost W r m b.g).sum + (N'.map fun b => nameCost W r m b.g).sum) ≤ ((bases s').map fun b => side W r (m + 1) b.g).sum := by
    rw [be, List.map_append, List.sum_append, ← Nat.add_assoc]
    refine Nat.add_le_add (le_of_eq ?_) (sum_map_le_sum_map fun b _ => by rw [side_event hm]; omega)
    rw [← sum_map_add', ← sum_map_add']
    exact congrArg List.sum (List.map_congr_left fun b _ => by rw [side_event hm]; omega)
  have q8 := cost.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left q3 _) q1) q2) (Nat.mul_le_mul_left 3 q5)) q6)
  unfold eventK
  omega

theorem add_up {a p s c e x p' s' E : ℕ} (h1 : a ≤ p + s + c + e) (h2 : p + s + x ≤ p' + s' + E) : a + x ≤ p' + s' + c + (e + E) := by omega

/-- **All steps until the command `k`.** -/
theorem spent (hr : r.Right Z W S κ₀) (hG : (meaning₀ W r).G.Good w) (hsh : Shows W r.I (meaning₀ W r).G r.now) (hL : LogFacts K W r) (hw : (meaning₀ W r).G.levels ≤ w)
    (ht : ∀ s, ∀ g ∈ (meaning₀ W r).G.V s, ¬ g.dom.Small → g.terms.length ≤ t₀) (hS : 1 ≤ N.S) : ∀ k, k ≤ r.cs.length → ∃ h, Stand W r k h ∧
    r.work W.seed k ≤ pot (r.play W.seed k) h + ((bases (r.play W.seed k)).map fun b => side W r k b.g).sum + (K * (r.Z.length + N.S) + bits W.n + 3) + eventK K w t₀ N.S * r.I.loc W (r.dateAt k)
  | 0, _ => by
    obtain ⟨⟨a1, _⟩, a2⟩ := stand_birth hG hL
    exact ⟨_, a1, a2.trans (by omega)⟩
  | k + 1, hk => by
    classical
    obtain ⟨h, a1, a2⟩ := spent hr hG hsh hL hw ht hS k (by omega)
    have hc := List.getElem?_eq_getElem (show k < r.cs.length by omega)
    rcases hx : r.cs[k] with ⟨D, c⟩
    rw [hx] at hc
    have wk : r.work W.seed (k + 1) = r.work W.seed k + if c.change = false then r.price W.seed k else 0 := by
      unfold Script.work
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h0 : c.change = false
      · rw [if_pos ⟨_, hc, h0⟩, Finset.sum_insert (by simp), if_pos h0]; omega
      · rw [if_neg (fun ⟨c', h1, h2⟩ => h0 (by rw [hc] at h1; cases h1; exact h2)), if_neg h0]; omega
    by_cases h0 : c.change = true
    · obtain ⟨f, s₀, h1, h2⟩ := tagged_change (W := W) hc h0
      obtain ⟨b1, b2, b3⟩ := stand_change hr hc h0 a1 h1 h2
      refine ⟨h, b1, ?_⟩
      rw [wk, if_neg (by rw [h0]; exact Bool.noConfusion), b2, b3]
      have e1 : ((bases (r.play W.seed k)).map fun b => side W r k b.g).sum ≤ ((bases (r.play W.seed k)).map fun b => side W r (k + 1) b.g).sum := sum_map_le_sum_map fun b _ => side_mono b.g
      have e2 : r.I.loc W (r.dateAt k) ≤ r.I.loc W (r.dateAt (k + 1)) := by
        rw [Script.dateAt_succ hc]
        exact Place.loc_mono (Script.dateAt_ge hr (by omega)).1 (Script.dateAt_next hr hc)
      have e3 := Nat.mul_le_mul_left (eventK K w t₀ N.S) e2
      omega
    cases c with
    | event v =>
      obtain ⟨h', b1, b2⟩ := spent_event hr hG hsh hL hw ht (stand_birth hG hL).1.2 hS hc a1
      refine ⟨h', b1, ?_⟩
      have cl := (event_clock hr hsh hc).2.2.1
      rw [wk, if_pos (by exact rfl), Script.dateAt_succ hc]
      simp only
      rw [cl]
      have := Nat.mul_succ (eventK K w t₀ N.S) (r.I.loc W (r.dateAt k))
      rw [← Nat.succ_eq_add_one, this]
      exact add_up a2 b2
    | expose L => exact absurd rfl h0
    | open_ C V => exact absurd rfl h0

end RangeLIS.Curve.Ind.Comp.Honest
