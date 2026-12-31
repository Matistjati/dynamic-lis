import RangeLIS.Short.LegSeat

/-!
# Short proof: one part of a crossing unit that supplies one matrix

**Paper:** `sec:helpers`, `sec:periods`.  From the claims of a part (`SideClaims`) for its own life to what the unit sees at its own dates (the same for groups: `LegSeat.lean`).
* `chair_good`: the matrix is right between the last save and the present date of the unit;
* `chair_bill`: the time.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place Seed)

variable {W : Truth} {r : Life} {G : Given} {A : SMaker} {E : Env} {ω K k : ℕ}

/-- The part after `k` commands of the unit. -/
def chairAt (A : SMaker) (W : Truth) (r : Life) (G : Given) (k : ℕ) : Chair A := (⟨G, (A.birth G).val, 0⟩ : Chair A).run W.seed r.G.I.g (r.cs.take k)

theorem chairAt_succ {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : chairAt A W r G (k + 1) = ((chairAt A W r G k).step W.seed r.G.I.g c.1 c.2).val := by
  unfold chairAt Chair.run; rw [List.take_add_one, hc]; simp

theorem chairAt_play : (chairAt A W r G k).G = G ∧ (chairAt A W r G k).s = (partLife W r G k).splay A (partCs W r G k).length :=
  let p := chair_play A W.seed r.G.I.g G (r.date k) (r.cs.take k)
  ⟨p.1, p.2.1⟩

theorem chairAt_k : (chairAt A W r G k).k = partCnt W r G k := by
  unfold chairAt partCnt
  generalize r.cs.take k = l
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l c ih =>
    have g := (chair_play A W.seed r.G.I.g G 0 l).1
    rw [cnt_snoc, ← ih]
    have e : (⟨G, (A.birth G).val, 0⟩ : Chair A).run W.seed r.G.I.g (l ++ [c]) = (((⟨G, (A.birth G).val, 0⟩ : Chair A).run W.seed r.G.I.g l).step W.seed r.G.I.g c.1 c.2).val := by simp [Chair.run]
    rw [e]
    obtain ⟨D, c⟩ := c
    generalize (⟨G, (A.birth G).val, 0⟩ : Chair A).run W.seed r.G.I.g l = y at g
    unfold Chair.step hears cntStep
    rw [g]
    cases c with
    | event v =>
      show _ = if (toward W.X W.n r.G.I.g G.I v).isSome then _ else _
      cases q : toward W.X W.n r.G.I.g G.I v with
      | none => simp only [show toward W.seed.X W.seed.n r.G.I.g G.I v = none from q]; rfl
      | some w => simp only [show toward W.seed.X W.seed.n r.G.I.g G.I v = some w from q]; rfl
    | finish => by_cases p : y.k = 0 <;> simp [p]
    | renew => by_cases p : y.k = 0 <;> simp [p]

/-- **What a part of a unit must have**, for the lives with `P`. -/
structure Sits (W : Truth) (E : Env) (P : Truth → Life → Prop) (r : Life) (G : Given) : Prop where
  ok : r.Ok W E
  fits : G.Fits W r.G.I.D₀ r.G
  cond : ∀ k ≤ r.cs.length, P W (partLife W r G k)

variable {P : Truth → Life → Prop}

theorem Sits.life (H : Sits W E P r G) (k : ℕ) : (partLife W r G k).Ok W E :=
  ⟨H.ok.truth, H.ok.size, by rw [show (partLife W r G k).G.N = r.G.N from H.fits.nums]; exact H.ok.nums, part_right H.ok.right H.fits k⟩

/-- The dates of the part, as those of the unit. -/
theorem Sits.dates (H : Sits W E P r G) (hk : k ≤ r.cs.length) : let c := partLife W r G k
    G.I.pop W (c.saved c.cs.length) = G.I.pop W (r.saved k) ∧ G.I.pop W (c.date c.cs.length) = G.I.pop W (r.date k) ∧ G.I.own W (c.saved c.cs.length) (c.date c.cs.length) = G.I.own W (r.saved k) (r.date k) ∧
      (c.fin c.cs.length ↔ r.fin k ∧ 0 < partCnt W r G k) := by
  intro c
  obtain ⟨-, ⟨a1, a2⟩, a3, a4⟩ := child_dates H.ok.right H.fits k hk
  obtain ⟨b1, b2, b3⟩ := child_date H.ok.right H.fits k
  refine ⟨pop_flat H.ok.truth a1 a3, pop_flat H.ok.truth b1 b2, ?_, ?_⟩
  · have e1 := Place.own_split (W := W) (I := G.I) a1 a2
    have e2 := Place.own_split (W := W) (I := G.I) b3 b1
    rw [a3, List.nil_append] at e1
    rw [b2, List.append_nil] at e2
    exact e2.symm.trans e1
  · rw [← a4]
    show (∃ D, (c.cs.take c.cs.length).getLast? = some (D, .finish)) ↔ _
    rw [List.take_length]; rfl

/-- **The matrix of a part, as the unit sees it.** -/
theorem chair_good {B : Life → ℕ} {y : Life → ℕ → ℕ} {y' : Life → ℕ} {Sh : Given → Shape} {M : Truth → Given → ℕ → Mat} {cF cR : Life → ℕ} (hA : SideClaims E ω K A P B y y' Sh M cF cR)
    (hM : ∀ u u', G.I.pop W u = G.I.pop W u' → M W G u = M W G u') (h1 : 1 ≤ ω) (hK : 1 ≤ K) (H : Sits W E P r G) (hk : k ≤ r.cs.length) : let e := (G.I.own W (r.saved k) (r.date k)).length
    (chairAt A W r G k).side.Good (Sh G) (M W G (r.saved k)) (M W G (r.date k)) e ω (by classical exact if r.fin k then ω else K) (by classical exact (if r.fin k then ω else K * cF (partLife W r G k)) * e)
      (by classical exact (if r.fin k then ω else K * K * cR (partLife W r G k)) * e) (r.fin k) := by
  classical
  intro e
  obtain ⟨d1, d2, d3, d4⟩ := H.dates hk
  have v := hA.side W _ (H.life k) (H.cond k hk) _ le_rfl
  have e1 : M W (partLife W r G k).G ((partLife W r G k).saved (partLife W r G k).cs.length) = M W G (r.saved k) := hM _ _ d1
  have e2 : M W (partLife W r G k).G ((partLife W r G k).date (partLife W r G k).cs.length) = M W G (r.date k) := hM _ _ d2
  have e3 : ((partLife W r G k).G.I.own W ((partLife W r G k).saved (partLife W r G k).cs.length) ((partLife W r G k).date (partLife W r G k).cs.length)).length = e := congrArg List.length d3
  dsimp only at v
  rw [e1, e2, e3] at v
  obtain ⟨p1, p2⟩ := chairAt_play (A := A) (W := W) (r := r) (G := G) (k := k)
  unfold Chair.side
  rw [chairAt_k, p2]
  have cn : partCnt W r G k = e := (child_dates H.ok.right H.fits k hk).1
  have ds := (child_dates H.ok.right H.fits k hk).2.1.2
  by_cases z : partCnt W r G k = 0
  · rw [if_pos z]
    have z' : e = 0 := cn ▸ z
    have e4 : G.I.own W (r.saved k) (r.date k) = [] := List.eq_nil_of_length_eq_zero z'
    rw [z'] at v ⊢
    exact v.quiet (hM _ _ (pop_flat H.ok.truth ds e4)) (by split_ifs <;> assumption)
  · rw [if_neg z]
    have e5 : ((partLife W r G k).fin (partLife W r G k).cs.length) = r.fin k := propext (d4.trans ⟨fun q => q.1, fun q => ⟨q, Nat.pos_of_ne_zero z⟩⟩)
    simp only [e5] at v
    exact v

/-! ### Costs -/

theorem chair_step {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : let x := chairAt A W r G k; let l := partCs W r G k
    (partCs W r G (k + 1) = l ∧ (x.step W.seed r.G.I.g c.1 c.2).cost = 1) ∨ ∃ c', partCs W r G (k + 1) = l ++ [(c.1, c')] ∧ (x.step W.seed r.G.I.g c.1 c.2).cost = 1 + (A.act x.s c.1 c').cost := by
  intro x l
  have g : x.G = G := chairAt_play.1
  have xk : x.k = partCnt W r G k := chairAt_k
  rcases hears_thin (W := W) (G := G) hc with ⟨h1, h2⟩ | ⟨c', k', h1, h2⟩
  · left; refine ⟨h2, ?_⟩; unfold Chair.step; rw [g, xk, h1]; rfl
  · right; refine ⟨c', h2, ?_⟩; unfold Chair.step; rw [g, xk, h1]; rfl

theorem sprice_append (G : Given) (now now' : ℕ) (cs cs' : List (ℕ × Cmd)) {k : ℕ} (hk : k < cs.length) : (⟨G, cs ++ cs', now'⟩ : Life).sprice A k = (⟨G, cs, now⟩ : Life).sprice A k := by
  unfold Life.sprice
  rw [splay_append A G now now' cs cs' k hk.le]
  show (match (cs ++ cs')[k]? with | some c => _ | none => _) = _
  rw [List.getElem?_append_left hk]
  cases cs[k]? <;> rfl

/-- The time of one command. -/
def chairPrice (A : SMaker) (W : Truth) (r : Life) (G : Given) (k : ℕ) : ℕ := match r.cs[k]? with
  | some c => ((chairAt A W r G k).step W.seed r.G.I.g c.1 c.2).cost
  | none => 0

theorem chair_bill : ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, chairPrice A W r G i = k + ∑ i ∈ Finset.range (partCs W r G k).length, (partLife W r G k).sprice A i
  | 0, _ => by simp [partCs, thin]
  | k + 1, hk => by
    have ih := chair_bill k (by omega)
    obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [Finset.sum_range_succ, ih]
    unfold chairPrice
    rw [hc]
    dsimp only
    rcases chair_step (A := A) (W := W) (G := G) hc with ⟨h1, h3⟩ | ⟨c', h1, h4⟩
    · rw [h3]
      unfold partLife; rw [h1]
      have : ∀ i ∈ Finset.range (partCs W r G k).length, (⟨G, partCs W r G k, r.date (k + 1)⟩ : Life).sprice A i = (⟨G, partCs W r G k, r.date k⟩ : Life).sprice A i := fun i hi => by
        have := sprice_append (A := A) G (r.date k) (r.date (k + 1)) (partCs W r G k) [] (Finset.mem_range.1 hi)
        rwa [List.append_nil] at this
      have e2 := Finset.sum_congr rfl this
      rw [e2]
      have e3 : ∀ X : ℕ, k + X + 1 = k + 1 + X := fun X => by omega
      exact e3 _
    · rw [h4]
      have xs := (chairAt_play (A := A) (W := W) (r := r) (G := G) (k := k)).2
      unfold partLife at xs ⊢; rw [h1]
      rw [List.length_append, List.length_singleton]
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i hi => sprice_append G (r.date k) (r.date (k + 1)) (partCs W r G k) [(c.1, c')] (Finset.mem_range.1 hi)]
      have last : (⟨G, partCs W r G k ++ [(c.1, c')], r.date (k + 1)⟩ : Life).sprice A (partCs W r G k).length = (A.act (chairAt A W r G k).s c.1 c').cost := by
        unfold Life.sprice
        rw [splay_append A G (r.date k) _ _ _ _ le_rfl, ← xs]
        show (match (partCs W r G k ++ [(c.1, c')])[(partCs W r G k).length]? with | some c => _ | none => _) = _
        simp only [List.getElem?_concat_length]
      rw [last]; omega

end RangeLIS.Short
