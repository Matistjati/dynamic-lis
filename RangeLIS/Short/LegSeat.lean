import RangeLIS.Short.LegDates
import RangeLIS.Short.LegMove

/-!
# Short proof, leg calculations, 3: one group of a calculation

**Paper:** `sec:periods`, `lem:prices`.  From the claims of a group (`GroupClaims`) for its own life to what the parent sees, at the dates of the parent:
* `seat_good`: the view is right between the last save and the present date of the parent, finished if the parent is;
* `seat_terms`: after each command the terms are the old ones or new ones, and the new ones can be prepared;
* `seat_bill`: the time, with the weights of the new terms.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place Seed)

variable {W : Truth} {r : Life} {G : Given} {A : GMaker} {E : Env} {ω K h k : ℕ} {js : List ℕ}

/-- The group after `k` commands of its parent. -/
def seatAt (A : GMaker) (W : Truth) (r : Life) (G : Given) (js : List ℕ) (k : ℕ) : Seat A := (⟨G, (A.birth G).val, 0, js⟩ : Seat A).run W.seed r.G.I.g (r.cs.take k)

theorem seatAt_succ {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : seatAt A W r G js (k + 1) = ((seatAt A W r G js k).step W.seed r.G.I.g c.1 c.2).val := by
  unfold seatAt Seat.run; rw [List.take_add_one, hc]; simp

theorem seatAt_play : (seatAt A W r G js k).G = G ∧ (seatAt A W r G js k).s = (partLife W r G k).gplay A (partCs W r G k).length :=
  let p := seat_play A W.seed r.G.I.g G (r.date k) js (r.cs.take k)
  ⟨p.1, p.2.1⟩

theorem seatAt_k : (seatAt A W r G js k).k = partCnt W r G k := by
  unfold seatAt partCnt
  generalize r.cs.take k = l
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l c ih =>
    have g := (seat_play A W.seed r.G.I.g G 0 js l).1
    rw [cnt_snoc, ← ih]
    have e : (⟨G, (A.birth G).val, 0, js⟩ : Seat A).run W.seed r.G.I.g (l ++ [c]) = (((⟨G, (A.birth G).val, 0, js⟩ : Seat A).run W.seed r.G.I.g l).step W.seed r.G.I.g c.1 c.2).val := by simp [Seat.run]
    rw [e]
    obtain ⟨D, c⟩ := c
    generalize (⟨G, (A.birth G).val, 0, js⟩ : Seat A).run W.seed r.G.I.g l = y at g
    unfold Seat.step hears cntStep
    rw [g]
    cases c with
    | event v =>
      show _ = if (toward W.X W.n r.G.I.g G.I v).isSome then _ else _
      cases q : toward W.X W.n r.G.I.g G.I v with
      | none => simp only [show toward W.seed.X W.seed.n r.G.I.g G.I v = none from q]; rfl
      | some w => simp only [show toward W.seed.X W.seed.n r.G.I.g G.I v = some w from q]; rfl
    | finish => by_cases p : y.k = 0 <;> simp [p]
    | renew => by_cases p : y.k = 0 <;> simp [p]

/-- **What a group in a calculation must have.** -/
structure Inside (W : Truth) (E : Env) (h : ℕ) (r : Life) (G : Given) : Prop where
  ok : r.Ok W E
  fits : G.Fits W r.G.I.D₀ r.G
  cap : ∀ D, G.I.D₀ ≤ D → D ≤ r.now → Cap G.N.g G.N.S h (G.I.pop W D).card

theorem Inside.life (H : Inside W E h r G) (hk : k ≤ r.cs.length) : (partLife W r G k).Ok W E ∧ ∀ D, G.I.D₀ ≤ D → D ≤ r.date k → Cap G.N.g G.N.S h (G.I.pop W D).card :=
  ⟨⟨H.ok.truth, H.ok.size, by rw [show (partLife W r G k).G.N = r.G.N from H.fits.nums]; exact H.ok.nums, part_right H.ok.right H.fits k⟩,
    fun D h1 h2 => H.cap D h1 (h2.trans (Clock.date_now H.ok.right hk).2)⟩

/-- The dates of the part, as those of the parent. -/
theorem Inside.dates (H : Inside W E h r G) (hk : k ≤ r.cs.length) : let c := partLife W r G k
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

theorem seat_good (hA : GroupClaims E ω K h A) (h1 : 1 ≤ ω) (hK : 1 ≤ K) (H : Inside W E h r G) (hk : k ≤ r.cs.length) :
    (seatAt A W r G js k).view.Good W G.I (r.saved k) (r.date k) ω (by classical exact if r.fin k then ω else K) (by classical exact if r.fin k then ω else K * G.N.g) (by classical exact if r.fin k then ω else K * K * G.N.g ^ 2) (r.fin k) (Pairs G.I) G.src G.i₀ := by
  classical
  obtain ⟨L, C⟩ := H.life hk
  obtain ⟨d1, d2, d3, d4⟩ := H.dates hk
  have v := hA.view W _ L C _ le_rfl
  have v := v.move d1 d2 d3
  obtain ⟨p1, p2⟩ := seatAt_play (A := A) (W := W) (r := r) (G := G) (js := js) (k := k)
  unfold Seat.view
  rw [seatAt_k, p2]
  have cn := (child_dates H.ok.right H.fits k hk).1
  have ds := (child_dates H.ok.right H.fits k hk).2.1.2
  by_cases z : partCnt W r G k = 0
  · rw [ite_eq_left z]
    have e : G.I.own W (r.saved k) (r.date k) = [] := List.eq_nil_of_length_eq_zero (by rw [← cn, z])
    exact GView.Good.quiet v e (pop_flat H.ok.truth ds e) (by split_ifs <;> assumption)
  · rw [ite_eq_right z]
    have e : ((partLife W r G k).fin (partLife W r G k).cs.length) = r.fin k := propext (d4.trans ⟨fun q => q.1, fun q => ⟨q, Nat.pos_of_ne_zero z⟩⟩)
    simp only [e] at v
    exact v

/-! ### Terms -/

theorem stays_refl (τ : TermView) : Stays τ τ := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  cases τ.body <;> trivial

theorem stays_still {τ τ' : TermView} (h : Stays τ τ') : Stays τ.still τ' ∧ Stays τ τ'.still := by
  obtain ⟨box, leaf, body, rows, size, points⟩ := τ
  obtain ⟨box', leaf', body', rows', size', points'⟩ := τ'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases body <;> cases body' <;> first | exact h5.elim | skip
  · exact ⟨⟨h1, h2, h3, h4, trivial⟩, ⟨h1, h2, h3, h4, trivial⟩⟩
  · refine ⟨⟨h1, h2, h3, h4, ?_⟩, ⟨h1, h2, h3, h4, ?_⟩⟩
    · show List.map _ _ = List.map _ (List.map _ _); rw [List.map_map]; exact h5
    · show List.map _ (List.map _ _) = List.map _ _; rw [List.map_map]; exact h5

theorem Fresh.move {I : Place} {u u' : ℕ} {τ : TermView} (h : Fresh W I u τ) (e : I.pop W u = I.pop W u') : Fresh W I u' τ := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [← e]; exact h1, by rw [← e]; exact h2⟩

theorem Fresh.still {I : Place} {u : ℕ} {τ : TermView} (h : Fresh W I u τ) : Fresh W I u τ.still := ⟨h.rows, h.points⟩

/-- The view of a seat and the view of its program have the same terms, up to `still`. -/
theorem seat_term {x : Seat A} {j : ℕ} {τ : TermView} (h : (x.view.term j).val = some τ) : ∃ τ₀, ((A.view x.s).term j).val = some τ₀ ∧ (τ = τ₀ ∨ τ = τ₀.still) := by
  unfold Seat.view at h
  split_ifs at h
  · obtain ⟨τ₀, h1, h2⟩ := GView.still_term.1 h
    exact ⟨τ₀, h1, .inr h2⟩
  · exact ⟨τ, h, .inl rfl⟩

theorem seat_term' {x : Seat A} {j : ℕ} {τ₀ : TermView} (h : ((A.view x.s).term j).val = some τ₀) : ∃ τ, (x.view.term j).val = some τ ∧ (τ = τ₀ ∨ τ = τ₀.still) := by
  unfold Seat.view
  split_ifs
  · exact ⟨_, GView.still_term.2 ⟨τ₀, h, rfl⟩, .inr rfl⟩
  · exact ⟨τ₀, h, .inl rfl⟩

theorem seat_none {x : Seat A} {j : ℕ} : (x.view.term j).val = none ↔ ((A.view x.s).term j).val = none := by
  constructor <;> intro h <;> by_contra n
  · obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 n
    obtain ⟨τ', q, -⟩ := seat_term' hτ
    rw [h] at q; cases q
  · obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 n
    obtain ⟨τ', q, -⟩ := seat_term hτ
    rw [h] at q; cases q

theorem stays_any {τ τ' σ σ' : TermView} (h : Stays τ τ') (e : σ = τ ∨ σ = τ.still) (e' : σ' = τ' ∨ σ' = τ'.still) : Stays σ σ' := by
  rcases e with rfl | rfl <;> rcases e' with rfl | rfl
  · exact h
  · exact (stays_still h).2
  · exact (stays_still h).1
  · exact (stays_still (stays_still h).2).1

/-- What `hears` says, in the words of `partCs`. -/
theorem hears_thin {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : (hears W.seed r.G.I.g G.I (partCnt W r G k) c.2 = none ∧ partCs W r G (k + 1) = partCs W r G k) ∨
    ∃ c' k', hears W.seed r.G.I.g G.I (partCnt W r G k) c.2 = some (c', k') ∧ partCs W r G (k + 1) = partCs W r G k ++ [(c.1, c')] := by
  rw [partCs_succ hc]
  obtain ⟨D, c⟩ := c
  unfold hears
  cases c with
  | event v =>
    cases q : toward W.X W.n r.G.I.g G.I v with
    | none => left; simp [thin, q, show toward W.seed.X W.seed.n r.G.I.g G.I v = none from q]
    | some w => right; exact ⟨.event w, _, by simp [show toward W.seed.X W.seed.n r.G.I.g G.I v = some w from q]; rfl, by simp [thin, q]⟩
  | finish => by_cases p : partCnt W r G k = 0
              · left; simp [thin, p]
              · right; exact ⟨.finish, _, by simp [p]; rfl, by simp [thin, Nat.pos_of_ne_zero p]⟩
  | renew => by_cases p : partCnt W r G k = 0
             · left; simp [thin, p]
             · right; exact ⟨.renew, _, by simp [p]; rfl, by simp [thin, Nat.pos_of_ne_zero p]⟩

/-- One command of the parent, for the seat. -/
theorem seat_step {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : let x := seatAt A W r G js k; let y := seatAt A W r G js (k + 1); let l := partCs W r G k
    (partCs W r G (k + 1) = l ∧ y = { x with new := [] } ∧ (x.step W.seed r.G.I.g c.1 c.2).cost = 1) ∨
      ∃ c', partCs W r G (k + 1) = l ++ [(c.1, c')] ∧ y.s = (A.act x.s c.1 c').val.1 ∧ y.new = (A.act x.s c.1 c').val.2 ∧ (x.step W.seed r.G.I.g c.1 c.2).cost = 1 + (A.act x.s c.1 c').cost := by
  intro x y l
  have e : y = (x.step W.seed r.G.I.g c.1 c.2).val := seatAt_succ hc
  have g : x.G = G := seatAt_play.1
  have xk : x.k = partCnt W r G k := seatAt_k
  rw [e]
  rcases hears_thin (W := W) (G := G) hc with ⟨h1, h2⟩ | ⟨c', k', h1, h2⟩
  · left; refine ⟨h2, ?_, ?_⟩ <;> · unfold Seat.step; rw [g, xk, h1]; rfl
  · right; refine ⟨c', h2, ?_, ?_, ?_⟩ <;> · unfold Seat.step; rw [g, xk, h1]; rfl

/-- **New and old terms.** -/
theorem seat_terms (hA : GroupClaims E ω K h A) (H : Inside W E h r G) {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : let x := seatAt A W r G js k; let y := seatAt A W r G js (k + 1)
    y.new.Nodup ∧ ∀ j τ', (y.view.term j).val = some τ' → if j ∈ y.new then Fresh W G.I (r.saved (k + 1)) τ' ∧ (x.view.term j).val = none
      else ∃ τ, (x.view.term j).val = some τ ∧ Stays τ τ' := by
  intro x y
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  rcases seat_step (A := A) (W := W) (G := G) (js := js) hc with ⟨h1, h2, -⟩ | ⟨c', h1, h2, h3, -⟩
  · have e : y = { x with new := [] } := h2
    rw [e]
    refine ⟨List.nodup_nil, fun j τ' q => ?_⟩
    rw [ite_eq_right (List.not_mem_nil)]
    exact ⟨τ', q, stays_refl τ'⟩
  · obtain ⟨L, C⟩ := H.life (k := k + 1) hk
    have cl : (partLife W r G (k + 1)).cs = partCs W r G k ++ [(c.1, c')] := h1
    have get : (partLife W r G (k + 1)).cs[(partCs W r G k).length]? = some (c.1, c') := by rw [cl]; simp
    have fr := hA.fresh W _ L C _ _ get
    have xs : (partLife W r G (k + 1)).gplay A (partCs W r G k).length = x.s := by
      rw [show x.s = _ from seatAt_play.2]
      show (⟨G, partCs W r G (k + 1), r.date (k + 1)⟩ : Life).gplay A _ = (⟨G, partCs W r G k, r.date k⟩ : Life).gplay A _
      rw [h1]; exact gplay_append A G _ _ _ _ _ le_rfl
    have ys : (partLife W r G (k + 1)).gplay A ((partCs W r G k).length + 1) = y.s := by
      rw [show y.s = _ from seatAt_play.2, h1, List.length_append]; rfl
    simp only [xs, ys] at fr
    have sv : G.I.pop W ((partLife W r G (k + 1)).saved ((partCs W r G k).length + 1)) = G.I.pop W (r.saved (k + 1)) := by
      have := (H.dates (k := k + 1) hk).1
      rw [cl, List.length_append] at this; exact this
    rw [show y.new = _ from h3]
    refine ⟨fr.1, fun j τ' q => ?_⟩
    obtain ⟨τ₀, q0, q1⟩ := seat_term q
    have := fr.2 j τ₀ q0
    split_ifs at this ⊢ with m
    · refine ⟨?_, seat_none.2 this.2⟩
      rcases q1 with rfl | rfl
      · exact this.1.move sv
      · exact (this.1.move sv).still
    · obtain ⟨σ, s1, s2⟩ := this
      obtain ⟨σ', t1, t2⟩ := seat_term' s1
      exact ⟨σ', t1, stays_any s2 t2 q1⟩

/-! ### Costs -/

theorem gprice_append (G : Given) (now now' : ℕ) (cs cs' : List (ℕ × Cmd)) {k : ℕ} (hk : k < cs.length) : (⟨G, cs ++ cs', now'⟩ : Life).gprice A k = (⟨G, cs, now⟩ : Life).gprice A k := by
  unfold Life.gprice
  rw [gplay_append A G now now' cs cs' k hk.le, gplay_append A G now now' cs cs' (k + 1) hk]
  show (match (cs ++ cs')[k]? with | some c => _ | none => _) = _
  rw [List.getElem?_append_left hk]
  cases cs[k]? <;> rfl

/-- The time of one command, and the weights of the terms that it has made. -/
def seatPrice (A : GMaker) (W : Truth) (r : Life) (G : Given) (js : List ℕ) (k : ℕ) : ℕ := match r.cs[k]? with
  | some c => ((seatAt A W r G js k).step W.seed r.G.I.g c.1 c.2).cost + ((seatAt A W r G js (k + 1)).new.map (Life.weight (A.view (seatAt A W r G js (k + 1)).s))).sum
  | none => 0

theorem seat_bill : ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, seatPrice A W r G js i = k + ∑ i ∈ Finset.range (partCs W r G k).length, (partLife W r G k).gprice A i
  | 0, _ => by simp [partCs, thin]
  | k + 1, hk => by
    have ih := seat_bill k (by omega)
    obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [Finset.sum_range_succ, ih]
    unfold seatPrice
    rw [hc]
    dsimp only
    rcases seat_step (A := A) (W := W) (G := G) (js := js) hc with ⟨h1, h2, h3⟩ | ⟨c', h1, h2, h3, h4⟩
    · rw [h3, h2]
      unfold partLife; rw [h1]
      simp only [List.map_nil, List.sum_nil]
      have : ∀ i ∈ Finset.range (partCs W r G k).length, (⟨G, partCs W r G k, r.date (k + 1)⟩ : Life).gprice A i = (partLife W r G k).gprice A i := fun i hi => by
        have := gprice_append (A := A) G (r.date k) (r.date (k + 1)) (partCs W r G k) [] (Finset.mem_range.1 hi)
        rwa [List.append_nil] at this
      have e2 := Finset.sum_congr rfl this
      rw [e2]
      have e3 : ∀ X : ℕ, k + X + (1 + 0) = k + 1 + X := fun X => by omega
      exact e3 _
    · rw [h4]
      have ys := (seatAt_play (A := A) (W := W) (r := r) (G := G) (js := js) (k := k + 1)).2
      have xs := (seatAt_play (A := A) (W := W) (r := r) (G := G) (js := js) (k := k)).2
      unfold partLife at ys xs ⊢; rw [h1] at ys ⊢
      rw [List.length_append, List.length_singleton] at ys ⊢
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i hi => gprice_append G (r.date k) (r.date (k + 1)) (partCs W r G k) [(c.1, c')] (Finset.mem_range.1 hi)]
      have last : (⟨G, partCs W r G k ++ [(c.1, c')], r.date (k + 1)⟩ : Life).gprice A (partCs W r G k).length =
          (A.act (seatAt A W r G js k).s c.1 c').cost + ((seatAt A W r G js (k + 1)).new.map (Life.weight (A.view (seatAt A W r G js (k + 1)).s))).sum := by
        unfold Life.gprice
        rw [← ys, gplay_append A G (r.date k) _ _ _ _ le_rfl, ← xs]
        show (match (partCs W r G k ++ [(c.1, c')])[(partCs W r G k).length]? with | some c => _ | none => _) = _
        simp only [List.getElem?_concat_length, h3]
      rw [last]; omega

end RangeLIS.Short
