import RangeLIS.Short.GroupAsk

/-!
# Short proof: lem:group-points, one term with all its pairs

`termT_spec`: the answers of the term say the right things, for the price `termPrice` of its patches and its helpers, and `itemPrice` for each pair.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box)
open RangeLIS.Curve.High (sumL)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

/-- A pair as a question again. -/
def qOf (x : Item) : Quest := ⟨x.v.i, x.v.z, x.v.z, x.v.lo, x.v.up, x.v.runs⟩

/-- `a … b` is the smallest interval with the names of all pairs of the list with ends in the term. -/
structure Hull (qs : List Quest) (t : Term) (a b : ℤ) : Prop where
  low : ∃ q ∈ qs, t.End q.z₁ ∧ q.i = a
  high : ∃ q ∈ qs, t.End q.z₁ ∧ q.i = b
  all : ∀ q ∈ qs, t.End q.z₁ → a ≤ q.i ∧ q.i ≤ b

theorem exists_hull {t : Term} : ∀ {qs : List Quest}, (∃ q ∈ qs, t.End q.z₁) → ∃ a b, Hull qs t a b
  | [], h => by simp at h
  | q :: qs, h => by
    by_cases c : ∃ q ∈ qs, t.End q.z₁
    · obtain ⟨a, b, ⟨q1, h1, h2, h3⟩, ⟨q2, h4, h5, h6⟩, h7⟩ := exists_hull c
      by_cases e : t.End q.z₁
      · refine ⟨min q.i a, max q.i b, ?_, ?_, fun r hr er => ?_⟩
        · rcases min_choice q.i a with k | k <;> rw [k]
          exacts [⟨q, List.mem_cons_self, e, rfl⟩, ⟨q1, List.mem_cons_of_mem _ h1, h2, h3⟩]
        · rcases max_choice q.i b with k | k <;> rw [k]
          exacts [⟨q, List.mem_cons_self, e, rfl⟩, ⟨q2, List.mem_cons_of_mem _ h4, h5, h6⟩]
        · rcases List.mem_cons.1 hr with rfl | hr
          · omega
          · have := h7 r hr er; omega
      · refine ⟨a, b, ⟨q1, List.mem_cons_of_mem _ h1, h2, h3⟩, ⟨q2, List.mem_cons_of_mem _ h4, h5, h6⟩, fun r hr er => ?_⟩
        rcases List.mem_cons.1 hr with rfl | hr
        exacts [absurd er e, h7 r hr er]
    · obtain ⟨r, hr, er⟩ := h
      rcases List.mem_cons.1 hr with rfl | hr
      · refine ⟨r.i, r.i, ⟨r, List.mem_cons_self, er, rfl⟩, ⟨r, List.mem_cons_self, er, rfl⟩, fun s hs es => ?_⟩
        rcases List.mem_cons.1 hs with rfl | hs
        exacts [⟨le_rfl, le_rfl⟩, absurd ⟨s, hs, es⟩ c]
      · exact absurd ⟨r, hr, er⟩ c

/-- The factor of all prices: `≲ 1`. -/
def bigP (w ω : ℕ) : ℕ := (ω + 1) * (60 * big w)
/-- The price of a term with `nF` patches and `s` events. -/
def termPrice (w ω κ cφ cρ nF s : ℕ) : ℕ := bigP w ω * (ω * κ * (nF + s + cφ * s) + cρ * s)
/-- The price of a pair in a term. -/
def itemPrice (w ω κ : ℕ) (x : Item) : ℕ := bigP w ω * (ω * κ) * (4 + x.v.runs.length)

theorem price_sum {w ω κ cφ cρ nF s Z R c : ℕ} (hZ : 1 ≤ Z) (hκ : 1 ≤ ω * κ) (hc : c ≤ Z + ω + 2 + (ω + 1) * (60 * (big w * pay (ω * κ) (1 + Z + R + nF + (s + 1) + cφ * s) (cρ * s)))) :
    c ≤ termPrice w ω κ cφ cρ nF s + bigP w ω * (ω * κ) * (4 * Z + R) := by
  have b1 : 1 ≤ big w := by unfold big; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have p1 : ω + 1 ≤ bigP w ω := by unfold bigP; nlinarith
  have p2 : ω + 3 ≤ bigP w ω := by
    have : (ω + 1) * (60 * 1) ≤ bigP w ω := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b1)
    omega
  have h : Z + ω + 2 ≤ bigP w ω * (ω * κ) * Z := by
    calc Z + ω + 2 ≤ (ω + 3) * Z := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ (p2.trans (Nat.le_mul_of_pos_right _ hκ))
  have h1 : bigP w ω * (ω * κ) ≤ bigP w ω * (ω * κ) * Z := Nat.le_mul_of_pos_right _ hZ
  have e : (ω + 1) * (60 * (big w * pay (ω * κ) (1 + Z + R + nF + (s + 1) + cφ * s) (cρ * s))) = termPrice w ω κ cφ cρ nF s + 2 * (bigP w ω * (ω * κ)) + bigP w ω * (ω * κ) * Z + bigP w ω * (ω * κ) * R := by
    unfold termPrice bigP pay; ring
  have e' : bigP w ω * (ω * κ) * (4 * Z + R) = 4 * (bigP w ω * (ω * κ) * Z) + bigP w ω * (ω * κ) * R := by ring
  omega

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- **One term with all its pairs.** -/
theorem termT_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {Pt : ℕ → ℤ → ℤ → Prop} (H : Chain C W u D f Pt) {qs : List Quest} (hqs : ∀ q ∈ qs, Quest.Half C W (X.group f) D f u q) {j : ℕ} {t : TermView}
    (ht : ((X.group f).term j).val = some t) {a₀ b₀ : ℤ} (hu : Hull qs t.box a₀ b₀) {w M : ℕ} (dp : Deep w M (5 * (C.I.own W u D).length + 2)) (hM : n ≤ M) {Q : List Item} (ne : Q ≠ []) (len : Q.length ≤ M)
    (own : ∀ x ∈ Q, (x.j = j ∧ x.t = t) ∧ ∃ q ∈ qs, ItOk (X.group f) C W u D f q x) (pw : Q.Pairwise fun x y => x.v.Before y.v) :
    List.Forall₂ (fun x r => Says C W D f (qOf x) x r) Q (termT (stationOf n C W K X u D f) w Q).val ∧
      (termT (stationOf n C W K X u D f) w Q).cost ≤ termPrice w ω κ cφ cρ (nFam (3 * (C.I.own W u D).length) Pt t.box a₀ b₀) (seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁) + sumL Q (itemPrice w ω κ) := by
  have hκ : 1 ≤ ω * κ := Nat.mul_pos hω A.size.2.2
  have names : C.fst (f - 1) ≤ a₀ ∧ a₀ ≤ b₀ ∧ b₀ ≤ C.i₁ := by
    obtain ⟨q, h1, h2, h3⟩ := hu.low
    obtain ⟨q', h1', h2', h3'⟩ := hu.high
    have := (hqs q h1).range.1; have := (hqs q' h1').range.1; have := hu.all q h1 h2
    omega
  have hR : sumL Q (itemPrice w ω κ) = bigP w ω * (ω * κ) * (4 * Q.length + ((Q.map Item.v).map fun v => v.runs.length).sum) := by
    unfold sumL itemPrice
    rw [List.sum_map_mul_left, List.sum_map_add, List.map_map]
    simp [Function.comp_def, mul_comm]
  obtain ⟨x, Q', rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨⟨xj, xt⟩, -⟩ := own x List.mem_cons_self
  have item : ∀ (First : ℕ → ℤ → ℤ → ℤ → Prop), (∀ r, RepOk C W (X.group f) D f r → ∀ ps (k : ℕ) p, r.high = some (j, ps) → ps[k]? = some (some p) → First k r.x r.z p) →
      ∀ v ∈ (x :: Q').map Item.v, v.Ok t.box (gAt C W f u) (gAt C W f D) a₀ b₀ First := fun First hF v hv => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    obtain ⟨⟨yj, yt⟩, q, hq, iy⟩ := own y hy
    rw [← yt]
    exact visit_ok A hf (hqs q hq) iy (hu.all q hq (yt ▸ iy.fin)) (by rw [yj]; exact hF)
  have self : ∀ y ∈ x :: Q', ItOk (X.group f) C W u D f (qOf y) y := fun y hy => by
    obtain ⟨-, q, hq, iy⟩ := own y hy
    obtain ⟨s1, s2, s3, s4⟩ := iy.same
    refine ⟨iy.term, by show y.t.box.End y.v.z; rw [s2]; exact iy.fin, ⟨rfl, rfl, rfl, rfl⟩, ?_, ⟨?_, le_rfl⟩, ?_, ?_⟩ <;> unfold qOf <;> dsimp only
    · rw [s3, s4]; exact iy.cut
    · rw [s1]; exact iy.runs.1
    · rw [s3]; exact iy.rl
    · rw [s4]; exact iy.ru
  have pw' := List.pairwise_map.2 pw
  have len' : ((x :: Q').map Item.v).length ≤ M := by rw [List.length_map]; exact len
  rw [hR]
  unfold termT
  simp only [val_bind, cost_bind, val_mapL, cost_mapL]
  rw [xj, xt]
  have ks : (stationOf n C W K X u D f).K = K ∧ (stationOf n C W K X u D f).f = f := ⟨rfl, rfl⟩
  rw [ks.1, ks.2]
  cases hb : t.body with
  | ord s =>
    obtain ⟨o1, o2⟩ := ordT_spec (ord_sit A hf hω H ht hb names dp hM) (item (fun _ _ _ _ => True) fun _ _ _ _ _ _ _ => trivial) pw' len'
    refine ⟨?_, price_sum (Nat.succ_le_succ (Nat.zero_le _)) hκ ?_⟩
    · refine (List.forall₂_iff_get.2 ?_)
      obtain ⟨l1, l2⟩ := List.forall₂_iff_get.1 (List.forall₂_map_left_iff.1 o1)
      refine ⟨l1, fun i h1 h2 => ord_says ((own _ (List.get_mem _ _)).1.2 ▸ hb) ⟨rfl, rfl⟩ ?_⟩
      rw [(own _ (List.get_mem _ ⟨i, h1⟩)).1.2]
      exact l2 i h1 h2
    · rw [List.length_map] at o2
      refine (Nat.add_le_add_left o2 _).trans ?_
      have : 6 ≤ (ω + 1) * 60 := by omega
      have := Nat.mul_le_mul_right (big w * pay (ω * κ) (1 + (x :: Q').length + (((x :: Q').map Item.v).map fun v => v.runs.length).sum + nFam (3 * (C.I.own W u D).length) Pt t.box a₀ b₀ + (seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁ + 1) + cφ * seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁) (cρ * seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁)) this
      rw [Nat.mul_assoc (ω + 1)] at this
      omega
  | high ls =>
    obtain ⟨d1, d2⟩ := desks_val K f j ls 0
    have lω := ((term_good A hf ht).high ls hb).2.2.1
    obtain ⟨o1, o2⟩ := highT_spec (First := fun k x z p => ∃ l, ls[k]? = some l ∧ (l.at_ W (C.slab C.I f) D).First (transAt W (C.slab C.I f) D) x z p) (high_sit A hf hω H ht hb names dp hM)
      (fun q x z p h => by obtain ⟨l, h1, h2⟩ := h; rw [List.getElem?_eq_getElem q.2] at h1; cases h1; exact h2)
      (item _ fun r hr ps k p h1 h2 => by
        obtain ⟨t', ls', k1, k2, -, k3, k4⟩ := hr.some_ j ps h1
        cases Option.some.inj (ht.symm.trans k1)
        rw [hb] at k2; cases k2
        have lt : k < ls.length := by rw [← k3]; exact (List.getElem?_eq_some_iff.1 h2).1
        exact ⟨ls[k], List.getElem?_eq_getElem lt, k4 k _ p (List.getElem?_eq_getElem lt) h2⟩) pw' len'
    simp only [Nat.zero_add] at d1
    simp only [val_bind, cost_bind]
    rw [d1, d2]
    refine ⟨?_, price_sum (Nat.succ_le_succ (Nat.zero_le _)) hκ ?_⟩
    · refine (List.forall₂_iff_get.2 ?_)
      obtain ⟨l1, l2⟩ := List.forall₂_iff_get.1 (List.forall₂_map_left_iff.1 o1)
      refine ⟨l1, fun i h1 h2 => high_says (self _ (List.get_mem _ _)) ((own _ (List.get_mem _ _)).1.2 ▸ hb) ?_⟩
      rw [(own _ (List.get_mem _ ⟨i, h1⟩)).1.2]
      exact l2 i h1 h2
    · rw [List.length_map] at o2
      have := Nat.mul_le_mul_right (60 * (big w * pay (ω * κ) (1 + (x :: Q').length + vruns ((x :: Q').map Item.v) + nFam (3 * (C.I.own W u D).length) Pt t.box a₀ b₀ + (seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁ + 1) + cφ * seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁) (cρ * seen W (C.slab C.I f) u D t.box.X₀ t.box.C₁))) (Nat.add_le_add_right lω 1)
      unfold vruns at o2 this
      omega

end

end RangeLIS.Short.Grp
