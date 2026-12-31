import RangeLIS.Short.GroupIntLost

/-!
# Short proof: lem:group-intervals, one interval

* `BitOk`: an interval is right: both ends are solved, the runs are those of the hull, and at most `Q/4 + e·ηQ` layers are lost, where `e` counts the depths.
* `BitOk.quest`, `BitOk.block`: the question for the middle end and the box are those of the contract, but for a half of the layers.
* `BitOk.cut`: both parts are right.  `turnT_spec`: finished, or cut.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Box Turn cutLow cutHigh cutLowT cutHighT cutLowT_spec cutHighT_spec cutLow_splits cutHigh_splits splits_one)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass

/-- Two lists of the same length, place by place. -/
theorem countP_places {α β : Type} {p : α → Bool} {q : β → Bool} : ∀ {A : List α} {B : List β}, A.length = B.length → (∀ (k : ℕ) a b, A[k]? = some a → B[k]? = some b → p a = true → q b = true) → A.countP p ≤ B.countP q
  | [], B, _, _ => by simp
  | a :: A, [], h, _ => by simp at h
  | a :: A, b :: B, h, H => by
    have i := countP_places (A := A) (B := B) (by simpa using h) fun k a b h1 h2 => H (k + 1) a b (by simpa using h1) (by simpa using h2)
    have c := H 0 a b (by simp) (by simp)
    simp only [List.countP_cons]
    by_cases e : p a = true
    · rw [if_pos e, if_pos (c e)]; omega
    · rw [if_neg e]; omega

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- Solved pairs in order have their sites in order. -/
theorem x_mono (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {r r' : Rep} (h : RepOk C W (X.group f) D f r) (h' : RepOk C W (X.group f) D f r') (hi : r.i ≤ r'.i) (hz : r.z ≤ r'.z) : r.x ≤ r'.x := by
  have DD := A.dates.1.trans A.dates.2
  have o := gAt_ok A hf DD le_rfl
  exact lbest_mono o.1 o.2 h.name.1 hi h'.name.2 h.fin.1 hz h'.fin.2 ((site_iff A hf DD le_rfl h.name h.fin).1 h.site) ((site_iff A hf DD le_rfl h'.name h'.fin).1 h'.site)

/-- The site of a solved pair is in the slab. -/
theorem x_in (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {r : Rep} (h : RepOk C W (X.group f) D f r) : C.I.d ≤ r.x ∧ r.x ≤ C.I.e := by
  have DD := A.dates.1.trans A.dates.2
  have s := (site_iff A hf DD le_rfl h.name h.fin).1 h.site
  exact ⟨s.1.1, (site_le A hf DD le_rfl h.name h.fin s).trans h.fin.2⟩

/-- A present interval after `e` depths. -/
structure BitOk (C : Calc) (W : Truth) (G : GView) (D f u n e : ℕ) (S : Bit) : Prop where
  fst : RepOk C W G D f S.a ∧ S.a.i = S.i
  lst : RepOk C W G D f S.b ∧ S.b.i = S.i
  le : S.a.z ≤ S.b.z
  runs : Splits (fun x => C.F D (f - 1) S.i x - C.F u (f - 1) S.i x) S.b.x S.a.x S.runs
  lost : ∀ j t ls, (G.term j).val = some t → t.body = .high ls → (∃ z, S.a.z ≤ z ∧ z ≤ S.b.z ∧ t.box.End z) → lostN C W D f (some S.a) (some S.b) j t.box ls ≤ ls.length / 4 + e * (ls.length / L n ^ 3)

/-- `e` depths lose at most a quarter. -/
theorem half_lost {e l c : ℕ} (he : e ≤ L n + 2) (h : c ≤ l / 4 + e * (l / L n ^ 3)) : 2 * c ≤ l := by
  have s := Curve.Text.six_le n
  have a : l / L n ^ 3 * L n ^ 3 ≤ l := Nat.div_mul_le_self _ _
  set m := l / L n ^ 3
  have c3 : 4 * (L n + 2) ≤ L n ^ 3 := by
    have : 36 * L n ≤ L n ^ 3 := by rw [show L n ^ 3 = L n * L n * L n by ring]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul s s)
    omega
  have b1 : m * (4 * (L n + 2)) ≤ l := (Nat.mul_le_mul_left _ c3).trans a
  have b2 : e * m ≤ (L n + 2) * m := Nat.mul_le_mul_right _ he
  have b3 : m * (4 * (L n + 2)) = 4 * ((L n + 2) * m) := by ring
  omega

theorem BitOk.hull (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {e : ℕ} {S : Bit} (h : BitOk C W (X.group f) D f u n e S) : S.a.x ≤ S.b.x := x_mono A hf h.fst.1 h.lst.1 (by rw [h.fst.2, h.lst.2]) h.le

/-- The question for an end `m` of the interval. -/
theorem BitOk.quest {e : ℕ} (he : e ≤ L n + 2) {S : Bit} (h : BitOk C W (X.group f) D f u n e S) {m : ℤ} (hm : S.a.z ≤ m ∧ m ≤ S.b.z) : Quest.Half C W (X.group f) D f u ⟨S.i, m, m, some S.a, some S.b, S.runs⟩ := by
  have a := h.fst.1.name; rw [h.fst.2] at a
  refine ⟨⟨a, h.fst.1.fin.1.trans hm.1, le_rfl, hm.2.trans h.lst.1.fin.2⟩, fun r hr => ?_, fun r hr => ?_, h.runs, fun j t ls h1 h2 h3 => ?_⟩
  · cases Option.some.inj hr; exact ⟨h.fst.1, h.fst.2.le, hm.1⟩
  · cases Option.some.inj hr; exact ⟨h.lst.1, h.lst.2.ge, hm.2⟩
  · obtain ⟨z, z1, z2, hz⟩ := h3
    exact half_lost he (h.lost j t ls h1 h2 ⟨z, hm.1.trans z1, z2.trans hm.2, hz⟩)

/-- The box. -/
theorem BitOk.block (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {e : ℕ} (he : e ≤ L n + 2) {S : Bit} (h : BitOk C W (X.group f) D f u n e S) {q : Block} (hq : S.block = some q) :
    S.a.z + 1 < S.b.z ∧ q.B = ⟨S.i, S.i, S.a.z, S.b.z⟩ ∧ Block.Half C W (X.group f) D f u q := by
  unfold Bit.block at hq
  split_ifs at hq with lt
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hq
  refine ⟨lt, rfl, ⟨⟨h.fst.2, h.lst.2, le_rfl⟩, ⟨rfl, rfl, h.le⟩, ⟨h.fst.1, h.lst.1⟩, fun i x h1 h2 h3 h4 => ?_, fun j ps h1 ps' h2 => ?_⟩⟩
  · have h1 : S.i ≤ i := h1
    have h2 : i ≤ S.i := h2
    rw [le_antisymm h2 h1]
    exact constOf_some h.runs hc x h3 h4
  · have h1 : S.a.high = some (j, ps) := h1
    have h2 : S.b.high = some (j, ps') := h2
    obtain ⟨t, ls, t1, t2, t3, t4, -⟩ := h.fst.1.some_ j ps h1
    obtain ⟨t', ls', s1, s2, s3, s4, -⟩ := h.lst.1.some_ j ps' h2
    rw [t1] at s1; cases Option.some.inj s1
    rw [t2] at s2; cases s2
    have k := half_lost he (h.lost j t ls t1 t2 ⟨S.a.z, le_rfl, h.le, t3.2⟩)
    rw [t4]
    refine le_trans (Nat.mul_le_mul_left _ (countP_places (by simp [t4, s4]) fun k x y hx hy no => ?_)) k
    simp only [decide_eq_true_eq]
    rintro ⟨c1, c2⟩
    have c1 := c1 S.a rfl t3.1
    have c2 := c2 S.b rfl s3.1
    rw [if_pos t3.2.1] at c1
    rw [if_pos s3.2.2] at c2
    obtain ⟨_, p, e1, e2⟩ := c1
    obtain ⟨_, p', e1', e2'⟩ := c2
    rw [h1] at e1; cases e1
    rw [h2] at e1'; cases e1'
    have ky : y.2 = k := by
      rw [List.getElem?_zipIdx] at hy
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy; simp
    rw [ky] at e2 e2'
    have : (List.zip ps ps')[k]? = some (some p, some p') := by rw [List.getElem?_zip_eq_some]; exact ⟨e2, e2'⟩
    rw [this] at hx
    cases Option.some.inj hx
    simp at no

/-- **Both parts are right.** -/
theorem BitOk.cut (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {e : ℕ} {S : Bit} (h : BitOk C W (X.group f) D f u n e S) {m : ℤ} (hm : S.a.z ≤ m ∧ m ≤ S.b.z) {r : Rep} (r1 : r.i = S.i ∧ r.z = m) (r2 : RepOk C W (X.group f) D f r)
    (r3 : Told C W (X.group f) D f ⟨S.i, m, m, some S.a, some S.b, S.runs⟩ r) :
    BitOk C W (X.group f) D f u n (e + 1) ⟨S.i, S.a, r, cutLow r.x S.runs⟩ ∧ BitOk C W (X.group f) D f u n (e + 1) ⟨S.i, r, S.b, cutHigh r.x S.runs⟩ := by
  have u1 := x_mono A hf h.fst.1 r2 (by rw [h.fst.2, r1.1]) (by omega)
  have u2 := x_mono A hf r2 h.lst.1 (by rw [h.lst.2, r1.1]) (by omega)
  refine ⟨⟨h.fst, ⟨r2, r1.1⟩, by simp only; omega, cutLow_splits u2 h.runs, fun j t ls t1 t2 ⟨z, z1, z2, hz⟩ => ?_⟩, ⟨⟨r2, r1.1⟩, h.lst, by simp only; omega, ?_, fun j t ls t1 t2 ⟨z, z1, z2, hz⟩ => ?_⟩⟩
  · have a := (cut_lost A hf r2 r3 t1 t2 hz).1 z2
    have z2 : z ≤ r.z := z2
    have c := h.lost j t ls t1 t2 ⟨z, z1, by omega, hz⟩
    rw [Nat.succ_mul]; exact a.trans (by simp only at c ⊢; omega)
  · have := cutHigh_splits (q := r.x) h.runs
    rwa [max_eq_right u1] at this
  · have a := (cut_lost A hf r2 r3 t1 t2 hz).2 z1
    have z1 : r.z ≤ z := z1
    have c := h.lost j t ls t1 t2 ⟨z, by omega, z2, hz⟩
    rw [Nat.succ_mul]; exact a.trans (by simp only at c ⊢; omega)

/-- The change at a solved end. -/
theorem chgT_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {r : Rep} {i : ℤ} (h : RepOk C W (X.group f) D f r ∧ r.i = i) :
    (chgT (stationOf n C W K X u D f) i r.z r.v).val = C.F D f i r.z - C.F u f i r.z ∧ (chgT (stationOf n C W K X u D f) i r.z r.v).cost ≤ 16 * ω ^ 4 := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨o1, -, o3⟩ := oldT_spec A hf hω h.name h.fin
  have e : (chgT (stationOf n C W K X u D f) r.i r.z r.v).val = r.v - (oldT (stationOf n C W K X u D f) r.i r.z).val.1 := rfl
  have c : (chgT (stationOf n C W K X u D f) r.i r.z r.v).cost = (oldT (stationOf n C W K X u D f) r.i r.z).cost + 0 := rfl
  rw [e, c, o1, h.val, val_eq A hf A.dates.1 A.dates.2 h.name h.fin]
  exact ⟨rfl, o3⟩

/-- The answer for an interval, without its last end. -/
def BitRuns (C : Calc) (u D f : ℕ) (S : Bit) (B : List Piece) : Prop := Splits (fun z => C.F D f S.i z - C.F u f S.i z) (S.b.z - 1) S.a.z B

/-- What `turnT` has done. -/
def TurnOk (C : Calc) (W : Truth) (G : GView) (u D f : ℕ) (S : Bit) (T : Turn Bit (List Piece) Unit) : Prop :=
  (∃ B, T = .done B ∧ BitRuns C u D f S B ∧ B.length ≤ 1) ∨
  ∃ r, S.a.z + 1 < S.b.z ∧ (r.i = S.i ∧ r.z = (S.a.z + S.b.z) / 2) ∧ RepOk C W G D f r ∧ Told C W G D f ⟨S.i, (S.a.z + S.b.z) / 2, (S.a.z + S.b.z) / 2, some S.a, some S.b, S.runs⟩ r ∧
    T = .split ⟨S.i, S.a, r, cutLow r.x S.runs⟩ ⟨S.i, r, S.b, cutHigh r.x S.runs⟩ ()

/-- The answer `o` for the box `u`, and `m` for the question. -/
theorem turnT_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {e : ℕ} (he : e ≤ L n + 2) {S : Bit} (h : BitOk C W (X.group f) D f u n e S) {o : Option (Option ℤ)} {m : Option Rep}
    (ho : Opt (fun (q : Block) o => ∀ c ∈ o, ∀ i z, q.B.Has i z → C.F D f i z - C.F u f i z = c) S.block o)
    (hm : Opt (fun (q : Quest) x => (x.i = q.i ∧ x.z = q.z₁) ∧ RepOk C W (X.group f) D f x ∧ Told C W (X.group f) D f q x) (S.quest o) m) :
    TurnOk C W (X.group f) u D f S (turnT (stationOf n C W K X u D f) (S, o, m)).val ∧ (turnT (stationOf n C W K X u D f) (S, o, m)).cost ≤ 4 * S.runs.length + (16 * ω ^ 4 + 4) := by
  have le := h.le
  rcases hm with ⟨rfl, hq⟩ | ⟨q, r, hq, rfl, r1, r2, r3⟩
  · cases e2 : o.bind id with
    | some c =>
      obtain ⟨o', rfl, e3⟩ := Option.bind_eq_some_iff.1 e2
      have e3 : o' = some c := e3
      subst e3
      obtain ⟨h', -⟩ | ⟨q, y, hq, hy, right⟩ := ho
      · cases h'
      · cases Option.some.inj hy
        obtain ⟨lt, hB, -⟩ := h.block A hf he hq
        refine ⟨Or.inl ⟨[(S.a.z, S.b.z - 1, c)], rfl, splits_one (by omega) fun z h1 h2 => right c rfl S.i z ?_, le_rfl⟩, Nat.zero_le _⟩
        rw [hB]; exact ⟨⟨le_rfl, le_rfl⟩, h1, by show z ≤ S.b.z; omega⟩
    | none =>
      have sm : S.b.z ≤ S.a.z + 1 := by
        by_contra c
        unfold Bit.quest at hq
        rw [if_pos ⟨by omega, e2⟩] at hq; cases hq
      by_cases c : S.a.z = S.b.z
      · have v : turnT (stationOf n C W K X u D f) (S, o, none) = return .done [] := by simp only [turnT, e2, if_pos c]
        rw [v]
        exact ⟨Or.inl ⟨[], rfl, show S.b.z - 1 < S.a.z by omega, Nat.zero_le _⟩, Nat.zero_le _⟩
      · have v : turnT (stationOf n C W K X u D f) (S, o, none) = (do let d ← chgT (stationOf n C W K X u D f) S.i S.a.z S.a.v; return .done [(S.a.z, S.a.z, d)]) := by simp only [turnT, e2, if_neg c]
        obtain ⟨c1, c2⟩ := chgT_spec A hf hω h.fst
        rw [v]
        simp only [val_bind, cost_bind, val_pure, cost_pure, c1]
        refine ⟨Or.inl ⟨_, rfl, ?_, le_rfl⟩, by omega⟩
        unfold BitRuns
        rw [show S.b.z - 1 = S.a.z by omega]
        exact splits_one le_rfl fun i h1 h2 => by rw [le_antisymm h2 h1]
  · unfold Bit.quest at hq
    split_ifs at hq with c
    cases Option.some.inj hq
    obtain ⟨a1, a2⟩ := cutLowT_spec r.x S.runs
    obtain ⟨b1, b2⟩ := cutHighT_spec r.x S.runs
    simp only [turnT, val_bind, cost_bind, val_pure, cost_pure, a1, b1]
    exact ⟨Or.inr ⟨r, c.1, r1, r2, r3, rfl⟩, by omega⟩

end

end RangeLIS.Short.Grp
