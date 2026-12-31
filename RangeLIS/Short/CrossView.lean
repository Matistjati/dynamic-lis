import RangeLIS.Short.CrossTerm
import RangeLIS.Short.LeafSide

/-!
# Short proof: the view of a crossing unit

**Paper:** `sec:sizes`: "A crossing unit belongs to the pairs `h₋ ≤ x < μ ≤ z ≤ h₊` of its node", "A crossing unit has `≲ 1 + S/g` terms and pivots".

`cross_view`: the clause `view` of `CrossClaims`; `cross_first`, `cross_fresh`, `cross_narrow`, `cross_size`: the other clauses without costs.  The terms never change in the life of the unit.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Curve (full feas_full Path)
open RangeLIS.Curve.Ind (Truth Place)
open Pass (Term Placed Tree)

variable {W : Truth} {r : Life} {E : Env} {B Lw : SMaker} {cells : Given → Steps (List Cell)} {h k ω₁ ω₂ K ω ωc K' : ℕ} {c : Cell}

/-- What the program for the rectangles has found. -/
structure CrossFound (cells : Given → Steps (List Cell)) (W : Truth) (r : Life) (ωc : ℕ) : Prop where
  ok : ∀ q ∈ (cells r.G).val, q.Ok W r ωc
  len : (cells r.G).val.length ≤ ωc
  part : ∀ x z, Crosses r.G.I r.G.mid x z → ∃! i : ℕ, ∃ q : Cell, (cells r.G).val[i]? = some q ∧ q.box.Site x ∧ q.box.End z
  points : ((cells r.G).val.map fun q => q.points).sum ≤ ωc * r.G.Z.length
  cost : (cells r.G).cost ≤ ωc * (1 + r.G.Z.length)

theorem termAt_box : (termAt B Lw W r k c).box = c.box := rfl

theorem CrossFound.many (F : CrossFound cells W r ωc) : ∀ c ∈ (cells r.G).val, ∀ ls, c.layers = some ls → ls.length ≤ ωc := fun c hc ls l => ((F.ok c hc).many ls l).2

/-- A term that an event has concerned. -/
theorem busy_iff (H : Station' W E h ω₁ ω₂ K B Lw r) (hc : c.Ok W r ωc) (hk : k ≤ r.cs.length) : (cellAt B Lw W r k c).busy = true ↔ 0 < seen W r.G.I (r.saved k) (r.date k) c.box.X₀ c.box.C₁ := by
  have hb := hc.inBox
  unfold CellSt.busy cellAt
  cases l : c.layers with
  | none =>
    simp only [decide_eq_true_eq]
    rw [chairAt_k, (child_dates H.ok.right (low_fits H.ok hb) k hk).1]
    rw [show ((lowG r.G c.box).I.own W (r.saved k) (r.date k)).length = seen W r.G.I (r.saved k) (r.date k) c.box.X₀ c.box.C₁ from seen_box hb.lo hb.hi _ _]
  | some ls =>
    have key : ∀ ps ∈ ls, (chairAt B W r (sndG r.G c.box ps) k).k = seen W r.G.I (r.saved k) (r.date k) c.box.X₀ c.box.C₁ := fun ps hp => by
      obtain ⟨p1, p2, p3, p4⟩ := hc.pivots ls l ps hp
      rw [chairAt_k, (child_dates H.ok.right (snd_fits H.ok hb p1 p2 p3 p4) k hk).1]
      exact seen_box hb.lo hb.hi _ _
    cases ls with
    | nil => exact absurd (hc.many [] l).1 (Nat.lt_irrefl 0)
    | cons ps ls =>
      have e : decide (0 < (chairAt B W r (sndG r.G c.box ps) k).k) = true ↔ _ := decide_eq_true_iff
      rw [key ps List.mem_cons_self] at e
      simpa only [List.map_cons, layerAt', key ps List.mem_cons_self] using e

open Classical in
/-- **The view is right after each command.** -/
theorem cross_view (H : Station' W E h ω₁ ω₂ K B Lw r) (F : CrossFound cells W r ωc) (hω : ω₁ + 3 ≤ ω) (hω₂ : ω₂ + 3 ≤ ω) (hω₃ : 2 * ωc + 3 ≤ ω) (hK : K + 3 ≤ K') (hk : k ≤ r.cs.length) :
    (stAt B Lw cells W r k).view.Good W r.G.I (r.saved k) (r.date k) ω (if r.fin k then ω else K') (if r.fin k then ω else K' * r.G.N.g) (if r.fin k then ω else K' * K' * r.G.N.g ^ 2) (r.fin k) (Crosses r.G.I r.G.mid) r.G.src r.G.i₀ := by
  have R := H.ok.right
  have len := F.len
  have at_ : ∀ {j τ}, ((stAt B Lw cells W r k).view.term j).val = some τ ↔ ∃ c, (cells r.G).val[j]? = some c ∧ τ = termAt B Lw W r k c := term_some R
  have mem : ∀ {j : ℕ} {c : Cell}, (cells r.G).val[j]? = some c → c.Ok W r ωc := fun e => F.ok _ (List.mem_of_getElem? e)
  have num : ∀ p, ((stAt B Lw cells W r k).named p).cost ≤ ω := fun p => by rw [(named_at p).2.1]; omega
  have allmem : ∀ j, j ∈ (stAt B Lw cells W r k).view.all.val ↔ ∃ c, (cells r.G).val[j]? = some c := fun j => by
    refine ((named_at fun _ => true).2.2 j).trans ⟨fun ⟨c, e, _⟩ => ⟨c, e⟩, fun ⟨c, e⟩ => ⟨c, e, rfl⟩⟩
  refine ⟨⟨(named_at _).1, (num _).trans (Nat.le_mul_of_pos_right _ (by omega))⟩, fun j => ⟨(term_cost j F.many).trans (by omega), ?_, fun τ e => ?_⟩, fun x z d => ?_, fun j τ e x z hx hz _ => ?_, ?_, fun z _ _ => ⟨num _, (named_at _).1, fun j => ?_⟩, fun x _ _ => ⟨num _, (named_at _).1, fun j => ?_⟩, ⟨?_, (named_at _).1, fun j => ?_⟩, ?_⟩
  · rw [allmem, term_at R]
    cases (cells r.G).val[j]? <;> simp
  · obtain ⟨c, a, rfl⟩ := at_.1 e
    exact cell_good H (mem a) hω hω₂ (by omega) hK hk
  · obtain ⟨i, ⟨q, e, q1, q2⟩, un⟩ := F.part x z d
    refine ⟨i, ⟨_, at_.2 ⟨q, e, rfl⟩, q1, q2⟩, fun j ⟨τ, e', t1, t2⟩ => ?_⟩
    obtain ⟨c, a', rfl⟩ := at_.1 e'
    exact un j ⟨c, a', t1, t2⟩
  · obtain ⟨c, a, rfl⟩ := at_.1 e
    obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6⟩ := (mem a).box
    have hx1 : c.box.X₀ ≤ x := hx.1
    have hx2 : x ≤ c.box.X₁ := hx.2
    have hz1 : c.box.C₀ ≤ z := hz.1
    have hz2 : z ≤ c.box.C₁ := hz.2
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · -- all rectangles hang at one node
    refine ⟨fun j => ⟨(((cells r.G).val[j.1]?).map Cell.box).getD ⟨0, 0, 0, 0⟩, r.G.I.d, r.G.I.e, 0⟩, ⟨fun j => ?_, fun _ => by show 0 < ω; omega, fun _ _ _ => Or.inl rfl, fun j => ?_⟩, fun j τ e => ?_⟩
    · obtain ⟨c, e⟩ := (allmem j.1).1 j.2
      obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6⟩ := (mem e).box
      simp only [e, Option.map_some, Option.getD_some]
      omega
    · refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_of_subtype ((stAt B Lw cells W r k).view.all.val.toFinset) fun j => List.mem_toFinset]
      refine (List.toFinset_card_le _).trans ?_
      refine le_trans ?_ (len.trans (by omega : ωc ≤ ω))
      rw [show (stAt B Lw cells W r k).view.all.val = _ from named_val _]
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_range, st_size]
    · obtain ⟨c, a, rfl⟩ := at_.1 e
      simp only [a, Option.map_some, Option.getD_some]
      rfl
  · refine ((named_at _).2.2 j).trans ⟨fun ⟨c, e, q⟩ => ⟨_, at_.2 ⟨c, e, rfl⟩, by have q' := of_decide_eq_true q; exact q'⟩, fun ⟨τ, e, q⟩ => ?_⟩
    obtain ⟨c, a, rfl⟩ := at_.1 e
    exact ⟨c, a, (decide_eq_true_iff (p := c.box.C₀ ≤ z ∧ z ≤ c.box.C₁)).2 q⟩
  · refine ((named_at _).2.2 j).trans ⟨fun ⟨c, e, q⟩ => ⟨_, at_.2 ⟨c, e, rfl⟩, by have q' := of_decide_eq_true q; exact q'⟩, fun ⟨τ, e, q⟩ => ?_⟩
    obtain ⟨c, a, rfl⟩ := at_.1 e
    exact ⟨c, a, (decide_eq_true_iff (p := c.box.X₀ ≤ x ∧ x ≤ c.box.X₁)).2 q⟩
  · exact (num _).trans (Nat.le_mul_of_pos_right _ (by omega))
  · refine ((named_at _).2.2 j).trans ⟨fun ⟨c, e, q⟩ => ⟨_, at_.2 ⟨c, e, rfl⟩, (busy_iff H (mem e) hk).1 q⟩, fun ⟨τ, e, q⟩ => ?_⟩
    obtain ⟨c, a, rfl⟩ := at_.1 e
    exact ⟨c, a, (busy_iff H (mem a) hk).2 q⟩
  · have no : ∀ i z, ¬ (legShape r.G.I r.G.src r.G.i₀).Feas i z := fun i z f => by
      unfold legShape at f
      rw [H.src] at f
      have := feas_full.1 f
      simp only [List.length_nil, Nat.cast_zero] at this
      omega
    refine idle_good no ?_ (by split_ifs <;> omega)
    refine Curve.Low.Near.more (k := 0) ⟨_, Curve.Path.refl ?_, fun p j f => absurd f (no p j)⟩ (Nat.zero_le _)
    exact fun s t j k _ _ f _ _ => absurd f (no _ _)

theorem cross_first (H : Station' W E h ω₁ ω₂ K B Lw r) (F : CrossFound cells W r ωc) {j : ℕ} {τ : TermView} (e : ((stAt B Lw cells W r 0).view.term j).val = some τ) : Fresh W r.G.I r.G.I.D₀ τ := by
  obtain ⟨c, a, rfl⟩ := (term_some H.ok.right).1 e
  have hc := F.ok _ (List.mem_of_getElem? a)
  exact ⟨hc.rows, hc.points.1⟩

theorem termAt_stays (k k' : ℕ) (c : Cell) : Stays (termAt B Lw W r k c) (termAt B Lw W r k' c) := by
  cases l : c.layers with
  | none => rw [termAt_low l, termAt_low l]; exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  | some ls =>
    rw [termAt_high l, termAt_high l]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    show List.map _ (List.map _ _) = List.map _ (List.map _ _)
    rw [List.map_map, List.map_map]; rfl

theorem cross_fresh (H : Station' W E h ω₁ ω₂ K B Lw r) {j : ℕ} {τ : TermView} (e : ((stAt B Lw cells W r (k + 1)).view.term j).val = some τ) : ∃ τ₀, ((stAt B Lw cells W r k).view.term j).val = some τ₀ ∧ Stays τ₀ τ := by
  obtain ⟨c, a, rfl⟩ := (term_some H.ok.right).1 e
  exact ⟨_, (term_some H.ok.right).2 ⟨c, a, rfl⟩, termAt_stays _ _ _⟩

theorem cross_narrow (H : Station' W E h ω₁ ω₂ K B Lw r) (F : CrossFound cells W r ωc) (hω : 1 ≤ ω) {j : ℕ} {τ : TermView} {ls : List LayerView} (e : ((stAt B Lw cells W r k).view.term j).val = some τ) (hl : τ.body = .high ls) :
    ∀ l ∈ ls, l.ps.size ≤ ω * r.G.N.S := by
  obtain ⟨c, a, rfl⟩ := (term_some H.ok.right).1 e
  have hc := F.ok _ (List.mem_of_getElem? a)
  cases l : c.layers with
  | none => rw [termAt_low l] at hl; cases hl
  | some ls' =>
    rw [termAt_high l] at hl; cases hl
    intro y hy
    obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hy
    have p1 := (hc.pivots ls' l ps hp).1
    have g1 := (unit_of H.ok H.size H.unit.1).g1
    show ps.toArray.size ≤ _
    rw [List.size_toArray]
    calc ps.length = 1 * ps.length := (Nat.one_mul _).symm
      _ ≤ 2 * r.G.N.g * ps.length := Nat.mul_le_mul_right _ (by omega)
      _ ≤ r.G.N.S := p1
      _ ≤ _ := Nat.le_mul_of_pos_left _ hω

/-- Sums over the names of the terms are sums over the rectangles. -/
theorem sum_names (R : r.Right W) (f : Option TermView → ℕ) : ((stAt B Lw cells W r k).view.all.val.map fun j => f ((stAt B Lw cells W r k).view.term j).val) = (cells r.G).val.map fun c => f (some (termAt B Lw W r k c)) := by
  have e : (stAt B Lw cells W r k).view.all.val = List.range (cells r.G).val.length := by
    rw [show (stAt B Lw cells W r k).view.all.val = _ from named_val _, st_size]
    refine List.filter_eq_self.2 fun j hj => ?_
    rw [st_get, List.getElem?_eq_getElem (List.mem_range.1 hj)]; rfl
  rw [e]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_map, List.getElem_range, term_at R, List.getElem?_eq_getElem (by simpa using h2)]
  rfl

/-- `W ≤ ω points/S` for a layer. -/
theorem count_le (S1 : 1 ≤ r.G.N.S) (hc : c.Ok W r ωc) : c.count ≤ 1 + ωc * (ωc * (c.points / r.G.N.S + 1)) := by
  unfold Cell.count
  cases l : c.layers with
  | none => exact Nat.le_add_right _ _
  | some ls =>
    refine Nat.add_le_add_left ?_ _
    obtain ⟨Λ, t0, -, t2⟩ := hc.thin ls l
    refine (List.sum_le_card_nsmul _ (ωc * (c.points / r.G.N.S + 1)) fun x hx => ?_).trans ?_
    · obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hx
      have h1 : ps.length * r.G.N.S ≤ ωc * c.points := (Nat.mul_le_mul_left _ t0).trans (t2 ps hp)
      have h2 : c.points ≤ r.G.N.S * (c.points / r.G.N.S + 1) := by have := Nat.div_add_mod c.points r.G.N.S; have := Nat.mod_lt c.points S1; rw [Nat.mul_add]; omega
      refine Nat.le_of_mul_le_mul_right (h1.trans ((Nat.mul_le_mul_left _ h2).trans (le_of_eq ?_))) S1
      ring
    · rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hc.many ls l).2

/-- **"A crossing unit has `≲ 1 + S/g` terms and pivots"**, in the form of the contract. -/
theorem cross_size (H : Station' W E h ω₁ ω₂ K B Lw r) (F : CrossFound cells W r ωc) (m : ℕ) (hm : r.G.Z.length ≤ m) :
    ((stAt B Lw cells W r k).view.all.val.map fun j => ((((stAt B Lw cells W r k).view.term j).val.map TermView.size).getD 0)).sum ≤ 4 * (ωc + 1) ^ 4 * (1 + m / r.G.N.S) := by
  have S1 := (unit_of H.ok H.size H.unit.1).S1
  rw [sum_names H.ok.right fun o => (o.map TermView.size).getD 0]
  have h1 : ((cells r.G).val.map fun c => ((some (termAt B Lw W r k c)).map TermView.size).getD 0).sum ≤ ((cells r.G).val.map fun _ => 1 + ωc * (ωc * (ωc * r.G.Z.length / r.G.N.S + 1))).sum := by
    refine List.sum_le_sum fun c hc => (count_le S1 (F.ok c hc)).trans ?_
    have : c.points ≤ ωc * r.G.Z.length := (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun q : Cell => q.points) hc)).trans F.points
    gcongr
  refine h1.trans ?_
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  have h2 : ωc * r.G.Z.length / r.G.N.S ≤ ωc * (m / r.G.N.S + 1) := by
    refine (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)).trans ?_
    refine Nat.div_le_of_le_mul ?_
    have h3 : m ≤ r.G.N.S * (m / r.G.N.S + 1) := by have := Nat.div_add_mod m r.G.N.S; have := Nat.mod_lt m S1; rw [Nat.mul_add]; omega
    calc ωc * m ≤ ωc * (r.G.N.S * (m / r.G.N.S + 1)) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  set q := m / r.G.N.S
  clear_value q
  calc _ ≤ ωc * (1 + ωc * (ωc * (ωc * (q + 1) + 1))) := by gcongr; exact F.len
    _ ≤ (ωc + 1) * ((ωc + 1) ^ 3 * (q + 1) + (ωc + 1) ^ 3 * (q + 1) + (ωc + 1) ^ 3 * (q + 1)) := by
        have e0 : 1 ≤ (ωc + 1) ^ 3 * (q + 1) := Nat.mul_pos (by positivity) (by omega)
        have e1 : ωc * (ωc * (ωc * (q + 1))) ≤ (ωc + 1) ^ 3 * (q + 1) := by
          calc _ = ωc ^ 3 * (q + 1) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 3)
        have e2 : ωc * ωc ≤ (ωc + 1) ^ 3 * (q + 1) := by
          calc ωc * ωc = ωc ^ 2 := by ring
            _ ≤ (ωc + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ ≤ (ωc + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
        refine Nat.mul_le_mul (by omega) ?_
        have e3 : 1 + ωc * (ωc * (ωc * (q + 1) + 1)) = 1 + ωc * (ωc * (ωc * (q + 1))) + ωc * ωc := by ring
        omega
    _ = 3 * (ωc + 1) ^ 4 * (1 + q) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end RangeLIS.Short
