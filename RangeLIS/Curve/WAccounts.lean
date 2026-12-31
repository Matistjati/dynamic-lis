import RangeLIS.Curve.WTouch
import RangeLIS.Curve.IStep

/-!
# D6: the accounts of one group, and the prices of its commands

**Paper:** `lem:setup`.  `work_part` belongs to `lem:setup`.

The accounts are the bounds themselves, with one number `a`: `born g = a (S + p)`, `fin g v = a (S + p(v))`, `spent g t = a S c` after `c` events.  `Dues.paid` is a bound for every **prefix**, so an early event may use what the setup has left; the true cost of the events alone has no bound `a S c`.

| text | here |
|---|---|
| "Every step": the terms, the logs and the group's own part are in the accounts | `paid_of` |
| R5, "In particular no pass over all cells is needed at an input adoption" | `expose_of`, with `touch_sum` |
| "Every cold installation belongs to the initial setup" | `expose_of`, the first family, with `births_sum` |
| O4, the price of a reattachment on its span | `opened_of`, with `births_sum` |
| (33) for one group from its terms | `work_part` |

No bound here multiplies `S` by a number of groups or layers: the children are inside of `Dues`, and only `levels ≤ K` comes in.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (bits)

variable {Φ : Step} {Ψ : Sense Φ} {N : Num} {K : ℕ} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Truth} {r : Script (Φ.make N A A')}

/-- Small, high and low: every account of every generation is due. -/
theorem Body.dues (h : Body Ψ N K Z Z' W r) : Dues Ψ N K Z Z' W r fun _ _ => True := by
  have s := h.small.1.2
  have hi := h.high.1.2
  have lo := h.low.1.2
  refine ⟨fun k D hk g hg b _ => ?_, fun g v hg b _ => ?_, fun k D hk t ht g hg C hC _ hf => ?_⟩
  rotate_left 2
  · by_cases hs : g.dom.Small
    · exact s.renew k D hk t ht g hg C hC hs hf
    · exact lo.renew k D hk t ht g hg C hC ⟨hs, hf⟩ hf
  all_goals
    by_cases hs : g.dom.Small <;> cases b
  · exact s.paid k D hk g hg _ hs
  · exact s.paid k D hk g hg _ hs
  · exact lo.paid k D hk g hg _ ⟨hs, rfl⟩
  · exact hi.paid k D hk g hg _ ⟨hs, rfl⟩
  · exact s.ended g v hg _ hs
  · exact s.ended g v hg _ hs
  · exact lo.ended g v hg _ ⟨hs, rfl⟩
  · exact hi.ended g v hg _ ⟨hs, rfl⟩

/-! ### Points and events of the group -/

/-- One record for each point at the birth. -/
theorem pop_card {B : ℕ} (hW : W.Ok B) (I : Place) (D : ℕ) : ((I.pop W D).image Prod.snd).card = (I.pop W D).card := by
  have h1 := (PaperText.Below.ptsAt_run (X := W.X) (n := W.n) hW.run hW.one I.g (le_refl D)).1
  exact Finset.card_image_of_injOn fun c hc c' hc' e => h1 c (Finset.mem_filter.1 hc).1 c' (Finset.mem_filter.1 hc').1 (Or.inr e)

/-- Every event of the group has a label of the group. -/
theorem own_label {I : Place} {G : History} {now D : ℕ} (h : Shows W I G now) (h1 : I.D₀ ≤ D) (h2 : D ≤ now) : ∀ s < I.loc W D, G.d < G.y (s + 1) ∧ G.y (s + 1) ≤ G.e := by
  intro s hs
  have hl := Place.loc_mono h1 h2 (W := W) (I := I)
  have hs' : s < (I.own W I.D₀ now).length := hs.trans_le hl
  rw [h.heights s hs', h.ends.1, h.ends.2]
  have := (List.mem_filter.1 (List.getElem_mem hs')).2
  rw [decide_eq_true_eq] at this
  unfold PaperText.Below.Ev.InBox at this
  omega

/-! ### The accounts -/

/-- **The accounts**: the bounds of D6 with the constant `a`. -/
noncomputable def accounts (S a : ℕ) (M : Meaning) : Accounts where
  born g := a * (S + held (M.recs g.birth) g.dom)
  fin g v := a * (S + held (M.recs v) g.dom)
  spent g t := a * S * M.G.count g.dom g.birth (M.G.last g t)

/-- **All steps of the group are in its accounts**, after every prefix of its life. -/
theorem paid_of {B : ℕ} (hW : W.Ok B) (h : Body Ψ N K Z Z' W r) (hd : NameDues Ψ N K Z Z' W r) (ho : Honest Ψ N K Z Z' W r) : Paid N (5 * K) W r (Ψ.m N Z Z' W r) (accounts N.S (5 * K) (Ψ.m N Z Z' W r)) := by
  have F := h.frame
  have U := h.dues
  have G := F.good
  refine ⟨⟨fun s g _ => le_rfl, fun g v _ => le_rfl⟩, ⟨5 * K * N.S, 0, 0, 0, ⟨le_rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, fun t g _ => ⟨fun _ => 0, fun _ => 0, 0, fun _ => 0, fun _ => le_rfl, by simp, Nat.le_add_right _ _⟩⟩, fun k D hk => ?_⟩
  refine (ho.work k D hk).trans ?_
  set M := Ψ.m N Z Z' W r
  set t := r.I.loc W D
  -- the generations at the birth hold all points
  have e0 : (r.I.pop W r.I.D₀).card + N.S ≤ ∑ g ∈ M.G.made t, (N.S + held (M.recs g.birth) g.dom) := by
    have h1 : (r.I.pop W r.I.D₀).card ≤ ((M.G.V 0).map fun g => held (M.recs 0) g.dom).sum := by
      rw [← pop_card hW r.I, ← F.start]
      refine records_seen G 0 _ fun y hy => ?_
      rw [F.start] at hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      have := (Finset.mem_filter.1 hc).2.2
      rw [F.shows.ends.1, F.shows.ends.2]
      exact this
    have ne : 1 ≤ (M.G.V 0).length := by
      have := (G.parts 0).length_eq
      rw [List.length_map] at this; omega
    have h2 : ((M.G.V 0).map fun g => N.S + held (M.recs g.birth) g.dom).sum = (M.G.V 0).length * N.S + ((M.G.V 0).map fun g => held (M.recs 0) g.dom).sum := by
      rw [sum_map_add' (fun _ => N.S), sum_map_const']
      congr 2
      exact List.map_congr_left fun g hg => by rw [G.born g hg]
    have h3 : N.S ≤ (M.G.V 0).length * N.S := Nat.le_mul_of_pos_left _ ne
    classical
    have h4 : ((M.G.V 0).map fun g => N.S + held (M.recs g.birth) g.dom).sum = ∑ g ∈ (M.G.V 0).toFinset, (N.S + held (M.recs g.birth) g.dom) := (List.sum_toFinset _ (G.nodup 0)).symm
    have h5 : ∑ g ∈ (M.G.V 0).toFinset, (N.S + held (M.recs g.birth) g.dom) ≤ ∑ g ∈ M.G.made t, (N.S + held (M.recs g.birth) g.dom) :=
      Finset.sum_le_sum_of_subset fun g hg => History.mem_made.2 ⟨0, Nat.zero_le _, List.mem_toFinset.1 hg⟩
    omega
  -- and every event is seen
  have e1 : t ≤ ∑ g ∈ M.G.made t, M.G.count g.dom g.birth (M.G.last g t) := count_ge G t (own_label F.shows hk.le.2.1 hk.le.2.2)
  have e2 : ∑ g ∈ M.G.made t, ((Ψ.bill N Z Z' W r).own k g + (Ψ.bill N Z Z' W r).names k g + ((Ψ.bill N Z Z' W r).paid k g true + (Ψ.bill N Z Z' W r).paid k g false)) ≤
      ∑ g ∈ M.G.made t, 4 * (K * (N.S + held (M.recs g.birth) g.dom) + K * N.S * M.G.count g.dom g.birth (M.G.last g t)) := Finset.sum_le_sum fun g hg => by
    have a1 : (Ψ.bill N Z Z' W r).own k g ≤ K * (N.S + held (M.recs g.birth) g.dom) + K * N.S * M.G.count g.dom g.birth (M.G.last g t) := F.own k D hk g hg
    have a0 : (Ψ.bill N Z Z' W r).names k g ≤ K * (N.S + held (M.recs g.birth) g.dom) + K * N.S * M.G.count g.dom g.birth (M.G.last g t) := hd.names k D hk g hg
    have a2 : (Ψ.bill N Z Z' W r).paid k g true ≤ K * (N.S + held (M.recs g.birth) g.dom) + K * N.S * M.G.count g.dom g.birth (M.G.last g t) := U.paid k D hk g hg true trivial
    have a3 : (Ψ.bill N Z Z' W r).paid k g false ≤ K * (N.S + held (M.recs g.birth) g.dom) + K * N.S * M.G.count g.dom g.birth (M.G.last g t) := U.paid k D hk g hg false trivial
    omega
  have e3 : ∑ g ∈ M.G.closed t, ((Ψ.bill N Z Z' W r).ended g true + (Ψ.bill N Z Z' W r).ended g false) ≤ ∑ g ∈ M.G.closed t, 5 * K * (N.S + held (M.recs (M.G.last g t)) g.dom) := Finset.sum_le_sum fun g hg => by
    have he := (G.closed_ends hg).1
    have a2 : (Ψ.bill N Z Z' W r).ended g true ≤ K * (N.S + held (M.recs (M.G.last g t)) g.dom) := U.ended g _ he true trivial
    have a3 : (Ψ.bill N Z Z' W r).ended g false ≤ K * (N.S + held (M.recs (M.G.last g t)) g.dom) := U.ended g _ he false trivial
    calc _ ≤ 2 * (K * (N.S + held (M.recs (M.G.last g t)) g.dom)) := by omega
      _ = 2 * K * (N.S + held (M.recs (M.G.last g t)) g.dom) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have e4 := Nat.mul_le_mul_left K e0
  have e5 := Nat.mul_le_mul_left (K * N.S) e1
  have e6 : ∑ g ∈ M.G.made t, ((accounts N.S (5 * K) M).born g + (accounts N.S (5 * K) M).spent g t) =
      ∑ g ∈ M.G.made t, 4 * (K * (N.S + held (M.recs g.birth) g.dom) + K * N.S * M.G.count g.dom g.birth (M.G.last g t)) +
        (K * ∑ g ∈ M.G.made t, (N.S + held (M.recs g.birth) g.dom) + K * N.S * ∑ g ∈ M.G.made t, M.G.count g.dom g.birth (M.G.last g t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by simp only [accounts]; ring
  rw [e6]
  exact Nat.add_le_add_right (Nat.add_le_add e2 (Nat.add_le_add e4 e5)) _ |>.trans' (by omega) |>.trans (Nat.add_le_add_left e3 _)

/-! ### The commands -/

/-- **A new family of real names**: each change goes only to the terms in which it begins or ends; the first family belongs to the birth. -/
theorem expose_of {B S κ₀ : ℕ} (hW : W.Ok B) (hr : r.Right (Ψ.of N Z Z') W S κ₀) (h : Body Ψ N K Z Z' W r) (hd : NameDues Ψ N K Z Z' W r) (ho : Honest Ψ N K Z Z' W r) (hK : 1 ≤ K) {k D : ℕ} {L : List Shift} (hk : r.cs[k]? = some (D, .expose L)) :
    r.price W.seed k ≤ 8 * K ^ 2 * (1 + (r.φ.n₁ + 1 - r.φ.n₀).toNat + unitsOf L) + if r.starts k = [] then 8 * K ^ 2 * ((r.I.pop W r.I.D₀).card + N.S) else 0 := by
  have F := h.frame
  obtain ⟨Qs, hQ, -, -⟩ := F.ruled
  refine (ho.expose k D L hk).trans ?_
  set M := Ψ.m N Z Z' W r
  have hL : M.G.levels ≤ K := F.levels
  have k2 : K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) K
  have t1 : ((M.G.V (r.I.loc W D)).map fun g => touch L g.dom).sum ≤ 2 * K * unitsOf L := (touch_sum F.good _ L).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hL))
  have t2 : 2 * K * (2 * K * unitsOf L) = 4 * K ^ 2 * unitsOf L := by ring
  generalize hx : (r.φ.n₁ + 1 - r.φ.n₀).toNat = x
  have t3 : K * (1 + x + unitsOf L) ≤ K ^ 2 * (1 + x + unitsOf L) := Nat.mul_le_mul_right _ k2
  have t4 : 4 * K ^ 2 * unitsOf L ≤ 4 * K ^ 2 * (1 + x + unitsOf L) := Nat.mul_le_mul_left _ (by omega)
  have t5 : 8 * K ^ 2 * (1 + x + unitsOf L) = 4 * K ^ 2 * (1 + x + unitsOf L) + K ^ 2 * (1 + x + unitsOf L) + 3 * (K ^ 2 * (1 + x + unitsOf L)) := by ring
  by_cases h0 : r.starts k = []
  · rw [if_pos h0, if_pos h0]
    have hD : D = r.I.D₀ := by
      rcases (hr.exposed k D L hk).2 with ⟨-, -, h1⟩ | ⟨π, h1, -⟩
      · exact h1
      · rw [h0] at h1; cases h1
    have s1 : ((M.G.V (r.I.loc W D)).map ((Ψ.bill N Z Z' W r).fed k)).sum ≤
        ((M.G.V (r.I.loc W D)).map fun g => 2 * K * touch L g.dom + 2 * K * (N.S + held (M.recs g.birth) g.dom)).sum := sum_map_le_sum_map fun g hg => by
      have a1 : (Ψ.bill N Z Z' W r).fed k g ≤ K * touch L g.dom + K * (N.S + held (M.recs g.birth) g.dom) := (hd.exposed k D L hk g hg).trans_eq (by rw [if_pos h0])
      calc _ ≤ 2 * (K * touch L g.dom + K * (N.S + held (M.recs g.birth) g.dom)) := by omega
        _ = _ := by ring
    rw [sum_map_add' (fun g : Gen => 2 * K * touch L g.dom), sum_map_mul', sum_map_mul'] at s1
    have s2 : ((M.G.V (r.I.loc W D)).map fun g => N.S + held (M.recs g.birth) g.dom).sum ≤ N.S + 3 * (M.G.levels * (M.recs (r.I.loc W D)).card) := births_sum F.good hQ (r.I.loc W D)
    have s3 : (M.recs (r.I.loc W D)).card = (r.I.pop W r.I.D₀).card := by rw [hD, Place.loc_birth, F.start, pop_card hW]
    rw [s3] at s2
    generalize (r.I.pop W r.I.D₀).card = m at *
    have s4 : N.S + 3 * (M.G.levels * m) ≤ 3 * K * (m + N.S) := by
      have b1 : M.G.levels * m ≤ K * m := Nat.mul_le_mul_right _ hL
      have b2 : N.S ≤ K * N.S := Nat.le_mul_of_pos_left _ hK
      calc _ ≤ 3 * (K * N.S) + 3 * (K * m) := by omega
        _ = _ := by ring
    have s5 := Nat.mul_le_mul_left (2 * K) (s2.trans s4)
    have s6 : 2 * K * (3 * K * (m + N.S)) = 6 * (K ^ 2 * (m + N.S)) := by ring
    have s7 : K * (m + N.S) ≤ K ^ 2 * (m + N.S) := Nat.mul_le_mul_right _ k2
    have s8 : 8 * K ^ 2 * (m + N.S) = 8 * (K ^ 2 * (m + N.S)) := by ring
    have s9 := Nat.mul_le_mul_left (2 * K) t1
    omega
  · rw [if_neg h0, if_neg h0]
    have s1 : ((M.G.V (r.I.loc W D)).map ((Ψ.bill N Z Z' W r).fed k)).sum ≤ ((M.G.V (r.I.loc W D)).map fun g => 2 * K * touch L g.dom).sum := sum_map_le_sum_map fun g hg => by
      have a1 : (Ψ.bill N Z Z' W r).fed k g ≤ K * touch L g.dom := (hd.exposed k D L hk g hg).trans_eq (by rw [if_neg h0]; rfl)
      calc _ ≤ 2 * (K * touch L g.dom) := by omega
        _ = _ := by ring
    rw [sum_map_mul'] at s1
    have s9 := Nat.mul_le_mul_left (2 * K) t1
    omega

/-- **A new artificial family**: `≲ 1 + p / S` for each term. -/
theorem opened_of (h : Body Ψ N K Z Z' W r) (hd : NameDues Ψ N K Z Z' W r) (ho : Honest Ψ N K Z Z' W r) (hK : 1 ≤ K) {k D : ℕ} {C : (Φ.make N A A').Cap} {V : Low.Versions Low.Ver} (hk : r.cs[k]? = some (D, .open_ C V)) :
    r.price W.seed k * N.S ≤ 9 * K ^ 2 * (N.S + ((Ψ.m N Z Z' W r).recs (r.I.loc W D)).card) := by
  have F := h.frame
  obtain ⟨Qs, hQ, -, -⟩ := F.ruled
  refine (Nat.mul_le_mul_right _ (ho.opened k D C V hk)).trans ?_
  set M := Ψ.m N Z Z' W r
  have s1 : ((M.G.V (r.I.loc W D)).map fun g => N.S * ((Ψ.bill N Z Z' W r).fed k g + K)).sum ≤ ((M.G.V (r.I.loc W D)).map fun g => 3 * K * (N.S + held (M.recs g.birth) g.dom)).sum := sum_map_le_sum_map fun g hg => by
    have a1 : (Ψ.bill N Z Z' W r).fed k g * N.S ≤ K * (N.S + held (M.recs g.birth) g.dom) := hd.opened k D C V hk g hg
    have a3 : K * N.S ≤ K * (N.S + held (M.recs g.birth) g.dom) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    calc _ = (Ψ.bill N Z Z' W r).fed k g * N.S + K * N.S := by ring
      _ ≤ 3 * (K * (N.S + held (M.recs g.birth) g.dom)) := by omega
      _ = _ := by ring
  rw [sum_map_mul', sum_map_mul'] at s1
  have s2 : ((M.G.V (r.I.loc W D)).map fun g => N.S + held (M.recs g.birth) g.dom).sum ≤ N.S + 3 * (M.G.levels * (M.recs (r.I.loc W D)).card) := births_sum F.good hQ (r.I.loc W D)
  have hL : M.G.levels ≤ K := F.levels
  generalize (M.recs (r.I.loc W D)).card = m at *
  have s4 : N.S + 3 * (M.G.levels * m) ≤ 3 * K * (N.S + m) := by
    have b1 : M.G.levels * m ≤ K * m := Nat.mul_le_mul_right _ hL
    have b2 : N.S ≤ K * N.S := Nat.le_mul_of_pos_left _ hK
    calc _ ≤ 3 * (K * N.S) + 3 * (K * m) := by omega
      _ = _ := by ring
  calc _ = N.S * ((M.G.V (r.I.loc W D)).map fun g => (Ψ.bill N Z Z' W r).fed k g + K).sum := Nat.mul_comm _ _
    _ ≤ 3 * K * (3 * K * (N.S + m)) := s1.trans (Nat.mul_le_mul_left _ (s2.trans s4))
    _ = _ := by ring

/-! ### The part -/

theorem Paid.mono {S : Num} {a a' : ℕ} {X : Maker} {q : Script X} {M : Meaning} {c : Accounts} (h : Paid S a W q M c) (ha : a ≤ a') : Paid S a' W q M c := by
  obtain ⟨δ, ρ, U, m, ⟨h1, h2, h3, h4⟩, hi⟩ := h.inner
  have e := Nat.mul_le_mul_right S.S ha
  exact ⟨⟨fun s g hg => (h.prices.born s g hg).trans (Nat.mul_le_mul_right _ ha), fun g v hg => (h.prices.fin g v hg).trans (Nat.mul_le_mul_right _ ha)⟩, ⟨δ, ρ, U, m, ⟨h1.trans e, h2.trans e, h3.trans e, h4.trans ha⟩, hi⟩, h.work⟩

/-- **D6, (33) for one group**: from its terms and the honest bill. -/
theorem work_part (B : ℕ) (Φ : Step) (Ψ : Sense Φ) : WorkPart B Φ Ψ := by
  refine ⟨4, fun p st κ₀ K K' A A' Z Z' W r hB hs h => ?_⟩
  obtain ⟨hb, hd, ho⟩ := h
  have hn : 1 ≤ bits p.n := Nat.clog_pos (by norm_num) (by unfold PaperText.Below.NN; omega)
  have h2 : 16 ≤ (2 * bits p.n) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 4
  have hK : 1 ≤ K := (show 1 ≤ 16 by norm_num).trans (h2.trans (hB.read.1.trans hB.read.2))
  have k1 : K ≤ K ^ 4 := Nat.le_self_pow (by norm_num) K
  have k2 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  have up : 16 * K ^ 4 ≤ K' := (Nat.mul_le_mul_right _ h2).trans hB.up
  refine ⟨⟨_, (paid_of hs.truth.1 hb hd ho).mono (by omega)⟩, fun k D L hk => ?_, fun k D C V hk => (opened_of hb hd ho hK hk).trans (Nat.mul_le_mul_right _ (by omega))⟩
  refine (expose_of hs.truth.1 hs.right hb hd ho hK hk).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) ?_)
  split_ifs
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact le_rfl

end RangeLIS.Curve.Ind
