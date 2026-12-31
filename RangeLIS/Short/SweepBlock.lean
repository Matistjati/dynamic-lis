import RangeLIS.Short.SweepItem

/-!
# Short proof: a group as the sweep sees it

**Paper:** `lem:sweep`, *Line 1*, and `ψ`: "the number of terms and pivots in all `t` groups, with repetitions".

`block_good`: from the view of a group with direct reads, `blockT` makes the items in `≲ 1 + ψ_f` time, where `ψ_f` is the number of terms and pivots of the group; at most `ω³` items have a height as an end or as a site; offers and attainment are those of `SweepItem.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (TermOps Ver Block)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (Price lg)
open Pass (Term Placed Tree)

variable {b : ℕ} {W : Truth} {I : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {V : GView} {src : List PaperText.Below.Pt} {i₀ : ℤ}

/-- The number of terms and pivots of a group. -/
def GView.psi (V : GView) : ℕ := (V.all.val.map fun j => (((V.term j).val.map TermView.count).getD 0)).sum

theorem count_pos (τ : TermView) : 1 ≤ τ.count := by unfold TermView.count; split <;> omega

/-- The rectangle of an item. -/
theorem item_box {τ : TermView} {d q : ℕ} {O : TermOps Ver} (h : (τ.items d)[q]? = some O) : (O.x₀ = τ.box.X₀ ∧ O.x₁ = τ.box.X₁) ∧ O.z₀ = τ.box.C₀ ∧ O.z₁ = τ.box.C₁ := by
  have h := List.mem_of_getElem? h
  unfold TermView.items at h
  split at h
  · rw [List.mem_singleton] at h; subst h; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
    unfold LayerView.ops; split_ifs <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Different terms have different corners, and `2 L` digits are enough. -/
theorem view_corners (hI : I.Ok W) (h : V.Good W I u D ω κ cφ cρ fin (Pairs I) src i₀) : Corners W.n (2 * L W.n) V := by
  obtain ⟨-, r2, r3⟩ := place_range hI
  have box : ∀ j τ, (V.term j).val = some τ → (0 ≤ τ.box.X₀ ∧ τ.box.X₀ ≤ W.n) ∧ (0 ≤ τ.box.C₀ ∧ τ.box.C₀ ≤ W.n) ∧ (τ.box.Site τ.box.X₀ ∧ τ.box.End τ.box.C₀) ∧ Pairs I τ.box.X₀ τ.box.C₀ := fun j τ e => by
    have g := (h.term j).2.2 τ e
    obtain ⟨⟨x0, x, x1, c0, c1⟩, c⟩ := g.box
    have k := g.kind
    have o : τ.box.X₀ ≤ τ.box.C₀ := by split_ifs at k <;> omega
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨⟨le_rfl, x⟩, le_rfl, c⟩, by omega, o, by omega⟩
  constructor
  · intro j τ e
    obtain ⟨a, c, -⟩ := box j τ e
    have p := Text.lt_L W.n
    have : corner W.n τ.box < (W.n + 1) * (W.n + 1) := by
      unfold corner
      have := Nat.mul_le_mul_right (W.n + 1) (show τ.box.X₀.toNat ≤ W.n by omega)
      have : τ.box.C₀.toNat ≤ W.n := by omega
      nlinarith
    calc _ < _ := this
      _ ≤ 2 ^ L W.n * 2 ^ L W.n := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by rw [← pow_add]; ring_nf
  · intro j j' τ τ' e e' hc
    obtain ⟨a, c, s, p⟩ := box j τ e
    obtain ⟨a', c', s', -⟩ := box j' τ' e'
    unfold corner at hc
    have m1 : (τ.box.X₀.toNat * (W.n + 1) + τ.box.C₀.toNat) % (W.n + 1) = τ.box.C₀.toNat := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    have m2 : (τ'.box.X₀.toNat * (W.n + 1) + τ'.box.C₀.toNat) % (W.n + 1) = τ'.box.C₀.toNat := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    have e1 : τ.box.C₀.toNat = τ'.box.C₀.toNat := by rw [← m1, ← m2, hc]
    have e2 : τ.box.X₀.toNat = τ'.box.X₀.toNat := by
      rw [e1] at hc
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos W.n) (Nat.add_right_cancel hc)
    have e1 : τ.box.C₀ = τ'.box.C₀ := by omega
    have e2 : τ.box.X₀ = τ'.box.X₀ := by omega
    obtain ⟨x, -, un⟩ := h.part _ _ p
    exact (un j ⟨τ, e, s⟩).trans (un j' ⟨τ', e', by rw [e1, e2]; exact s'⟩).symm

/-! ### The words of the library for all items -/

section
variable (W : Truth) (I : Place) (u : ℕ) (V : GView) (s : ℕ → ℕ)

/-- The item `k` is the number `q` of the term `j`. -/
def IsItem (k j : ℕ) (τ : TermView) (q : ℕ) : Prop := j ∈ V.all.val ∧ (V.term j).val = some τ ∧ q < (τ.items (lg W.n)).length ∧ k = s j + q

def blockI (k : ℕ) (v : Ver) (w : ℤ → ℤ) : Prop := ∀ j τ q, IsItem W V s k j τ q → τ.itemI W I u (lg W.n) q v w
def blockCand (k : ℕ) (x z a : ℤ) : Prop := ∃ j τ q, IsItem W V s k j τ q ∧ τ.itemCand W I u (lg W.n) q x z a
open Classical in
noncomputable def blockR (k : ℕ) : ℕ := if h : ∃ p : ℕ × TermView × ℕ, IsItem W V s k p.1 p.2.1 p.2.2 then h.choose.2.1.itemR h.choose.2.2 else 0
end

variable {A : Items} {s : ℕ → ℕ} {k j j' q q' : ℕ} {τ τ' : TermView}

theorem IsItem.one (h : Numbered W.n (2 * L W.n) (lg W.n) V V.all.val A s) (a : IsItem W V s k j τ q) (a' : IsItem W V s k j' τ' q') : j = j' ∧ τ = τ' ∧ q = q' := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := a'
  obtain rfl := h.one j a1 j' b1 τ τ' a2 b2 q a3 q' b3 (by omega)
  exact ⟨rfl, Option.some.inj (a2.symm.trans b2), by omega⟩

theorem blockI_iff (h : Numbered W.n (2 * L W.n) (lg W.n) V V.all.val A s) (a : IsItem W V s k j τ q) {v : Ver} {w : ℤ → ℤ} : blockI W I u V s k v w ↔ τ.itemI W I u (lg W.n) q v w :=
  ⟨fun g => g j τ q a, fun g j' τ' q' a' => by obtain ⟨rfl, rfl, rfl⟩ := a.one h a'; exact g⟩

theorem blockCand_iff (h : Numbered W.n (2 * L W.n) (lg W.n) V V.all.val A s) (a : IsItem W V s k j τ q) {x z c : ℤ} : blockCand W I u V s k x z c ↔ τ.itemCand W I u (lg W.n) q x z c :=
  ⟨fun ⟨j', τ', q', a', g⟩ => by obtain ⟨rfl, rfl, rfl⟩ := a.one h a'; exact g, fun g => ⟨j, τ, q, a, g⟩⟩

theorem blockR_eq (h : Numbered W.n (2 * L W.n) (lg W.n) V V.all.val A s) (a : IsItem W V s k j τ q) : blockR W V s k = τ.itemR q := by
  have e : ∃ p : ℕ × TermView × ℕ, IsItem W V s k p.1 p.2.1 p.2.2 := ⟨(j, τ, q), a⟩
  unfold blockR; rw [dif_pos e]
  obtain ⟨-, h2, h3⟩ := a.one h e.choose_spec
  rw [← h2, ← h3]

theorem sum_sizes : ∀ ls : List LayerView, ∑ q ∈ Finset.range ls.length, (((ls[q]?).map fun l => l.ps.size).getD 0) = (ls.map fun l => l.ps.size).sum
  | [] => rfl
  | l :: ls => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← sum_sizes ls]
    simp [add_comm]

/-- The items of one term cost at most `1 + ω` for each of its terms and pivots. -/
theorem item_weight (h : τ.Good W I u D ω κ cφ cρ fin) (hω : 1 ≤ ω) : (∑ q ∈ Finset.range (τ.items (lg W.n)).length, (τ.itemR q + 1)) ≤ (1 + ω) * τ.count ∧ (τ.items (lg W.n)).length ≤ ω := by
  have c := count_pos τ
  unfold TermView.items TermView.itemR
  cases e : τ.body with
  | ord s => simp only [List.length_singleton, Finset.sum_range_one, zero_add]; exact ⟨by nlinarith, hω⟩
  | high ls =>
    have l := (h.high ls e).2.2.1
    simp only [List.length_map]
    refine ⟨?_, l⟩
    have : ∑ q ∈ Finset.range ls.length, (((ls[q]?).map fun l => l.ps.size).getD 0) = (ls.map fun l => l.ps.size).sum := by
      exact sum_sizes ls
    rw [Finset.sum_add_distrib, this]
    have e2 : τ.count = 1 + (ls.map fun l => l.ps.size).sum := by unfold TermView.count; rw [e]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [e2]; nlinarith

open Classical in
/-- Sums over all items. -/
theorem sum_items (h : Numbered W.n (2 * L W.n) (lg W.n) V V.all.val A s) (hV : V.Good W I u D ω κ cφ cρ fin (Pairs I) src i₀) (f : ℕ → ℕ) (c : ℕ) (hf : ∀ j ∈ V.all.val, ∀ τ, (V.term j).val = some τ → ∑ q ∈ Finset.range (τ.items (lg W.n)).length, f (s j + q) ≤ c * τ.count) :
    ∑ k ∈ Finset.range A.arr.size, f k ≤ c * V.psi := by
  set len : ℕ → ℕ := fun j => (((V.term j).val.map fun τ => (τ.items (lg W.n)).length).getD 0) with elen
  have lv : ∀ j τ, (V.term j).val = some τ → len j = (τ.items (lg W.n)).length := fun j τ e => by rw [elen]; simp only [e, Option.map_some, Option.getD_some]
  have tm : ∀ j ∈ V.all.val, ∃ τ, (V.term j).val = some τ := fun j hj => Option.ne_none_iff_exists'.1 ((hV.term j).2.1.1 hj)
  have bij : ∑ k ∈ Finset.range A.arr.size, f k = ∑ p ∈ V.all.val.toFinset.sigma fun j => Finset.range (len j), f (s p.1 + p.2) := by
    refine (Finset.sum_bij (fun p _ => s p.1 + p.2) (fun p hp => ?_) (fun p hp p' hp' e => ?_) (fun k hk => ?_) fun _ _ => rfl).symm
    · rw [Finset.mem_sigma, List.mem_toFinset, Finset.mem_range] at hp
      obtain ⟨τ, e⟩ := tm p.1 hp.1
      have := h.item p.1 hp.1 τ e p.2 (by rw [← lv _ _ e]; exact hp.2)
      rw [Finset.mem_range]; by_contra hc
      rw [Array.getElem?_eq_none (by omega)] at this; exact absurd this (by simp)
    · rw [Finset.mem_sigma, List.mem_toFinset, Finset.mem_range] at hp hp'
      obtain ⟨τ, e1⟩ := tm p.1 hp.1
      obtain ⟨τ', e2⟩ := tm p'.1 hp'.1
      have := h.one p.1 hp.1 p'.1 hp'.1 τ τ' e1 e2 p.2 (by rw [← lv _ _ e1]; exact hp.2) p'.2 (by rw [← lv _ _ e2]; exact hp'.2) e
      obtain ⟨x, y⟩ := p; obtain ⟨x', y'⟩ := p'
      dsimp only at this e; subst this
      rw [Nat.add_left_cancel e]
    · obtain ⟨j, hj, τ, e, q, hq, r⟩ := h.onto k (Finset.mem_range.1 hk)
      exact ⟨⟨j, q⟩, by rw [Finset.mem_sigma, List.mem_toFinset, Finset.mem_range, lv _ _ e]; exact ⟨hj, hq⟩, r.symm⟩
  rw [bij, Finset.sum_sigma]
  unfold GView.psi
  rw [← List.sum_toFinset _ hV.all.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [List.mem_toFinset] at hj
  obtain ⟨τ, e⟩ := tm j hj
  rw [lv _ _ e, e]; exact hf j hj τ e

end RangeLIS.Short
