import RangeLIS.Curve.PCellGood
import RangeLIS.Curve.OScript

/-!
# D4, one high cell: the life of a group, command by command

**Paper:** `lem:high-step`.

`Kid.Is` says that the state of a group is that of a right script.  Here: what an event, an adoption and a date without an event make of the reference construction, and what it has cost (`Script.spent`).

| text | here |
|---|---|
| D6, "update physical children before their parent" | `Kid.Is.event` |
| D4, "then expose its new family" | `Kid.Is.expose` |
| the first family belongs to the birth | `Kid.born` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (Ev)

variable {A : Maker} {Y : Spec A} {W : Truth} {S κ₀ : ℕ} {r : Script A} {q : Lent}

namespace Script

/-- The cost after one more command: an adoption is not in it. -/
theorem snoc_spent {c : ℕ × Cmd A.Cap} {now : ℕ} {sd : Seed} : (r.snoc q c now).spent sd = r.spent sd + if c.2.change = true ∧ r.starts r.cs.length ≠ [] then 0 else (A.act q (r.play sd r.cs.length) c.1 c.2).cost := by
  classical
  unfold spent
  have h : ∀ m < r.cs.length, ((r.snoc q c now).starts m = [] ∧ ∃ d ∈ (r.snoc q c now).cs[m]?, d.2.change = true) ↔ (r.starts m = [] ∧ ∃ d ∈ r.cs[m]?, d.2.change = true) := fun m hm => by
    rw [snoc_starts hm.le, snoc_get hm]
  rw [snoc_len, snoc_work, Finset.range_add_one, Finset.filter_insert, snoc_last, snoc_starts le_rfl]
  have e : ∑ m ∈ (Finset.range r.cs.length).filter (fun m => (r.snoc q c now).starts m = [] ∧ ∃ d ∈ (r.snoc q c now).cs[m]?, d.2.change = true), (r.snoc q c now).price sd m =
      ∑ m ∈ (Finset.range r.cs.length).filter (fun m => r.starts m = [] ∧ ∃ d ∈ r.cs[m]?, d.2.change = true), r.price sd m := by
    rw [Finset.filter_congr fun m hm => h m (Finset.mem_range.1 hm)]
    exact Finset.sum_congr rfl fun m hm => snoc_price (Finset.mem_range.1 (Finset.mem_filter.1 hm).1)
  have hp : (r.starts r.cs.length = [] ∧ ∃ d ∈ some c, d.2.change = true) ↔ r.starts r.cs.length = [] ∧ c.2.change = true := by simp
  by_cases a : c.2.change = true
  · by_cases b : r.starts r.cs.length = []
    · have n : ¬ (c.2.change = true ∧ r.starts r.cs.length ≠ []) := fun x => x.2 b
      rw [if_neg n, if_pos (hp.2 ⟨b, a⟩), Finset.sum_insert (by simp), e, snoc_price_last, if_pos a]; omega
    · have n : ¬ (r.starts r.cs.length = [] ∧ ∃ d ∈ some c, d.2.change = true) := fun x => b x.1
      rw [if_pos (⟨a, b⟩ : c.2.change = true ∧ r.starts r.cs.length ≠ []), if_neg n, e, if_pos a]; omega
  · have n : ¬ (r.starts r.cs.length = [] ∧ ∃ d ∈ some c, d.2.change = true) := fun x => a (hp.1 x).2
    have n' : ¬ (c.2.change = true ∧ r.starts r.cs.length ≠ []) := fun x => a x.1
    rw [if_neg n', if_neg n, e, if_neg a]; omega

theorem later_spent (t : ℕ) {sd : Seed} : ({ r with now := t } : Script A).spent sd = r.spent sd := by
  unfold spent price
  rw [later_work]
  simp only [later_play]; rfl

/-- **A right script with one more command**, an event or a new family of real names. -/
theorem Right.snoc (R : r.Right Y W S κ₀) {c : ℕ × Cmd A.Cap} {now' : ℕ} (hc : c.1 = now' ∧ r.now ≤ now' ∧ now' ≤ W.es.length) (ho : ∀ π ∈ r.starts r.cs.length, π < now')
    (he : (c.2.event?.map fun v => (now', v)).toList = (r.I.dated W r.I.D₀ now').drop (r.I.dated W r.I.D₀ r.now).length) (hpre : r.I.dated W r.I.D₀ r.now <+: r.I.dated W r.I.D₀ now')
    (hq : ∀ π ∈ r.starts r.cs.length ++ (if c.2.change then [now'] else []), q.Right r.φ W r.I κ₀ π) (hf : c.2.change = true → r.φ.Ok r.I W.n S now')
    (hx : ∀ L, c.2 = .expose L → r.φ.real = true ∧ ((r.starts r.cs.length = [] ∧ L = [] ∧ now' = r.I.D₀) ∨ ∃ π, (r.starts r.cs.length).getLast? = some π ∧ ∀ i x, (r.φ.shape r.I.e).Feas i x → r.φ.f now' i x = r.φ.f π i x + nameLine L i x))
    (hV : ∀ C V, c.2 ≠ .open_ C V) : (r.snoc q c now').Right Y W S κ₀ := by
  obtain ⟨rfl, c2, c3⟩ := hc
  have mem : ∀ {d}, d ∈ (r.snoc q c c.1).cs ↔ d ∈ r.cs ∨ d = c := fun {d} => by show d ∈ r.cs ++ [c] ↔ _; simp
  have ln := Script.snoc_len (r := r) (q := q) (c := c) (now := c.1)
  have st : ∀ d ∈ r.cs, d.2.change = true → d.1 ∈ r.starts r.cs.length := fun d hd e => by
    unfold Script.starts
    rw [List.take_length]
    exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, e⟩, rfl⟩
  refine ⟨R.place, R.list, ⟨R.span.1.trans c2, c3⟩, ?_, fun d hd => ?_, ?_, fun d hd e => ?_, fun k π hπ => ?_, fun k D L e => ?_, fun k D C V e => ?_⟩
  · show (r.cs ++ [c]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨R.order, List.pairwise_singleton _ _, fun d hd c' hc' => ?_⟩
    rw [List.mem_singleton] at hc'; subst hc'
    exact ⟨(R.inside d hd).2.trans c2, fun e => ho d.1 (st d hd e)⟩
  · rcases mem.1 hd with hd | rfl
    · exact ⟨(R.inside d hd).1, (R.inside d hd).2.trans c2⟩
    · exact ⟨R.span.1.trans c2, le_rfl⟩
  · show (r.cs ++ [c]).filterMap _ = r.I.dated W r.I.D₀ c.1
    rw [List.filterMap_append, R.events]
    obtain ⟨t, ht⟩ := hpre
    rw [← ht] at he ⊢
    rw [List.drop_left] at he
    rw [← he]
    cases h : c.2.event? <;> simp [h]
  · rcases mem.1 hd with hd | rfl
    · exact R.fam d hd e
    · exact hf e
  · rcases Nat.lt_or_ge r.cs.length k with hk | hk
    · rw [Script.snoc_starts_last hk] at hπ
      show Lent.Right (if k ≤ r.cs.length then _ else q) _ _ _ _ _
      rw [if_neg (by omega)]; exact hq π hπ
    · rw [Script.snoc_starts hk] at hπ
      show Lent.Right (if k ≤ r.cs.length then _ else q) _ _ _ _ _
      rw [if_pos hk]; exact R.lent k π hπ
  · have hk : k < r.cs.length + 1 := by
      rw [← ln]; exact (List.getElem?_eq_some_iff.1 e).1
    rcases Nat.lt_or_ge k r.cs.length with hk | hk'
    · rw [Script.snoc_get hk] at e
      rw [Script.snoc_starts hk.le]; exact R.exposed k D L e
    · obtain rfl : k = r.cs.length := by omega
      rw [Script.snoc_last, Option.some_inj] at e
      rw [Script.snoc_starts le_rfl]
      have := hx L (by rw [e])
      rw [e] at this; exact this
  · have hk : k < r.cs.length + 1 := by
      rw [← ln]; exact (List.getElem?_eq_some_iff.1 e).1
    rcases Nat.lt_or_ge k r.cs.length with hk | hk'
    · rw [Script.snoc_get hk] at e
      rw [Script.snoc_play hk.le]; exact R.opened k D C V e
    · obtain rfl : k = r.cs.length := by omega
      rw [Script.snoc_last, Option.some_inj] at e
      exact absurd (by rw [e]) (hV C V)

/-- A date without an event of the group. -/
theorem Right.wait (R : r.Right Y W S κ₀) (h1 : r.now + 1 ≤ W.es.length) (h2 : r.I.own W r.now (r.now + 1) = []) : ({ r with now := r.now + 1 } : Script A).Right Y W S κ₀ := by
  refine ⟨R.place, R.list, ⟨R.span.1.trans (Nat.le_succ _), h1⟩, R.order, fun d hd => ⟨(R.inside d hd).1, (R.inside d hd).2.trans (Nat.le_succ _)⟩, ?_, R.fam, R.lent, R.exposed, fun k D C V e => ?_⟩
  · show r.cs.filterMap _ = r.I.dated W r.I.D₀ (r.now + 1)
    rw [Place.dated_succ _ R.span.1, h2, R.events]; simp
  · rw [later_play]; exact R.opened k D C V e

end Script

namespace Tall

open RangeLIS.Curve.Net (Role)
open RangeLIS.PaperText.Below (Ev)

variable {Z : Spec A} {p : Par} {k : ℕ × ℕ} {F F' : Flank A} {T T' : ℕ → ℕ} {D : ℕ} {ρ : Role} {K : Kid A} {s : Script A}

/-- What the group sees of its flank. -/
structure Flank.Same (F F' : Flank A) : Prop where
  J : F'.J = F.J
  at_ : F'.at_ = F.at_

theorem Flank.Same.spot (h : F.Same F') (ρ : Role) : F'.spot ρ = F.spot ρ := by unfold Flank.spot; rw [h.J]
theorem Flank.Same.fam (h : F.Same F') (ρ : Role) : F'.fam W ρ = F.fam W ρ := by unfold Flank.fam Flank.kept; rw [h.J, h.at_]

theorem Place.cap_mono (I : Place) {D D' : ℕ} (h : I.D₀ ≤ D) (h' : D ≤ D') : I.cap W D ≤ I.cap W D' := Nat.add_le_add_left (Place.loc_mono h h') _

/-- **A date without an event of the group.** -/
theorem Kid.Is.wait (h : K.Is Z W p k κ₀ F T D ρ s) (hs : F.Same F') (hl : F'.lend ρ = F.lend ρ) (hv : F'.log.size = F.log.size) (h1 : D + 1 ≤ W.es.length) (h2 : (F.spot ρ).own W D (D + 1) = []) :
    K.Is Z W p k κ₀ F' T (D + 1) ρ { s with now := D + 1 } ∧ ({ s with now := D + 1 } : Script A).spent W.seed = s.spent W.seed := by
  obtain ⟨a, ⟨b, b'⟩, rfl, R, e, f, g, i⟩ := h
  refine ⟨⟨a, ⟨b.trans (hs.spot ρ).symm, b'.trans (hs.fam ρ).symm⟩, rfl, R.wait h1 (by rw [b]; exact h2), by rw [Script.later_play]; exact e, by rw [hv]; exact f, g.trans hl.symm, ?_⟩, Script.later_spent _⟩
  show p.Within (s.I.cap W (s.now + 1)) k
  have : s.I.cap W (s.now + 1) = s.I.cap W s.now := by
    unfold Place.cap; rw [Place.loc_add R.span.1 (Nat.le_succ _), b, h2, List.length_nil, Nat.add_zero]
  rw [this]; exact i

/-- **An event of the group.** -/
theorem Kid.Is.event (h : K.Is Z W p k κ₀ F T D ρ s) (hs : F.Same F') (hl : F'.lend ρ = F.lend ρ) (hv : F'.log.size = F.log.size) (h1 : D + 1 ≤ W.es.length) {v : Ev} (h2 : (F.spot ρ).own W D (D + 1) = [v])
    (h3 : ∀ m ≤ F.log.size, T m ≤ D) (hr : (F.spot ρ).Rank W p k (D + 1)) : let r := A.act (F.lend ρ) K.st (D + 1) (.event v)
    (⟨ρ, r.val⟩ : Kid A).Is Z W p k κ₀ F' T (D + 1) ρ (s.snoc (F.lend ρ) (D + 1, .event v) (D + 1)) ∧ (s.snoc (F.lend ρ) (D + 1, .event v) (D + 1)).spent W.seed = s.spent W.seed + r.cost := by
  obtain ⟨a, ⟨b, b'⟩, rfl, R, e, f, g, i⟩ := h
  have ho : ∀ π ∈ s.starts s.cs.length, π < s.now + 1 := fun π hπ => by
    rw [f] at hπ; obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hπ
    exact Nat.lt_succ_of_le (h3 m (by have := List.mem_range.1 hm; omega))
  have d := Place.dated_succ (W := W) s.I R.span.1
  rw [b, h2] at d
  have d' : s.I.dated W s.I.D₀ (s.now + 1) = s.I.dated W s.I.D₀ s.now ++ [(s.now + 1, v)] := by rw [b]; exact d
  refine ⟨⟨rfl, ⟨b.trans (hs.spot ρ).symm, b'.trans (hs.fam ρ).symm⟩, rfl, R.snoc ⟨rfl, Nat.le_succ _, h1⟩ ho (by rw [d', List.drop_left]; rfl) (by rw [d']; exact List.prefix_append _ _) (fun π hπ => ?_) (fun e => by simp [Cmd.change] at e) (fun L => by simp) (fun C V => by simp), ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← g]; exact R.lent _ π (by simpa [Cmd.change] using hπ)
  · rw [Script.snoc_len, Script.snoc_play_last, e]
  · rw [Script.snoc_len, Script.snoc_starts_last (Nat.lt_succ_self _), f, hv]; simp [Cmd.change]
  · rw [Script.snoc_len, hl]; show (if _ then _ else _) = _; rw [if_neg (by omega)]
  · show s.I.Rank W p k (s.now + 1); rw [b]; exact hr
  · rw [Script.snoc_spent, if_neg (by simp [Cmd.change]), e]

/-- **An adoption at the group.**  `L`: the changes at its entrance; the readers `F'.lend` are right for the old dates and for `D`. -/
theorem Kid.Is.expose (h : K.Is Z W p k κ₀ F T D ρ s) (hs : F.Same F') (hv : F'.log.size = F.log.size + 1) (hT : ∀ m ≤ F.log.size, T' m = T m) (hT' : T' (F.log.size + 1) = D) (h3 : ∀ m ≤ F.log.size, T m < D)
    (hq : ∀ m ≤ F'.log.size, (F'.lend ρ).Right (F.fam W ρ) W (F.spot ρ) κ₀ (T' m)) (hf : (F.fam W ρ).Ok (F.spot ρ) W.n p.S D) {L : List Shift}
    (hL : ∀ i x, ((F.fam W ρ).shape (F.spot ρ).e).Feas i x → (F.fam W ρ).f D i x = (F.fam W ρ).f (T F.log.size) i x + nameLine L i x) : let r := A.act (F'.lend ρ) K.st D (.expose L)
    (⟨ρ, r.val⟩ : Kid A).Is Z W p k κ₀ F' T' D ρ (s.snoc (F'.lend ρ) (D, .expose L) D) ∧ (s.snoc (F'.lend ρ) (D, .expose L) D).spent W.seed = s.spent W.seed ∧ r.cost = (s.snoc (F'.lend ρ) (D, .expose L) D).price W.seed s.cs.length := by
  obtain ⟨a, ⟨b, b'⟩, rfl, R, e, f, g, i⟩ := h
  have ho : ∀ π ∈ s.starts s.cs.length, π < s.now := fun π hπ => by
    rw [f] at hπ; obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hπ
    exact h3 m (by have := List.mem_range.1 hm; omega)
  have ne : s.starts s.cs.length ≠ [] := by rw [f]; simp
  have la : (s.starts s.cs.length).getLast? = some (T F.log.size) := by rw [f, List.range_succ, List.map_append]; simp
  have st : s.starts s.cs.length ++ [s.now] = (List.range (F'.log.size + 1)).map T' := by
    rw [hv, List.range_succ, List.map_append, List.map_singleton, hT', f]
    congr 1
    exact List.map_congr_left fun m hm => (hT m (by have := List.mem_range.1 hm; omega)).symm
  refine ⟨⟨rfl, ⟨b.trans (hs.spot ρ).symm, b'.trans (hs.fam ρ).symm⟩, rfl, R.snoc ⟨rfl, le_rfl, R.span.2⟩ ho (by rw [List.drop_length]; rfl) (List.prefix_refl _) (fun π hπ => ?_) (fun _ => by rw [b, b']; exact hf) (fun L' e' => ?_) (fun C V => by simp), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hπ' : π ∈ s.starts s.cs.length ++ [s.now] := hπ
    rw [st] at hπ'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hπ'
    rw [b, b']; exact hq m (by have := List.mem_range.1 hm; omega)
  · obtain rfl : L = L' := by injection e'
    refine ⟨by rw [b']; rfl, Or.inr ⟨_, la, fun i x hx => ?_⟩⟩
    rw [b, b'] at hx; rw [b']; exact hL i x hx
  · rw [Script.snoc_len, Script.snoc_play_last, e]
  · rw [Script.snoc_len, Script.snoc_starts_last (Nat.lt_succ_self _)]; exact st
  · rw [Script.snoc_len]; show (if _ then _ else _) = _; rw [if_neg (by omega)]
  · exact i
  · rw [Script.snoc_spent, if_pos ⟨rfl, ne⟩, Nat.add_zero]
  · rw [Script.snoc_price_last, e]

end Tall

end RangeLIS.Curve.Ind
