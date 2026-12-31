import RangeLIS.Short.TimePrices

/-!
# Short proof, the bill of a group from the contracts of its units

**Paper:** `lem:units` (a), (d), `lem:suspend`, `lem:structure-time`.

**`group_times`**: the programs of the units with their contracts (`LeafClaims`, `LegClaims`, `BottomClaims`, `FixedLegClaims`, `FixedTransClaims`, and `CrossTimes`), run by the clock, cost what `GroupClaims` allows: `birth` and `run`, for each prefix of the commands.  A program for `GroupOk` whose units are told what `clock` tells them has this price, and in addition only its own bookkeeping.

`CrossTimes` is the time part of `CrossClaims` for all crossings that occur: the contract asks `S² < |Z|`, and a crossing that is replaced may have fewer points, because nodes are never joined.  Then its birth costs `S²`, not `1 + |Z|`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)
open RangeLIS.Curve.Text (L)

variable {b ℓ k K h u τ D : ℕ} {W : Truth} {r : Life} {G : Given} {fin : Prop} {E : Env} {ω : ℕ}

/-- **The time of a crossing unit**, also of one with few points. -/
structure CrossTimes (E : Env) (K h : ℕ) (A : GMaker) : Prop where
  birth : ∀ W r, r.Ok W E → r.G.src = [] → r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e → r.G.x = sizeOf r.G.N.S r.G.Z.length → InUnit h W r → r.gbirth A ≤ K * (1 + r.G.Z.length + r.G.N.S ^ 2)
  run : ∀ W r, r.Ok W E → r.G.src = [] → r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e → r.G.x = sizeOf r.G.N.S r.G.Z.length → InUnit h W r →
    ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, r.gprice A i ≤ K * runB r k r.G.x

/-! ### Capacities -/

/-- A date in the life of the group with more than `B` points. -/
def Big (W : Truth) (G : Given) (D B : ℕ) : Prop := ∃ D₁, G.I.D₀ ≤ D₁ ∧ D₁ ≤ D ∧ B < (G.I.pop W D₁).card

theorem pop_part {J : Place} (h : J.g = G.I.g ∧ J.a = G.I.a ∧ J.b = G.I.b) (hi : G.I.d ≤ J.d ∧ J.e ≤ G.I.e) (D : ℕ) : (J.pop W D).card ≤ (G.I.pop W D).card := by
  refine Finset.card_le_card fun c hc => ?_
  obtain ⟨x, y, z, w⟩ := Curve.Ind.Logs.mem_pop.1 hc
  refine Curve.Ind.Logs.mem_pop.2 ⟨?_, ?_, by omega, by omega⟩
  · unfold Place.file at x ⊢; rw [← h.1]; exact x
  · rw [← h.2.1, ← h.2.2]; exact y

theorem Tree.Ok.big : ∀ {t : Tree} {d e : ℤ}, G.I.d ≤ d → e ≤ G.I.e → t.Ok u W G τ D fin d e → ∀ U ∈ t.parts, U.kind = .leg ∨ U.kind = .cross → Big W G D (G.N.S ^ 2)
  | .leaf U, d, e, _, _, ⟨_, _, x, _⟩, V, hV, q => by rw [List.mem_singleton.1 hV, x.1] at q; rcases q with q | q <;> cases q
  | .cross U lo hi, d, e, hd, he, ⟨_, _, _, y, a, a'⟩, V, hV, q => by
    rcases List.mem_cons.1 hV with rfl | hV
    · obtain ⟨D₁, h1, h2, h3⟩ := y.2
      exact ⟨D₁, h1, h2, h3.trans_le (pop_part (J := part G.I d e) ⟨rfl, rfl, rfl⟩ ⟨hd, he⟩ D₁)⟩
    · have m := y.1
      rcases List.mem_append.1 hV with hV | hV
      · exact a.big hd (by omega) V hV q
      · exact a'.big (by omega) he V hV q

/-- Each unit with calculations: its points were in the group at its birth, and the group has had more than `2 S` points. -/
theorem jobs_caps (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (hk : k ≤ r.cs.length) : ∀ J ∈ (clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k), J.kind = .leg ∨ J.kind = .cross →
    (∃ D₁, r.G.I.D₀ ≤ D₁ ∧ D₁ ≤ r.now ∧ J.life.G.Z.length ≤ (r.G.I.pop W D₁).card) ∧ Big W r.G r.now (2 * r.G.N.S) := by
  refine jobs_all (W := W) (paper (quota W.n r.G.N.S)) hr (fun _ J => J.kind = .leg ∨ J.kind = .cross → (∃ D₁, r.G.I.D₀ ≤ D₁ ∧ D₁ ≤ r.now ∧ J.life.G.Z.length ≤ (r.G.I.pop W D₁).card) ∧ Big W r.G r.now (2 * r.G.N.S))
    (fun _ _ _ h => h) (fun k hk U hU J hJ q => ?_) hk
  have ok := clock_ok hW hn.quota.1 hr hk
  have now := date_now hr hk
  have two : 2 * r.G.N.S ≤ r.G.N.S ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn.two
  have nf : ∀ L, ¬ ((⟨U.fixKind, L⟩ : Job).kind = .leg ∨ (⟨U.fixKind, L⟩ : Job).kind = .cross) := fun L => by unfold Part.fixKind; dsimp only; split <;> simp
  obtain ⟨f, g⟩ := ok.good U hU
  have z : (∃ D₁, r.G.I.D₀ ≤ D₁ ∧ D₁ ≤ r.now ∧ U.G.Z.length ≤ (r.G.I.pop W D₁).card) :=
    ⟨U.G.I.D₀, f.birth.1, (f.birth.2.1.trans f.birth.2.2).trans now.2, by rw [show U.G.Z = _ from f.right.list, pts_len]; exact pop_part ⟨f.same.2.2.1, f.same.2.2.2.1, f.same.2.2.2.2⟩ ⟨f.inside.1, f.inside.2.2⟩ _⟩
  have main : U.kind = .leg ∨ U.kind = .cross → Big W r.G r.now (2 * r.G.N.S) := fun q => by
    rcases List.mem_append.1 hU with hU | hU
    · obtain ⟨D₁, h1, h2, h3⟩ := ok.tree.big le_rfl le_rfl U hU q
      exact ⟨D₁, h1, h2.trans now.2, two.trans_lt h3⟩
    · have o := ok.start U (Option.mem_toList.1 hU)
      rcases o.kind with o | o
      · rw [o.1] at q; rcases q with q | q <;> cases q
      · obtain ⟨D₁, h1, h2, h3⟩ := z
        exact ⟨D₁, h1, h2, by have := o.2.1; rw [f.same.1] at this; exact this.trans_le h3⟩
  unfold Part.jobs at hJ
  cases hs : U.sus with
  | none => rw [hs] at hJ; rw [List.mem_singleton.1 hJ] at q ⊢; exact ⟨z, main q⟩
  | some p =>
    rw [hs] at hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact ⟨z, main q⟩
    · rw [List.mem_singleton.1 hJ] at q; exact (nf _ q).elim

/-! ### The programs -/

/-- The programs of the units. -/
structure Makers where
  leaf : GMaker
  cross : GMaker
  leg : SMaker
  bottom : SMaker
  fixLeg : SMaker
  fixTrans : SMaker

/-- What the birth of a part costs. -/
def Makers.birth (A : Makers) (a : Kind × Given) : ℕ := match a.1 with
  | .leaf => (⟨a.2, [], 0⟩ : Life).gbirth A.leaf
  | .cross => (⟨a.2, [], 0⟩ : Life).gbirth A.cross
  | .leg => (A.leg.birth a.2).cost
  | .bottom => (A.bottom.birth a.2).cost
  | .fixTrans => (A.fixTrans.birth a.2).cost
  | .fixLeg => (A.fixLeg.birth a.2).cost

/-- What all its commands cost. -/
def Makers.run (A : Makers) (J : Job) : ℕ := ∑ i ∈ Finset.range J.len, match J.kind with
  | .leaf => J.life.gprice A.leaf i
  | .cross => J.life.gprice A.cross i
  | .leg => J.life.sprice A.leg i
  | .bottom => J.life.sprice A.bottom i
  | .fixTrans => J.life.sprice A.fixTrans i
  | .fixLeg => J.life.sprice A.fixLeg i

/-- The contracts of the units, for a group of the capacity `h`. -/
structure Makers.Ok (A : Makers) (E : Env) (ω K h : ℕ) : Prop where
  leaf : LeafClaims E ω K A.leaf
  inner : ∀ h', h = h' + 1 → CrossTimes E K h' A.cross ∧ LegClaims E ω K h' A.leg
  bottom : BottomClaims E ω K A.bottom
  fixLeg : FixedLegClaims E ω K A.fixLeg
  fixTrans : FixedTransClaims E ω K A.fixTrans

theorem nice_of {g H n S : ℕ} (z : Sizes g H n S) : Nice n S ∧ 1 ≤ g ∧ g ≤ S := by
  have h1 := z.g16
  have h2 := Curve.Sample.bins_pos n
  have h3 := z.bins
  have h4 : g ≤ g ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h5 : 1 * g ^ 2 ≤ Curve.Sample.bins n * g ^ 2 := Nat.mul_le_mul_right _ h2
  have h6 : Curve.Sample.bins n * 1 ≤ Curve.Sample.bins n * g ^ 2 := Nat.mul_le_mul_left _ (by omega)
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- What every job has for the contract of its programs. -/
theorem job_ready (hr : r.Ok W E) (cap : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → Cap r.G.N.g r.G.N.S h (r.G.I.pop W D).card) (hk : k ≤ r.cs.length) :
    ∀ J ∈ (clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k), J.Ok W J.life.G.N ∧ J.life.Ok W E ∧ J.life.G.N = r.G.N ∧
      (J.kind = .leg ∨ J.kind = .cross → J.life.G.x = sizeOf J.life.G.N.S J.life.G.Z.length → J.life.Quota W → ∃ h', h = h' + 1 ∧ InUnit h' W J.life) := by
  have z : Sizes r.G.N.g E.H W.n r.G.N.S := by rw [hr.size]; exact hr.nums.2
  obtain ⟨nice, -, -⟩ := nice_of z
  intro J hJ
  obtain ⟨right, eN, o⟩ := jobs_ok hr.truth nice.quota.1 hr.right hk J hJ
  have caps := jobs_caps hr.truth nice hr.right hk J hJ
  refine ⟨⟨right, rfl, by rw [eN]; exact o⟩, ⟨hr.truth, hr.size, by rw [eN]; exact hr.nums, right⟩, eN, ?_⟩
  -- a unit with calculations: the capacity of the groups inside
  rw [eN]
  intro q x Q
  obtain ⟨⟨D₁, a1, a2, a3⟩, D₂, b1, b2, b3⟩ := caps q
  cases h with
  | zero => have := (cap_zero z (cap D₂ b1 b2)).1; omega
  | succ h' => exact ⟨h', rfl, Q, by rw [eN, x]; exact cap_step z (cap_mono (cap D₁ a1 a2) a3)⟩

/-- **Each job keeps the price of its contract.** -/
theorem job_price {A : Makers} (H : A.Ok E ω K h) (hr : r.Ok W E) (cap : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → Cap r.G.N.g r.G.N.S h (r.G.I.pop W D).card) (hk : k ≤ r.cs.length) :
    ∀ J ∈ (clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k), A.birth J.key ≤ K * birthB J.key ∧ A.run J ≤ K * runP J := by
  intro J hJ
  obtain ⟨⟨right, -, o⟩, ok, -, inner⟩ := job_ready hr cap hk J hJ
  obtain ⟨κ, l⟩ := J
  dsimp only at right o ok inner
  have plain : ∀ {κ' : Kind}, ¬ (κ' = .fixTrans ∨ κ' = .fixLeg) → runP ⟨κ', l⟩ = runB l l.cs.length (Job.y ⟨κ', l⟩) := fun {κ'} h => by
    have f0 : finB (Job.key ⟨κ', l⟩) = 0 := if_neg h
    unfold runP; rw [f0, Nat.mul_zero, Nat.add_zero]; rfl
  cases κ with
  | leaf =>
    refine ⟨H.leaf.birth W l ok o, ?_⟩
    rw [plain (by simp)]
    exact H.leaf.run W l ok o l.cs.length le_rfl
  | cross =>
    obtain ⟨h', e, i⟩ := inner (Or.inr rfl) o.2.2.1 o.2.2.2
    have C := (H.inner h' e).1
    refine ⟨C.birth W l ok o.1 o.2.1 o.2.2.1 i, ?_⟩
    rw [plain (by simp)]
    exact C.run W l ok o.1 o.2.1 o.2.2.1 i l.cs.length le_rfl
  | leg =>
    obtain ⟨h', e, i⟩ := inner (Or.inl rfl) o.2.1 o.2.2
    have C := (H.inner h' e).2
    refine ⟨C.birth W l ok i, ?_⟩
    rw [plain (by simp)]
    have := C.run W l ok i l.cs.length le_rfl
    rw [Nat.mul_zero, Nat.add_zero] at this; exact this
  | bottom =>
    refine ⟨H.bottom.birth W l ok o, ?_⟩
    rw [plain (by simp)]
    have := H.bottom.run W l ok o l.cs.length le_rfl
    rw [Nat.mul_zero, Nat.add_zero] at this; exact this
  | fixTrans =>
    refine ⟨H.fixTrans.birth W l ok ⟨o.1, o.2.1⟩, ?_⟩
    have := H.fixTrans.run W l ok ⟨o.1, o.2.1⟩ l.cs.length le_rfl
    exact this
  | fixLeg =>
    refine ⟨H.fixLeg.birth W l ok o.1, ?_⟩
    have := H.fixLeg.run W l ok o.1 l.cs.length le_rfl
    exact this

/-! ### The group -/

/-- `Γ ≲ 1`. -/
theorem gam_le (n : ℕ) : gam (L n) (Curve.Sample.bins n) ≤ L n ^ 27 := by
  have six := Curve.Text.six_le n
  have M : Curve.Sample.bins n ≤ L n ^ 22 := by
    have h1 : Curve.Sample.bins n ≤ 256 * (7 * DynLIS.CubeOuter.lg n) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Curve.Rates.bits_le n) 6)
    have h2 : DynLIS.CubeOuter.lg n ≤ L n := Curve.Text.lg_le_L n
    have h3 : 256 ≤ L n ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left six 4)
    have h4 : 7 * DynLIS.CubeOuter.lg n ≤ L n ^ 2 * L n := Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left six 2)) h2
    calc _ ≤ 256 * (7 * DynLIS.CubeOuter.lg n) ^ 6 := h1
      _ ≤ L n ^ 4 * (L n ^ 2 * L n) ^ 6 := Nat.mul_le_mul h3 (Nat.pow_le_pow_left h4 6)
      _ = _ := by ring
  have M1 := Curve.Sample.bins_pos n
  generalize Curve.Sample.bins n = m at M M1
  generalize L n = l at six M
  have lm : l ≤ l * m := Nat.le_mul_of_pos_right _ M1
  have a : 1 + (20 + 24 * (l + 1)) * m + 4 * (l + 1) ≤ 38 * (l * m) := by
    have : (20 + 24 * (l + 1)) * m ≤ 32 * l * m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc] at this; omega
  have c : 2 * (l + 2) * (1 + (20 + 24 * (l + 1)) * m + 4 * (l + 1)) ≤ 3 * l * (38 * (l * m)) := Nat.mul_le_mul (by omega) a
  have d : l ≤ l * (l * m) := Nat.le_mul_of_pos_right _ (by omega)
  have e : 216 ≤ l ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left six 3)
  unfold gam
  calc _ ≤ 3 * l * (38 * (l * m)) + 3 * l := by omega
    _ ≤ 216 * (l * (l * m)) := by
      have : 3 * l * (38 * (l * m)) = 114 * (l * (l * m)) := by ring
      omega
    _ ≤ l ^ 3 * (l * (l * l ^ 22)) := Nat.mul_le_mul e (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ M))
    _ = _ := by ring

theorem heights (hr : r.Ok W E) : r.G.I.e - r.G.I.d < 2 ^ L W.n := by
  have p := hr.right.place.labels
  have h : W.n < 2 ^ L W.n := by
    have : 64 * (W.n + 2) ≤ 2 ^ L W.n := by unfold L; exact Nat.le_pow_clog (by norm_num) _
    omega
  have : ((W.n : ℕ) : ℤ) < ((2 ^ L W.n : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this; omega

/-- What the clock of the group has built at its birth, and what it cost. -/
noncomputable def birthCost (A : Makers) (r : Life) : ℕ := keys A.birth ((State.birth r.G).jobs r.G.I.D₀)
/-- What everything has cost until the command `k`, with the birth of the group. -/
noncomputable def allCost (A : Makers) (n : ℕ) (r : Life) (k : ℕ) : ℕ :=
  keys A.birth ((clock (paper (quota n r.G.N.S)) r k).jobs (r.date k)) + (((clock (paper (quota n r.G.N.S)) r k).jobs (r.date k)).map A.run).sum

/-- **The bill of a group**: the bounds of `GroupClaims`, `birth` and `run`, with `K' = K L^27`, for each prefix of the commands. -/
theorem group_times {A : Makers} (H : A.Ok E ω K h) (hr : r.Ok W E) (cap : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → Cap r.G.N.g r.G.N.S h (r.G.I.pop W D).card) :
    birthCost A r ≤ K * L E.n ^ 27 * (1 + r.G.Z.length + r.G.N.g * r.G.src.length) ∧ 
    ∀ k ≤ r.cs.length, allCost A E.n r k ≤ birthCost A r + K * L E.n ^ 27 * runB r k (mass r k) := by
  have z : Sizes r.G.N.g E.H W.n r.G.N.S := by rw [hr.size]; exact hr.nums.2
  obtain ⟨nice, g1, gS⟩ := nice_of z
  have G := Nat.mul_le_mul_left K (gam_le W.n)
  rw [← hr.size]
  refine ⟨?_, fun k hk => ?_⟩
  · refine (clock_birth (heights hr) g1 gS A.birth (fun J hJ => ?_) W.n).trans (Nat.mul_le_mul_right _ G)
    have o := (jobs_ok hr.truth nice.quota.1 hr.right (Nat.zero_le _) J hJ).2
    refine ⟨o.1, fun q => ?_, (job_price H hr cap (Nat.zero_le _) J hJ).1⟩
    have o := o.2; rw [q] at o; exact o.1
  · have := clock_run hr.truth nice hr.right (heights hr) g1 gS hk A.birth A.run (job_price H hr cap hk)
    have G := Nat.mul_le_mul_right (runB r k (mass r k)) G
    unfold allCost birthCost; omega

end RangeLIS.Short.Clock
