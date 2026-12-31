import RangeLIS.Short.TimeBorn

/-!
# Short proof, the bill of a group from the prices of its parts

**Paper:** `lem:suspend`, `lem:structure-time`; the bounds are those of the contracts (`ClaimsUnits.lean`), as parameters.

`birthB`, `runP`: the bounds of the contracts for one job: birth, and all its commands.  For a crossing the birth may cost `S²` in addition, see `Job.base`.
* **`clock_birth`**: the birth of the group costs at most `K Γ (1 + m + g |src|)`;
* **`clock_run`**: everything after the birth costs, for **every** prefix of the commands, at most `K Γ (N S + q g² S ⌊(m + N)/S²⌋)`, for `N` events and `q` saves.
`Γ` is a polynomial in `ℓ` and `M`, so `≲ 1`: `gam_le` in `TimeGroup.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

/-- The birth of a part, by its kind. -/
def birthB (a : Kind × Given) : ℕ := match a.1 with
  | .leaf => 1 + a.2.Z.length
  | .cross => 1 + a.2.Z.length + a.2.N.S ^ 2
  | .leg => 1 + a.2.Z.length + a.2.N.g * (a.2.src.length + 1)
  | .bottom => 1 + a.2.Z.length + a.2.src.length
  | .fixTrans => 1 + a.2.Z.length
  | .fixLeg => 1 + a.2.Z.length + a.2.src.length

/-- What one `finish` costs a structure of lem:fixed. -/
def finB (a : Kind × Given) : ℕ := if a.1 = .fixTrans ∨ a.1 = .fixLeg then birthB a else 0

/-- All commands of a part. -/
def runP (J : Job) : ℕ := runB J.life J.len J.y + J.life.finishes J.len * finB J.key

/-- `1 + m + g |src|`, and `S²` for a crossing. -/
def baseB (a : Kind × Given) : ℕ := 1 + a.2.Z.length + a.2.N.g * a.2.src.length + if a.1 = .cross then a.2.N.S ^ 2 else 0

def gam (ℓ M : ℕ) : ℕ := 2 * (ℓ + 2) * (1 + (20 + 24 * (ℓ + 1)) * M + 4 * (ℓ + 1)) + 2 * ℓ + 3

variable {b ℓ k K : ℕ} {W : Truth} {r : Life} {G : Given} {D : ℕ}

theorem birth_base {a : Kind × Given} (g1 : 1 ≤ a.2.N.g) (gS : a.2.N.g ≤ a.2.N.S) (h : a.1 = .leg → 2 * a.2.N.S < a.2.Z.length) : birthB a ≤ 2 * baseB a := by
  have e : 1 * a.2.src.length ≤ a.2.N.g * a.2.src.length := Nat.mul_le_mul_right _ g1
  unfold birthB baseB
  cases q : a.1 <;> simp only [reduceCtorEq, if_true, if_false] <;> try omega
  have := h q; rw [Nat.mul_succ]; omega

/-! ### The birth -/

theorem build_base {ρ c : ℕ} : ∀ (f : ℕ) {d e : ℤ} {Z : List PaperText.Below.Pt}, (build G D f d e Z).sum (Part.coin ρ c) = (build G D f d e Z).sum (Part.keys baseB) := by
  have one : ∀ {κ : Kind} {d e : ℤ} {x : ℕ} {mid : ℤ} {Z : List PaperText.Below.Pt}, (treePart G D κ d e x mid Z).coin ρ c = (treePart G D κ d e x mid Z).keys baseB := by
    intros; rw [coin_new, keys_none rfl]; unfold baseB treePart; simp
  intro f
  induction f with
  | zero => intros; unfold build; rw [Tree.sum_leaf, Tree.sum_leaf, one]
  | succ f ih =>
    intros; unfold build; split_ifs
    · rw [Tree.sum_leaf, Tree.sum_leaf, one]
    · dsimp only; rw [Tree.sum_cross, Tree.sum_cross, one, ih, ih]

theorem birth_coins {ρ c : ℕ} : (State.birth r.G).coins ρ c = keys baseB ((State.birth r.G).jobs D) := by
  rw [jobs_keys]
  unfold State.coins
  have t : (State.birth r.G).tree.sum (Part.coin ρ c) = (State.birth r.G).tree.sum (Part.keys baseB) := build_base _
  have s : ((State.birth r.G).start.toList.map (Part.coin ρ c)).sum = ((State.birth r.G).start.toList.map (Part.keys baseB)).sum := by
    unfold State.birth; dsimp only
    split_ifs
    · rfl
    · simp only [Option.toList_some, List.map_singleton, List.sum_singleton]
      rw [coin_start]; unfold startOf; split_ifs <;> (rw [keys_none rfl]; unfold baseB; simp)
  rw [t, s]; rfl

/-! ### Sums over jobs -/

theorem sum_mul_le {α : Type} {f g : α → ℕ} {c : ℕ} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ c * g x) → (l.map f).sum ≤ c * (l.map g).sum
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (sum_mul_le fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The money without the births. -/
def Job.work (J : Job) : ℕ := (J.life.finishes J.len * if J.kind = .fixTrans ∨ J.kind = .fixLeg then 1 else 0) * J.base + J.life.events J.len * J.life.G.N.S

theorem spent_split (Js : List Job) : spent Js = keys baseB Js + (Js.map Job.work).sum := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    unfold spent keys at *
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih]
    have : J.money = baseB J.key + J.work := by unfold Job.money Job.work; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]; rfl
    omega

theorem run_work {J : Job} (g1 : 1 ≤ J.life.G.N.g) (gS : J.life.G.N.g ≤ J.life.G.N.S) : runP J ≤ 2 * J.work + J.life.G.N.g ^ 2 * J.life.G.N.S * J.sweep := by
  have f : finB J.key ≤ 2 * ((if J.kind = .fixTrans ∨ J.kind = .fixLeg then 1 else 0) * J.base) := by
    show (if J.kind = .fixTrans ∨ J.kind = .fixLeg then birthB J.key else 0) ≤ _
    split_ifs with h
    · rw [Nat.one_mul]; exact birth_base g1 gS fun q => by rcases h with h | h <;> rw [show J.key.1 = _ from h] at q <;> cases q
    · exact Nat.zero_le _
  have f' := Nat.mul_le_mul_left (J.life.finishes J.len) f
  unfold runP runB Job.work Job.sweep
  have e1 : J.life.finishes J.len * (2 * ((if J.kind = .fixTrans ∨ J.kind = .fixLeg then 1 else 0) * J.base)) = 2 * ((J.life.finishes J.len * if J.kind = .fixTrans ∨ J.kind = .fixLeg then 1 else 0) * J.base) := by ring
  have e2 : J.life.finishes J.len * (J.life.G.N.g ^ 2 * J.life.G.N.S * J.y) = J.life.G.N.g ^ 2 * J.life.G.N.S * (J.life.finishes J.len * J.y) := by ring
  rw [e1] at f'; rw [e2]; omega

theorem fee_le {n S : ℕ} (hS : 1 ≤ S) : 2 * fee ℓ n S + (2 * ℓ + 3) * S ≤ gam ℓ (Curve.Sample.bins n) * S := by
  have h : 4 * (ℓ + 1) ≤ 4 * (ℓ + 1) * S := Nat.le_mul_of_pos_right _ hS
  have h' := Nat.mul_le_mul_left (2 * (ℓ + 2)) h
  unfold fee gam coinC
  calc _ = 2 * (ℓ + 2) * (S + (20 + 6 * (4 * (ℓ + 1))) * Curve.Sample.bins n * S) + 2 * (ℓ + 2) * (4 * (ℓ + 1)) + (2 * ℓ + 3) * S := by ring
    _ ≤ 2 * (ℓ + 2) * (S + (20 + 6 * (4 * (ℓ + 1))) * Curve.Sample.bins n * S) + 2 * (ℓ + 2) * (4 * (ℓ + 1) * S) + (2 * ℓ + 3) * S := by omega
    _ = _ := by ring

/-- **The birth of the group.** -/
theorem clock_birth (hl : r.G.I.e - r.G.I.d < 2 ^ ℓ) (g1 : 1 ≤ r.G.N.g) (gS : r.G.N.g ≤ r.G.N.S) (birth : Kind × Given → ℕ)
    (hB : ∀ J ∈ (State.birth r.G).jobs r.G.I.D₀, J.life.G.N = r.G.N ∧ (J.kind = .leg → 2 * r.G.N.S < J.life.G.Z.length) ∧ birth J.key ≤ K * birthB J.key) (n : ℕ) :
    keys birth ((State.birth r.G).jobs r.G.I.D₀) ≤ K * gam ℓ (Curve.Sample.bins n) * (1 + r.G.Z.length + r.G.N.g * r.G.src.length) := by
  have h1 : keys birth ((State.birth r.G).jobs r.G.I.D₀) ≤ K * 2 * keys baseB ((State.birth r.G).jobs r.G.I.D₀) := sum_mul_le fun J hJ => by
    obtain ⟨a, c, d⟩ := hB J hJ
    rw [Nat.mul_assoc]
    exact d.trans (Nat.mul_le_mul_left _ (birth_base (a := J.key) (by show 1 ≤ J.life.G.N.g; rw [a]; exact g1) (by show J.life.G.N.g ≤ J.life.G.N.S; rw [a]; exact gS) (by show _ → 2 * J.life.G.N.S < _; rw [a]; exact c)))
  have h2 := coins_birth (c := 0) hl
  rw [birth_coins (D := r.G.I.D₀)] at h2
  have h3 : 2 * (4 * (ℓ + 1) + 2) ≤ gam ℓ (Curve.Sample.bins n) := by
    unfold gam
    have : 2 * (ℓ + 2) * (4 * (ℓ + 1) + 1) ≤ 2 * (ℓ + 2) * (1 + (20 + 24 * (ℓ + 1)) * Curve.Sample.bins n + 4 * (ℓ + 1)) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  refine h1.trans ((Nat.mul_le_mul_left _ h2).trans ?_)
  calc _ = K * (2 * (4 * (ℓ + 1) + 2)) * (1 + r.G.Z.length + r.G.N.g * r.G.src.length) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)

/-- **Everything after the birth, for all prefixes.** -/
theorem clock_run (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (hl : r.G.I.e - r.G.I.d < 2 ^ ℓ) (g1 : 1 ≤ r.G.N.g) (gS : r.G.N.g ≤ r.G.N.S) (hk : k ≤ r.cs.length)
    (birth : Kind × Given → ℕ) (run : Job → ℕ)
    (hB : ∀ J ∈ (clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k), birth J.key ≤ K * birthB J.key ∧ run J ≤ K * runP J) :
    keys birth ((clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k)) + (((clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k)).map run).sum ≤
      keys birth ((State.birth r.G).jobs r.G.I.D₀) + K * gam ℓ (Curve.Sample.bins W.n) * runB r k (mass r k) := by
  obtain ⟨R, hR⟩ : ∃ R, R = paper (quota W.n r.G.N.S) := ⟨_, rfl⟩
  have ok := jobs_ok hW hn.quota.1 hr hk
  have money := money_all hW hn hr hl hk
  have sweep := sweeps_all hW hn hr hl hk
  rw [← hR] at ok money sweep hB ⊢
  obtain ⟨Js, hJs⟩ : ∃ Js, Js = (clock R r k).jobs (r.date k) := ⟨_, rfl⟩
  obtain ⟨new, perm⟩ := born_split R r k (r.date k)
  rw [← hJs] at ok money sweep hB perm ⊢
  -- births: those of the beginning, and new ones
  have sp : ∀ β : Kind × Given → ℕ, keys β Js = keys β ((State.birth r.G).jobs (r.date k)) + (new.map β).sum := fun β => by
    have := (perm.map β).sum_eq
    rw [List.map_append, List.sum_append, List.map_map, List.map_map] at this
    exact this
  have d0 : keys birth ((State.birth r.G).jobs (r.date k)) = keys birth ((State.birth r.G).jobs r.G.I.D₀) := by rw [jobs_keys, jobs_keys]
  have N : ∀ J ∈ Js, 1 ≤ J.life.G.N.g ∧ J.life.G.N.g ≤ J.life.G.N.S := fun J hJ => by rw [(ok J hJ).2.1]; exact ⟨g1, gS⟩
  have h1 : (new.map birth).sum ≤ K * 2 * (new.map baseB).sum := sum_mul_le fun a ha => by
    have : a ∈ Js.map Job.key := perm.mem_iff.2 (List.mem_append_right _ ha)
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 this
    rw [Nat.mul_assoc]
    refine (hB J hJ).1.trans (Nat.mul_le_mul_left _ (birth_base (N J hJ).1 (N J hJ).2 fun q => ?_))
    have o := (ok J hJ).2
    rw [show J.kind = .leg from q] at o
    show 2 * J.life.G.N.S < _; rw [o.1]; exact o.2.1
  have h2 : (Js.map run).sum ≤ K * (Js.map runP).sum := sum_mul_le fun J hJ => (hB J hJ).2
  have h3 : ∀ Js : List Job, (∀ J ∈ Js, J.life.G.N = r.G.N) → (Js.map runP).sum ≤ 2 * (Js.map Job.work).sum + r.G.N.g ^ 2 * r.G.N.S * (Js.map Job.sweep).sum := by
    intro Js
    induction Js with
    | nil => intro _; exact Nat.zero_le _
    | cons J Js ih =>
      intro h
      have i := ih fun J' hJ' => h J' (List.mem_cons_of_mem _ hJ')
      have e := h J List.mem_cons_self
      have o := run_work (J := J) (by rw [e]; exact g1) (by rw [e]; exact gS)
      rw [e] at o
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, Nat.mul_add, Nat.mul_add]
      omega
  have h3 := h3 Js fun J hJ => (ok J hJ).2.1
  rw [spent_split, sp baseB, birth_coins (D := r.date k)] at money
  have h4 : (new.map baseB).sum + (Js.map Job.work).sum ≤ r.events k * fee ℓ W.n r.G.N.S := by omega
  have S1 : 1 ≤ r.G.N.S := by have := hn.two; omega
  have h5 := fee_le (ℓ := ℓ) (n := W.n) S1
  have h6 : (2 * ℓ + 3) ≤ gam ℓ (Curve.Sample.bins W.n) := by unfold gam; omega
  rw [sp birth, d0, Nat.add_assoc]
  refine Nat.add_le_add_left ?_ _
  calc _ ≤ K * 2 * (new.map baseB).sum + K * (2 * (Js.map Job.work).sum + r.G.N.g ^ 2 * r.G.N.S * (Js.map Job.sweep).sum) := Nat.add_le_add h1 (h2.trans (Nat.mul_le_mul_left _ h3))
    _ = K * (2 * ((new.map baseB).sum + (Js.map Job.work).sum) + r.G.N.g ^ 2 * r.G.N.S * (Js.map Job.sweep).sum) := by ring
    _ ≤ K * (2 * (r.events k * fee ℓ W.n r.G.N.S) + r.G.N.g ^ 2 * r.G.N.S * ((2 * ℓ + 3) * (r.finishes k * mass r k))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h4) (Nat.mul_le_mul_left _ sweep))
    _ = K * (r.events k * (2 * fee ℓ W.n r.G.N.S) + (2 * ℓ + 3) * (r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * mass r k))) := by ring
    _ ≤ K * (r.events k * (gam ℓ (Curve.Sample.bins W.n) * r.G.N.S) + gam ℓ (Curve.Sample.bins W.n) * (r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * mass r k))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ h6))
    _ = _ := by unfold runB; ring

end RangeLIS.Short.Clock
