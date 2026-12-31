import RangeLIS.Machine.HandSearch
import RangeLIS.Machine.HandAnt

/-!
# Hand-counted functions, 5: the merge-sort tree

`mtBuild` and `mtQuery` of `StaticDefs.lean`. The conditions of `mtBuild` follow from its count. `mtQuery` needs that the tree is small (`MTree.room`), which
is so for a tree that `mtBuild` has made (`mtBuild_room`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

encode RangeLIS.MTree

namespace RangeLIS.Machine

open Steps Hand

def P.RangeLIS.mtBuild (fuel : ℕ) (ps : List (ℕ × ℕ)) : Steps (MTree × List ℕ) := ofPair (_root_.RangeLIS.mtBuild fuel ps)
def P.RangeLIS.mtQuery (T : MTree) (l t : ℕ) : Steps ℕ := ofPair (_root_.RangeLIS.mtQuery T l t)

@[cert_eqn] theorem mtBuild_eqn (fuel : ℕ) (ps : List (ℕ × ℕ)) : P.RangeLIS.mtBuild fuel ps = (match fuel with
    | 0 => do tick; return (MTree.nil, [])
    | fuel + 1 => do
      tick
      match ps with
      | [] => return (MTree.nil, [])
      | [p] => return (MTree.leaf p.1 p.2, [p.2])
      | _ =>
        let n ← lenE ps
        let H ← Hand.splitE (n / 2) ps
        let L ← P.RangeLIS.mtBuild fuel H.1
        let R ← P.RangeLIS.mtBuild fuel H.2
        let rv ← toArrayL R.2
        let vs ← meter (mergeE (fun x y => decide (x ≤ y)) L.2 R.2)
        padE (4 * n - (2 * n + (rv.size + 1) + vs.2))
        return (MTree.node ((H.2.head?.map Prod.fst).getD 0) rv L.1 R.1, vs.1)) := by
  unfold P.RangeLIS.mtBuild
  match fuel, ps with
  | 0, _ => rfl
  | fuel + 1, [] => rfl
  | fuel + 1, [p] => rfl
  | fuel + 1, p :: q :: ps' =>
    have hn : 2 ≤ (p :: q :: ps').length := by simp
    simp only [_root_.RangeLIS.mtBuild]
    generalize p :: q :: ps' = ps at hn ⊢
    have h1 := Charges.mtBuild_len fuel (ps.take (ps.length / 2))
    have h2 := Charges.mtBuild_len fuel (ps.drop (ps.length / 2))
    rw [List.length_take] at h1
    rw [List.length_drop] at h2
    refine ext ?_ ?_
    · simp only [val_bind, val_ofPair, lenE_val, splitE_val, val_toArrayL, meter_val, mergeE_val, val_pure]
    · simp only [val_bind, cost_bind, val_ofPair, cost_ofPair, lenE_val, lenE_cost, splitE_val, splitE_cost, val_toArrayL, cost_toArrayL, meter_val,
        meter_cost, mergeE_val, mergeE_cost, val_pure, cost_pure, cost_tick, padE_cost, List.size_toArray]
      omega

@[cert_eqn] theorem mtQuery_eqn (T : MTree) (l t : ℕ) : P.RangeLIS.mtQuery T l t = (match T with
    | .nil => do tick; return 0
    | .leaf s v => do tick; return if l < s ∧ t < v then 1 else 0
    | .node sp rv L R => do
      tick
      if l < sp then
        let b ← P.RangeLIS.bsearch (fun i => decide (t < rv.getD i 0)) 0 rv.size
        let q ← P.RangeLIS.mtQuery L l t
        return (rv.size - b) + q
      else P.RangeLIS.mtQuery R l t) := by
  unfold P.RangeLIS.mtQuery P.RangeLIS.bsearch
  cases T with
  | nil => rfl
  | leaf s v => rfl
  | node sp rv L R => by_cases h : l < sp <;> exact ext (by simp [mtQuery, h]) (by simp [mtQuery, h]; omega)

end RangeLIS.Machine

translate RangeLIS.Machine.P.RangeLIS.mtBuild RangeLIS.Machine.P.RangeLIS.mtQuery

namespace RangeLIS.Machine

open Steps Hand C.RangeLIS.Machine.P.RangeLIS

variable {σ : Setting}

/-! ### Which numbers are made -/

theorem mtBuild_safe {fuel : ℕ} {ps : List (ℕ × ℕ)} (h : fuel ≠ 0 → 2 ≤ ps.length → Small σ (4 * ps.length)) : mtBuild.Safe σ fuel ps := by
  refine ⟨fun fuel ps => fuel ≠ 0 → 2 ≤ ps.length → Small σ (4 * ps.length), h, ?_⟩
  clear h
  intro fuel ps h
  have big : ∀ {x x₁ xs x₂ xs₁}, fuel = x + 1 → ps = x₁ :: xs → xs = x₂ :: xs₁ → 2 ≤ ps.length ∧ Small σ (4 * ps.length) := by
    rintro x x₁ _ x₂ xs₁ rfl rfl rfl
    exact ⟨by simp, h (by simp) (by simp)⟩
  repeat' apply And.intro
  all_goals intro x e x₁ xs e₁ x₂ xs₁ e₂; obtain ⟨hn, hs⟩ := big e e₁ e₂; clear big h e e₁ e₂
  all_goals have b1 := Charges.mtBuild_len x (ps.take (ps.length / 2)); have b2 := Charges.mtBuild_len x (ps.drop (ps.length / 2))
  all_goals rw [List.length_take] at b1; rw [List.length_drop] at b2
  all_goals intros; subst_vars
  all_goals try simp only [lenE_val, splitE_val, val_toArrayL, meter_val, mergeE_cost, P.RangeLIS.mtBuild, val_ofPair, List.size_toArray, List.length_take,
    List.length_drop] at *
  all_goals first
    | exact lenE_safe σ (hs.mono (by omega))
    | exact mergeE_safe σ fun _ _ _ _ => trivial
    | exact hs.fits' (by omega)
    | exact fun _ _ => hs.mono (by omega)
    | exact fun _ _ => trivial

theorem mtBuild_count {fuel : ℕ} {ps : List (ℕ × ℕ)} (h : fuel ≠ 0) (h' : 2 ≤ ps.length) : 4 * ps.length ≤ (_root_.RangeLIS.mtBuild fuel ps).2 := by
  match fuel, ps, h, h' with
  | fuel + 1, p :: q :: ps', _, _ => simp only [_root_.RangeLIS.mtBuild]; omega

/-- A bound for what a query counts: the arrays on the way to a leaf. -/
def _root_.RangeLIS.MTree.room : MTree → ℕ
  | .nil => 0
  | .leaf _ _ => 1
  | .node _ rv L R => max (rv.size + L.room) R.room

theorem mtBuild_room (fuel : ℕ) (ps : List (ℕ × ℕ)) : (_root_.RangeLIS.mtBuild fuel ps).1.1.room ≤ ps.length := by
  induction fuel generalizing ps with
  | zero => simp [_root_.RangeLIS.mtBuild, MTree.room]
  | succ fuel ih =>
    match ps with
    | [] => simp [_root_.RangeLIS.mtBuild, MTree.room]
    | [p] => simp [_root_.RangeLIS.mtBuild, MTree.room]
    | p :: q :: ps' =>
      simp only [_root_.RangeLIS.mtBuild, MTree.room, List.size_toArray]
      generalize p :: q :: ps' = ps
      have h1 := ih (ps.take (ps.length / 2))
      have h2 := ih (ps.drop (ps.length / 2))
      have h3 := Charges.mtBuild_len fuel (ps.drop (ps.length / 2))
      rw [List.length_take] at h1
      rw [List.length_drop] at h2 h3
      omega

theorem mtQuery_room (T : MTree) (l t : ℕ) : (_root_.RangeLIS.mtQuery T l t).1 ≤ T.room := by
  induction T with
  | nil => simp [_root_.RangeLIS.mtQuery]
  | leaf s v => simp only [_root_.RangeLIS.mtQuery, MTree.room]; split_ifs <;> omega
  | node sp rv L R ihL ihR => simp only [_root_.RangeLIS.mtQuery, MTree.room]; split_ifs <;> simp only <;> omega

theorem mtQuery_safe {T : MTree} {l t : ℕ} (h : Small σ (2 * T.room)) : mtQuery.Safe σ T l t := by
  refine ⟨fun T _ _ => Small σ (2 * T.room), h, fun T l t h => ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals rintro x rv L R rfl; simp only [MTree.room] at h
  · exact fun _ => h.mono (by omega)
  · exact fun _ => h.mono (by omega)
  · rintro _ _ _ _ rfl
    have := mtQuery_room L l t
    exact h.fits' (by simp only [P.RangeLIS.mtQuery, val_ofPair]; omega)
  · exact fun _ => h.mono (by omega)

/-! ### The rules -/

variable {n K : ℕ} {ρ c₁ c₂ c₃ : V} {κ₁ κ₂ κ₃ : ℕ}

/-- **`mtBuild`**, without conditions. -/
@[cert] theorem mtBuildRule (slow : σ.Slow 1) {fuel : ℕ} {ps : List (ℕ × ℕ)} (h₁ : Cert σ n K ρ fuel c₁ (Ty.nat σ) κ₁)
    (h₂ : Cert σ n K ρ ps c₂ (Ty.list (Ty.prod (Ty.nat σ) (Ty.nat σ))) κ₂) (hK : mtBuild.req ≤ K) :
    Cert σ n K ρ (P.RangeLIS.mtBuild fuel ps) (seq (both c₁ c₂) mtBuild.code) (Ty.steps (Ty.prod (C.RangeLIS.MTree.ty σ) (Ty.list (Ty.nat σ))))
      (κ₁ + κ₂ + 3 + mtBuild.k + 2) := fun hn hc =>
  mtBuild.cert slow fuel ps h₁ h₂ hK (mtBuild_safe fun h h' => .of_lim ((mtBuild_count h h').trans (le_trans hc hn))) hn hc

/-- **`mtQuery`**, for a small tree. -/
@[cert] theorem mtQueryRule (slow : σ.Slow 1) {T : MTree} {l t : ℕ} (h₁ : Cert σ n K ρ T c₁ (C.RangeLIS.MTree.ty σ) κ₁)
    (h₂ : Cert σ n K ρ l c₂ (Ty.nat σ) κ₂) (h₃ : Cert σ n K ρ t c₃ (Ty.nat σ) κ₃) (hK : mtQuery.req ≤ K) (small : Small σ (2 * T.room)) :
    Cert σ n K ρ (P.RangeLIS.mtQuery T l t) (seq (both c₁ (both c₂ c₃)) mtQuery.code) (Ty.steps (Ty.nat σ))
      (κ₁ + (κ₂ + κ₃ + 3) + 3 + mtQuery.k + 2) := mtQuery.cert slow T l t h₁ h₂ h₃ hK (mtQuery_safe small)

end RangeLIS.Machine
