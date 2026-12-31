import RangeLIS.Curve.KAdoptProf
import RangeLIS.Curve.KBirthKid

/-!
# D4, one adoption: "then expose its new family"

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| every group starts a new period at the date `D` with the changes at its entrance | `exposesT_spec`: the loop over all roles |
| the price of a new family of real names, `≲ 1 + N + N H` | `expose_role`: from `Claims.expose` of the group (`Holds`) |
| "without altering …": what the groups have cost before does not change | `Script.spent` of `renewed` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.Curve.Net (Role)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B K D : ℕ} {F F' : Flank A} {T T' : ℕ → ℕ} {N : Num}

/-- The life of the group with one more family. -/
def renewed (F' : Flank A) (D : ℕ) (G : ℤ → Option (List Shift)) (s : Role → Script A) (r : Role) : Script A := (s r).snoc (F'.lend r) (D, .expose (got G r)) D

/-- The names of a role. -/
def Role.many (r : Role) : ℕ := (r.q + 1 - r.p).toNat

/-- **One group.** -/
theorem expose_role (H : Holds B p N k κ₀ K A Z) (hW : W.Ok B) (hn : W.n = p.n) {r : Role} {X : Kid A} {s : Role → Script A} (h : X.Is Z W p k κ₀ F T D r (s r)) (hs : F.Same F') (hv : F'.log.size = F.log.size + 1)
    (hT : ∀ m ≤ F.log.size, T' m = T m) (hT' : T' (F.log.size + 1) = D) (h3 : ∀ m ≤ F.log.size, T m < D) (hq : ∀ m ≤ F'.log.size, (F'.lend r).Right (F.fam W r) W (F.spot r) κ₀ (T' m)) (hf : (F.fam W r).Ok (F.spot r) W.n p.S D)
    {G : ℤ → Option (List Shift)} (hL : ∀ i x, ((F.fam W r).shape (F.spot r).e).Feas i x → (F.fam W r).f D i x = (F.fam W r).f (T F.log.size) i x + nameLine (got G r) i x) : let o := A.act (F'.lend r) X.st D (.expose (got G r))
    (⟨r, o.val⟩ : Kid A).Is Z W p k κ₀ F' T' D r (renewed F' D G s r) ∧ (renewed F' D G s r).spent W.seed = (s r).spent W.seed ∧ o.cost ≤ K * (1 + Role.many r + unitsOf (got G r)) := by
  obtain ⟨a, b, c⟩ := h.expose hs hv hT hT' h3 hq hf hL
  refine ⟨a, b, ?_⟩
  have cl := H W hW hn _ a.right (by rw [a.now]; exact a.rank)
  have e := cl.expose (s r).cs.length D (got G r) (Script.snoc_last)
  have ne : (renewed F' D G s r).starts (s r).cs.length ≠ [] := by
    unfold renewed
    rw [Script.snoc_starts le_rfl, h.starts]; simp
  have e' : (renewed F' D G s r).price W.seed (s r).cs.length ≤ K * (1 + ((renewed F' D G s r).φ.n₁ + 1 - (renewed F' D G s r).φ.n₀).toNat + unitsOf (got G r)) + if (renewed F' D G s r).starts (s r).cs.length = [] then _ else 0 := e
  have φ : (renewed F' D G s r).φ = F.fam W r := h.place.2
  rw [if_neg ne, Nat.add_zero, φ] at e'
  rw [c]; exact e'

/-- **All groups.**  `P r`: the price of the command. -/
theorem exposesT_spec {n : ℕ} {lo hi : ℤ} (hlo : lo ≤ hi) (hn : hi - lo ≤ n) {S : Table (List Shift)} {G : ℤ → Option (List Shift)} (hS : Table.Is lo hi S G) {s : Role → Script A} {P : Role → ℕ} : ∀ (R : List Role) (Q : Table (Kid A)) (J : ℤ → Option (Kid A)), Table.Is lo hi Q J → (R.map Role.id).Nodup →
    (∀ r ∈ R, (lo ≤ (r.id : ℤ) ∧ (r.id : ℤ) ≤ hi) ∧ (r.q < r.p → J r.id = none) ∧ (r.p ≤ r.q → ∃ X, J r.id = some X ∧ let o := A.act (F'.lend r) X.st D (.expose (got G r)); (⟨r, o.val⟩ : Kid A).Is Z W p k κ₀ F' T' D r (renewed F' D G s r) ∧ o.cost ≤ P r)) →
    let o := F'.exposesT D S R Q
    ∃ J', Table.Is lo hi o.val J' ∧ (∀ r ∈ R, (r.q < r.p → J' r.id = none) ∧ (r.p ≤ r.q → ∃ X, J' r.id = some X ∧ X.Is Z W p k κ₀ F' T' D r (renewed F' D G s r))) ∧ (∀ r : Role, r.id ∉ R.map Role.id → J' r.id = J r.id) ∧
      o.cost ≤ (R.map fun r => 3 * tableGood.1.unit n 0 + 1 + if r.p ≤ r.q then P r else 0).sum + 1
  | [], Q, J, hQ, _, _ => ⟨J, hQ, fun r h => absurd h List.not_mem_nil, fun _ _ => rfl, le_rfl⟩
  | r :: R, Q, J, hQ, nd, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨⟨b1, b2⟩, no, yes⟩ := h r List.mem_cons_self
    obtain ⟨⟨g1, g2⟩, g3⟩ := (tableGood.2 (Kid A) n lo hi hlo hn).2 Q J hQ r.id b1 b2
    obtain ⟨⟨l1, l2⟩, -⟩ := (tableGood.2 (List Shift) n lo hi hlo hn).2 S G hS r.id b1 b2
    have l1' : (S.get r.id).val.getD [] = got G r := by rw [l1]; rfl
    have off : ∀ r' ∈ R, (r'.id : ℤ) ≠ r.id := fun r' h' z => nd.1 (by rw [← (by exact_mod_cast z : r'.id = r.id)]; exact List.mem_map_of_mem h')
    by_cases q : r.p ≤ r.q
    · obtain ⟨X, x1, x2, x3⟩ := yes q
      rw [x1] at g1
      obtain ⟨p1, p2⟩ := g3 ⟨r, (A.act (F'.lend r) X.st D (.expose (got G r))).val⟩
      obtain ⟨J', a1, a2, a3, a4⟩ := exposesT_spec hlo hn hS R _ _ p1 nd.2 fun r' h' => by
        obtain ⟨c1, c2⟩ := h r' (List.mem_cons_of_mem _ h')
        exact ⟨c1, by rw [if_neg (off r' h')]; exact c2⟩
      have ev : (F'.exposesT D S (r :: R) Q).val = (F'.exposesT D S R (Q.put r.id ⟨r, (A.act (F'.lend r) X.st D (.expose (got G r))).val⟩).val).val := by
        simp only [Flank.exposesT, val_bind, g1, l1']
      have ec : (F'.exposesT D S (r :: R) Q).cost = 1 + ((Q.get r.id).cost + ((S.get r.id).cost + ((A.act (F'.lend r) X.st D (.expose (got G r))).cost + ((Q.put r.id ⟨r, (A.act (F'.lend r) X.st D (.expose (got G r))).val⟩).cost +
          (F'.exposesT D S R (Q.put r.id ⟨r, (A.act (F'.lend r) X.st D (.expose (got G r))).val⟩).val).cost)))) := by
        simp only [Flank.exposesT, cost_bind, cost_tick, g1, l1']
      refine ⟨J', by rw [ev]; exact a1, fun r' h' => ?_, fun r' h' => ?_, ?_⟩
      · rcases List.mem_cons.1 h' with rfl | h'
        · refine ⟨fun z => absurd q (not_le.2 z), fun _ => ⟨_, by rw [a3 r' nd.1, if_pos rfl], x2⟩⟩
        · exact a2 r' h'
      · rw [List.map_cons, List.mem_cons, not_or] at h'
        rw [a3 r' h'.2, if_neg (by exact_mod_cast h'.1)]
      · rw [ec, List.map_cons, List.sum_cons, if_pos q]; omega
    · have q' := not_le.1 q
      rw [no q'] at g1
      obtain ⟨J', a1, a2, a3, a4⟩ := exposesT_spec hlo hn hS R Q J hQ nd.2 fun r' h' => h r' (List.mem_cons_of_mem _ h')
      have ev : (F'.exposesT D S (r :: R) Q).val = (F'.exposesT D S R Q).val := by simp only [Flank.exposesT, val_bind, g1]
      have ec : (F'.exposesT D S (r :: R) Q).cost = 1 + ((Q.get r.id).cost + ((S.get r.id).cost + (F'.exposesT D S R Q).cost)) := by simp only [Flank.exposesT, cost_bind, cost_tick, g1]
      refine ⟨J', by rw [ev]; exact a1, fun r' h' => ?_, fun r' h' => ?_, ?_⟩
      · rcases List.mem_cons.1 h' with rfl | h'
        · exact ⟨fun _ => by rw [a3 r' nd.1]; exact no q', fun z => absurd z q⟩
        · exact a2 r' h'
      · rw [List.map_cons, List.mem_cons, not_or] at h'
        exact a3 r' h'.2
      · rw [ec, List.map_cons, List.sum_cons, if_neg q]; omega

end RangeLIS.Curve.Ind.Tall
