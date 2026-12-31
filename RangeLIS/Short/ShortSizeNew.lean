import RangeLIS.Short.ShortSizeNames

/-!
# Short proof, sizes 23: the names of a group are small

**Paper:** `sec:limits`.  `group_new`: if the names in the units are at most `M₀`, those of the group are at most `4 (M₀ (n + 1) + n) + 3`.  The names of leaf and crossing units do not come from groups inside, so the exponent does not grow with the level.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.Curve.Ind (Truth Place)

variable {A : Makers} {b : ℕ} {W : Truth} {E : Env} {r L : Life} {k h e c M : ℕ}

theorem tree_named {τ j : ℕ} : ∀ {T : Tree}, (upT A τ T).Named j → ∃ P ∈ T.parts, (upOf A P τ).Named j
  | .leaf P, h => ⟨P, List.mem_singleton_self _, h⟩
  | .cross P lo hi, h => by
    rcases h with h | h | h
    · exact ⟨P, List.mem_cons_self, h⟩
    · obtain ⟨V, m, q⟩ := tree_named h; exact ⟨V, List.mem_cons_of_mem _ (List.mem_append_left _ m), q⟩
    · obtain ⟨V, m, q⟩ := tree_named h; exact ⟨V, List.mem_cons_of_mem _ (List.mem_append_right _ m), q⟩

/-- The names of the terms of a unit, in its own numbers. -/
theorem kind_new (hl : GNew A.leaf E (fun _ _ => True) e) (hc : ∀ h', h = h' + 1 → GNew A.cross E (InCross h') e) (dr : Drawn W) (κ : Kind) (o : (⟨κ, L⟩ : Job).Ok W L.G.N) (ok : L.Ok W E) (T : Tame W L.G) (hM : base W E L ^ e ≤ M)
    (inner : κ = .leg ∨ κ = .cross → L.G.x = sizeOf L.G.N.S L.G.Z.length → L.Quota W → ∃ h', h = h' + 1 ∧ InUnit h' W L) : ∀ i ∈ ((A.maker κ).view (L.gplay (A.maker κ) L.cs.length)).all.val, i ≤ M := by
  intro i hi
  cases κ with
  | leaf => exact (hl W L ok dr trivial T M hM).1 _ le_rfl i hi
  | cross =>
    obtain ⟨h', q, u⟩ := inner (Or.inr rfl) o.2.2.2.2.1 o.2.2.2.2.2
    exact (hc h' q W L ok dr ⟨o.2.2.1, o.2.2.2.1, o.2.2.2.2.1, u⟩ T M hM).1 _ le_rfl i hi
  | leg => exact absurd (show i ∈ ([] : List ℕ) from hi) List.not_mem_nil
  | bottom => exact absurd (show i ∈ ([] : List ℕ) from hi) List.not_mem_nil
  | fixLeg => exact absurd (show i ∈ ([] : List ℕ) from hi) List.not_mem_nil
  | fixTrans => rw [List.mem_singleton.1 (show i ∈ [0] from hi)]; exact Nat.zero_le _

section
variable (hc : ∀ (E : Env) W r, E.b = b → r.Ok W E → Drawn W → Tame W r.G → ∀ C, base W E r ^ c ≤ C →
    (givenIn C r.G ∧ 12 * W.n + 5 ≤ C ∧ r.now ≤ C) ∧ (Curve.Size.siteIn (C : ℤ) (Leaf.siteOf r.G) ∧ r.G.sd.χ.size ≤ C))
include hc

/-- The names at each date. -/
theorem names_small {ω K : ℕ} (eb : E.b = b) (R : Ready A W E ω K h r) (ce : c ≤ e) (hl : GNew A.leaf E (fun _ _ => True) e) (hx : ∀ h', h = h' + 1 → GNew A.cross E (InCross h') e) (dr : Drawn W) (T : Tame W r.G)
    (hM : base W E r ^ (2 * e + 3) ≤ M) (hk : k ≤ r.cs.length) {j : ℕ} (hj : (r.gplay (groupWith ruleOf A) k).tree.Named j) : j ≤ M := by
  have ok := R.ok
  rw [group_play R k hk] at hj
  have hj : (upT A (r.saved k) (clk W r k).tree).Named j := by
    have sv : (clk W r k).save = r.saved k := (clock_ok ok.truth R.quota.1.quota.1 ok.right hk).save
    rw [← sv]; exact hj
  obtain ⟨P, hP, i, hi, rfl⟩ := tree_named (A := A) hj
  have hP : P ∈ (clk W r k).parts := List.mem_append_left _ hP
  have z : Sizes r.G.N.g E.H W.n r.G.N.S := by rw [ok.size]; exact ok.nums.2
  obtain ⟨nice, -, -⟩ := nice_of z
  obtain ⟨f, -⟩ := (clock_ok ok.truth nice.quota.1 ok.right hk).good P hP
  have tp := part_tame ok T hk nice.quota.1 P hP
  obtain ⟨o, ok', -, inner⟩ := job_ready ok R.cap hk _ (present hP (r.date k))
  have dn := (Clock.date_now ok.right hk).2
  obtain ⟨M₀, h0⟩ : ∃ M₀, M₀ = base W E r ^ e := ⟨_, rfl⟩
  have big := (hc E W r eb ok dr T M₀ (by rw [h0]; exact Nat.pow_le_pow_right (by unfold base; omega) ce)).1.2.1
  have now' : (P.work (r.date k)).now ≤ r.now := by unfold Part.work; split <;> exact dn
  have st := kind_new (A := A) hl hx dr P.does o ok' (by
    unfold Part.work
    cases q : P.sus with
    | none => exact tp
    | some f' =>
      show Tame W f'.G
      rw [(f.old f' q).2.made]
      exact ⟨tp.first, tp.last, tp.size, tp.mid⟩) (base_child (r := r) now' h0.ge) inner
  rw [show (P.work (r.date k)).gplay (A.maker P.does) (P.work (r.date k)).cs.length = run (A.maker P.does) (P.work (r.date k)).G (P.work (r.date k)).cs from run_play _ _ _ _] at st
  have i0 : i ≤ M₀ := by
    rw [view_all] at hi
    cases q : P.sus with
    | none =>
      rw [upOf_none q] at hi
      unfold Part.does Part.work at st
      rw [q] at st
      exact st i hi
    | some f' =>
      rw [upOf_some q] at hi
      unfold Part.does Part.work at st
      rw [q] at st
      exact st i hi
  obtain ⟨u1, u2, -⟩ := upOf_same (A := A) (P := P) (τ := r.saved k)
  have key : (upOf A P (r.saved k)).key ≤ W.n := by
    rw [up_key]
    have l := f.right.place.labels
    have m := tp.mid
    refine Int.toNat_le.2 ?_
    split_ifs
    · exact m.2
    · exact l.2.1.trans l.2.2
  have sd : (upOf A P (r.saved k)).G.sd.n = W.n := by rw [u1, f.same.2.1, ok.right.seed]; rfl
  have b2 : 2 ≤ base W E r := two_base
  refine le_trans ?_ hM
  unfold UPart.name nameOf
  rw [sd]
  have bits : 2 * (decide ((upOf A P (r.saved k)).kind = .cross)).toNat + (upOf A P (r.saved k)).sus.toNat ≤ 3 := by
    have := Bool.toNat_le (decide ((upOf A P (r.saved k)).kind = .cross)); have := Bool.toNat_le (upOf A P (r.saved k)).sus; omega
  have x1 : i * (W.n + 1) + W.n ≤ M₀ * M₀ := by
    calc i * (W.n + 1) + W.n ≤ M₀ * (W.n + 1) + M₀ := Nat.add_le_add (Nat.mul_le_mul_right _ i0) (by omega)
      _ = M₀ * (W.n + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have one : 1 ≤ M₀ * M₀ := Nat.mul_pos (by omega) (by omega)
  calc _ ≤ 8 * (M₀ * M₀) := by omega
    _ ≤ base W E r ^ 3 * (M₀ * M₀) := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left b2 3))
    _ = _ := by rw [h0]; ring

/-- **The names of a group.** -/
theorem group_new {ω K : ℕ} (eb : E.b = b) (H : A.Good E ω K h) (one : 1 ≤ ω ∧ 1 ≤ K) (S : Silent A) (ce : c ≤ e) (hl : GNew A.leaf E (fun _ _ => True) e) (hx : ∀ h', h = h' + 1 → GNew A.cross E (InCross h') e) :
    GNew (groupWith ruleOf A) E (InCap h) (2 * e + 3) := by
  intro W r ok dr cap T M hM
  have R : Ready A W E ω K h r := ⟨H, one, ok, cap⟩
  refine ⟨fun k hk j hj => ?_, fun k cm hcm j hj => ?_⟩
  · exact names_small hc eb R ce hl hx dr T hM hk ((named_all _ [] hj).resolve_right List.not_mem_nil)
  · have hk : k + 1 ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hcm).1
    refine names_small hc eb R ce hl hx dr T hM hk ?_
    have q := act_named S (R := ruleOf (r.gplay (groupWith ruleOf A) k).G) (r.gplay (groupWith ruleOf A) k) cm.2 hj
    have e : r.gplay (groupWith ruleOf A) (k + 1) = ((groupWith ruleOf A).act (r.gplay (groupWith ruleOf A) k) cm.1 cm.2).val.1 := by
      show (match r.cs[k]? with | some c => _ | none => _) = _; rw [hcm]
    rw [e]
    exact q
end

end RangeLIS.Short.Clock
