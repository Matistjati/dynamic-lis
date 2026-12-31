import RangeLIS.Curve.KSizeHighBirth
import RangeLIS.Curve.DoorSizeKid

/-!
# The size of the stored numbers, high cells 9: what the groups are told

**Paper:** `sec:formal`, "The size of the numbers".

A high cell tells its groups events and lists of changes (`expose`). `Quiet M s`: the lists in the life `s` have small numbers, and no version is given. `FlankTold`: every group of the leg is the end of such a life, which is right.

| step | lemma |
|---|---|
| birth: the empty list | `told_start` |
| an event, a date without event | `told_hit`, `told_rest` |
| an adoption: jumps `(i, x, e, w)` with `|w| ≤ 2n` | `steps_small`, `share_small`, `told_adopt` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits Ev)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.Curve.Net (Role)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.Curve.Ind.Tall.Moving (names turns)

variable {A : Maker} {F : Flank A} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D : ℕ} {T T' : ℕ → ℕ} {M : ℤ}

/-- The life of a group in which the parent tells only numbers up to `M`, and no versions. -/
def Quiet (M : ℤ) (s : Script A) : Prop := ∀ c ∈ s.cs, (∀ C V, c.2 ≠ .open_ C V) ∧ ∀ L : List Shift, c.2 = .expose L → (∀ x ∈ L, Sized M (shiftN x)) ∧ (unitsOf L : ℤ) ≤ (M + 1) * (4 * c.1 + 1)

theorem Quiet.said {s : Script A} (h : Quiet M s) (P : InnerIn) {M' : ℤ} (hM : M ≤ M') : SaidIn P M' s := fun c hc => ⟨fun C V e => absurd e ((h c hc).1 C V), fun L e x hx => (((h c hc).2 L e).1 x hx).mono hM⟩

theorem Quiet.units {s : Script A} (h : Quiet M s) {M' : ℤ} {t : ℕ} (h0 : 0 ≤ M) (ht : ∀ c ∈ s.cs, c.1 ≤ t) (hM : (M + 1) * (4 * t + 1) ≤ M') : ∀ c ∈ s.cs, ∀ L : List Shift, c.2 = .expose L → (unitsOf L : ℤ) ≤ M' := fun c hc L e =>
  (((h c hc).2 L e).2.trans (mul_le_mul_of_nonneg_left (by have := ht c hc; omega) (by omega))).trans hM

theorem Quiet.snoc {s : Script A} (h : Quiet M s) {q : Lent} {c : ℕ × Cmd A.Cap} {now : ℕ} (hc : (∀ C V, c.2 ≠ .open_ C V) ∧ ∀ L : List Shift, c.2 = .expose L → (∀ x ∈ L, Sized M (shiftN x)) ∧ (unitsOf L : ℤ) ≤ (M + 1) * (4 * c.1 + 1)) : Quiet M (s.snoc q c now) := fun d hd => by
  rcases List.mem_append.1 (show d ∈ s.cs ++ [c] from hd) with hd | hd
  · exact h d hd
  · rw [List.mem_singleton.1 hd]; exact hc

/-- **Every group of the leg has been told small numbers only.** -/
def FlankTold (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ : ℕ) (M : ℤ) (F : Flank A) (T : ℕ → ℕ) (D : ℕ) : Prop :=
  ∃ (s : Role → Script A) (G : ℤ → Option (Tall.Kid A)), Table.Is F.kids.lo F.kids.hi F.kids G ∧ ∀ r ∈ F.net.roles, r.p ≤ r.q → (∃ K, G r.id = some K ∧ K.Is Z W p k κ₀ F T D r (s r)) ∧ Quiet M (s r)

theorem FlankTold.redate (h : FlankTold Z W p k κ₀ M F T D) (e : ∀ i ≤ F.log.size, T' i = T i) : FlankTold Z W p k κ₀ M F T' D := by
  obtain ⟨s, G, g1, g2⟩ := h
  exact ⟨s, G, g1, fun r hr q => by obtain ⟨⟨K, a, b⟩, c⟩ := g2 r hr q; exact ⟨⟨K, a, b.redate e⟩, c⟩⟩

/-- A date without an event. -/
theorem told_rest (h : FlankTold Z W p k κ₀ M F T D) (g : F.Good Z W p k κ₀ B fan T D) (h1 : D + 1 ≤ W.es.length) (hv : F.J.own W D (D + 1) = []) : FlankTold Z W p k κ₀ M F T (D + 1) := by
  obtain ⟨s, G, g1, g2⟩ := h
  refine ⟨fun r => { s r with now := D + 1 }, G, g1, fun r hr q => ?_⟩
  obtain ⟨⟨K, a, b⟩, c⟩ := g2 r hr q
  have i := (Pass.Nest.Ok.role g.tree r hr).1
  exact ⟨⟨K, a, (b.rest h1 hv i.1 i.2.2).1⟩, c⟩

/-- **An event.** -/
theorem told_hit (t : FlankTold Z W p k κ₀ M F T D) (h : F.Good Z W p k κ₀ B fan T D) {b : ℕ} (hb : fan ≤ 2 ^ b ∧ F.net.width < 2 ^ b) (h1 : D + 1 ≤ W.es.length) {v : Ev} (hv : F.J.own W D (D + 1) = [v])
    (hr : ∀ r ∈ F.net.roles, (F.spot r).Rank W p k (D + 1)) : FlankTold Z W p k κ₀ M (F.hitT b (D + 1) v).val T (D + 1) := by
  obtain ⟨a1, a2, -⟩ := Pass.at_spec hb.1 F.net h.tree h.below.1 h.below.2 hb.2 v.c.1
  obtain ⟨R, hR⟩ : ∃ R, R = (F.net.atT b v.c.1).val := ⟨_, rfl⟩
  rw [← hR] at a1 a2
  have nds : F.net.roles.Nodup := h.below.2.of_map _
  have sub : ∀ r ∈ R, r ∈ F.net.roles := fun r hr => ((a2 r).1 hr).1
  have ndi : (R.map Role.id).Nodup := by
    have pm := (List.perm_ext_iff_of_nodup a1 (nds.filter fun r => decide (r.Holds v.c.1))).2 fun r => by rw [a2 r, List.mem_filter, decide_eq_true_eq]
    exact (pm.map Role.id).nodup_iff.2 (h.below.2.sublist ((List.filter_sublist).map _))
  obtain ⟨_, k1, -, k4⟩ := h.kids
  obtain ⟨s, G, g1, g2⟩ := t
  obtain ⟨⟨G', i1, i2, i3⟩, -⟩ := hits_spec (F := F) (D := D + 1) (v := v) (m := 16 * W.n) (by exact_mod_cast k1) R F.kids G g1 ndi fun r hr => (k4 r (sub r hr)).1
  have ev : (F.hitT b (D + 1) v).val = { F with kids := (F.hitsT (D + 1) v R F.kids).val, evs := (F.evs.push (D + 1) v.c.1).val } := by rw [hR]; rfl
  rw [ev]
  refine ⟨fun r => (s r).step F D v r, G', by dsimp only; rw [i1.lo_eq, i1.hi_eq]; exact i1, fun r hr' q => ?_⟩
  have hr' : r ∈ F.net.roles := hr'
  obtain ⟨⟨c, c1, c2⟩, c3⟩ := g2 r hr' q
  have i := (Pass.Nest.Ok.role h.tree r hr').1
  obtain ⟨n1, -⟩ := c2.step (F' := { F with kids := (F.hitsT (D + 1) v R F.kids).val, evs := (F.evs.push (D + 1) v.c.1).val }) ⟨rfl, rfl⟩ rfl rfl h1 hv i.1 i.2.2 (fun m hm => (h.dates.2 m).2 hm) (hr r hr')
  refine ⟨⟨_, ?_, n1⟩, ?_⟩
  · by_cases o : r.Holds v.c.1
    · rw [if_pos o, i3 r ((a2 r).2 ⟨hr', o⟩), c1]; rfl
    · rw [if_neg o, ← c1]
      refine i2 _ fun r' hr'' e => o ?_
      have : r' = r := List.inj_on_of_nodup_map h.below.2 (sub r' hr'') hr' (Int.ofNat_inj.1 e)
      rw [← this]; exact ((a2 r').1 hr'').2
  · dsimp only
    unfold Script.step
    split_ifs
    · exact c3.snoc ⟨fun _ _ e => by simp at e, fun _ e => by simp at e⟩
    · exact c3

/-- **The birth.** -/
theorem told_start {fx : Fix} {P E : ℕ} {J : Ind.Place} {n₀ n₁ c₀ c₁ : ℤ} {V Zs : List Point} {S : DynLIS.CubeBlock.K4.Snap} (H : Start W fx P E J n₀ n₁ V Zs S) (hW : W.Ok B)
    (hp : fx.N.S = p.S) (hk : ∀ X', (X' ≤ p.S ^ 2 ∨ 2 * fx.N.G * X' ≤ P) → p.Within X' k) (hκ : 1 ≤ κ₀ ∧ readC W.n ≤ κ₀) (hm : StrictMono T) (h0 : T 0 = J.D₀) (hE : E + 2 ≤ 8 * W.n) (h0M : 0 ≤ M) :
    FlankTold Z W p k κ₀ M (flankT (A := A) fx P J n₀ n₁ c₀ c₁ V S Zs).val T J.D₀ := by
  rw [flankT_val]
  obtain ⟨⟨G, g1, g2⟩, -⟩ := H.kids_spec (A := A) (c₀ := c₀) (c₁ := c₁) hW
  have ends : (kidsOf (A := A) fx P J n₀ n₁ c₀ c₁ V S Zs).val.lo = 0 ∧ (kidsOf (A := A) fx P J n₀ n₁ c₀ c₁ V S Zs).val.hi = 2 * (n₁ + 1 - n₀) + ((cutsOf fx P J Zs).length : ℕ) := ⟨g1.lo_eq, g1.hi_eq⟩
  refine ⟨fun r => fresh (coreOf (A := A) fx P J n₀ n₁ c₀ c₁ V S Zs) W Zs r, G, by dsimp only; rw [ends.1, ends.2]; exact g1, fun r r1 q => ⟨⟨_, by rw [g2 r r1, ite_eq_right (not_lt.2 q)], (H.core_kid hW hp hk hκ hm h0 hE r1 q).kids _⟩, fun c hc => ?_⟩⟩
  obtain rfl := List.mem_singleton.1 (show c ∈ [(J.D₀, Cmd.expose [])] from hc)
  refine ⟨fun _ _ e => by simp at e, fun L e => ?_⟩
  obtain rfl : ([] : List Shift) = L := by injection e
  exact ⟨fun x hx => absurd hx List.not_mem_nil, by show (0 : ℤ) ≤ _; positivity⟩

/-! ### An adoption -/

theorem steps_small {n : ℤ} {e i : ℤ} (h : |e| ≤ n ∧ |i| ≤ n) : ∀ (P : List Piece) (v : ℤ), |v| ≤ n → (∀ r ∈ P, |r.1| ≤ n ∧ |r.2.2| ≤ n) → ∀ x ∈ (stepsT e i v P).val, Sized (2 * n) (shiftN x)
  | [], _, _, _, x, hx => absurd hx List.not_mem_nil
  | r :: P, v, hv, hP, x, hx => by
    obtain ⟨r1, r2⟩ := hP r List.mem_cons_self
    have ih := steps_small h P r.2.2 r2 fun r hr => hP r (List.mem_cons_of_mem _ hr)
    simp only [stepsT, val_bind] at hx
    split_ifs at hx with c
    · exact ih x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨h1, h2⟩ := h
        rw [abs_le] at h1 h2 hv r1 r2
        refine sized_cons.2 ⟨?_, sized_cons.2 ⟨?_, sized_cons.2 ⟨?_, sized_cons.2 ⟨?_, sized_nil⟩⟩⟩⟩ <;> rw [abs_le] <;> constructor <;> (try dsimp only) <;> omega
      · exact ih x hx

theorem share_small {n : ℤ} (hn : 0 ≤ n) (he : |F.J.e| ≤ n) {V : ℤ → List (List Piece)} {I : List ℤ} (h : ∀ i ∈ I, |i| ≤ n ∧ ∀ L ∈ V i, ∀ r ∈ L, |r.1| ≤ n ∧ |r.2.2| ≤ n) (r : Role) : ∀ x ∈ Tall.share F V I r, Sized (2 * n) (shiftN x) := fun x hx => by
  obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨h1, h2⟩ := h i hi
  unfold Tall.part at hx
  split_ifs at hx
  · refine steps_small ⟨he, h1⟩ _ 0 (by simpa using hn) (fun y hy => ?_) x hx
    obtain ⟨m, hm⟩ : ∃ m, m = ((F.way i).roles.map Role.id).idxOf r.id := ⟨_, rfl⟩
    rw [← hm, List.getD_eq_getElem?_getD] at hy
    rcases o : (V i)[m]? with _ | L
    · rw [o] at hy; exact absurd hy List.not_mem_nil
    · rw [o] at hy; exact h2 L (List.mem_of_getElem? o) y hy
  · exact absurd hx List.not_mem_nil

/-- **An adoption.** -/
theorem told_adopt {K κ P Φ nn b : ℕ} {N N' : Ind.Num} (X : Moving Z W p k κ₀ B fan D K κ P Φ nn b F T T' N N') (hb : b = bits W.n) (t : FlankTold Z W p k κ₀ (2 * W.n) F T D) (hn : |F.n₀| ≤ W.n ∧ |F.n₁| ≤ W.n) (f : ℤ → Piece → Shift) (ix : List Shift → Steps RectIndex) :
    FlankTold Z W p k κ₀ (2 * W.n) (F.adoptT b D f ix).val T' D := by
  obtain ⟨v, tv, G, m1, m2, m3, -⟩ := X.profiles
  have si := since_last X.good
  obtain ⟨MV, hMV⟩ : ∃ MV, MV = F.movesT b (T F.log.size) D (names F) v.prof := ⟨_, rfl⟩
  rw [← hMV] at m1 m3
  obtain ⟨U, hU⟩ : ∃ U, U = F.finalT f ((names F).map fun i => (i, turns F b (T F.log.size) D i)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Ver, y = ⟨MV.val.1, U.val, some (ix U.val).val⟩ := ⟨_, rfl⟩
  have m1 : Table.Is F.n₀ F.n₁ y.prof G := by rw [hy]; exact m1
  obtain ⟨S, hS⟩ : ∃ S, S = F.sendsT ((names F).map fun i => (i, turns F b (T F.log.size) D i)) (Table.start F.kids.lo F.kids.hi).val := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = ({ F with log := (F.log.push D y).val } : Flank A).exposesT D S.val F.net.roles F.kids := ⟨_, rfl⟩
  have ro := (rolesT_spec F.net []).1
  rw [List.append_nil] at ro
  have ev : (F.adoptT b D f ix).val = { F with log := (F.log.push D y).val, kids := O.val } := by
    simp only [Flank.adoptT, val_bind, val_pure, tv, si, Flank.namesT]
    rw [show (countT (F.n₁ + 1 - F.n₀).toNat F.n₀).val = names F from rfl, ← hMV, m3, ← hU, ← hy, ro, ← hS, ← hO]
  rw [ev]
  obtain ⟨s, J, j1, j2⟩ := t
  rcases X.wide with hk | e
  · obtain ⟨GS, l1, l2, -, -⟩ := X.lists hk
    rw [← hS] at l1
    obtain ⟨J', g1, g2, -, -⟩ := X.groups m1 m2 hk l1 l2 j1 fun r hr q => (j2 r hr q).1
    rw [← hO] at g1
    refine ⟨renewed { F with log := (F.log.push D y).val } D GS s, J', by dsimp only; rw [g1.lo_eq, g1.hi_eq]; exact g1, fun r hr q => ?_⟩
    obtain ⟨x, x1, x2⟩ := (g2 r hr).2 q
    refine ⟨⟨x, x1, x2.kids _⟩, (j2 r hr q).2.snoc ⟨fun _ _ e => by simp at e, fun L e => ?_⟩⟩
    obtain rfl : got GS r = L := by injection e
    rw [l2]
    refine ⟨?_, ?_⟩
    swap
    · have ln : (names F).length ≤ W.n + 1 := by
        rw [show (names F).length = (F.n₁ + 1 - F.n₀).toNat from (countT_spec _ _).2.2.1]
        have := X.good.names; omega
      have ow : (F.J.own W (T F.log.size) D).length ≤ D := by
        unfold Ind.Place.own PaperText.Below.evsAt
        refine (List.length_filter_le _ _).trans ?_
        split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega
      refine (Int.ofNat_le.2 ((X.units hr).trans (Nat.mul_le_mul (List.countP_le_length.trans ln) (Nat.succ_le_succ (Nat.mul_le_mul_left 4 ow))))).trans ?_
      push_cast; exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have lab := X.good.place.1.labels
    refine share_small (by positivity) (by rw [abs_le]; omega) (fun i hi => ?_) r
    have hi' := X.mem_names.1 hi
    obtain ⟨n1, n2⟩ := hn
    rw [abs_le] at n1 n2
    have w := (X.own.ways i hi'.1 hi'.2).1
    have a := pass_small X.good X.truth.1 X.truth.2 X.kids hb hi' w
    have a' := pass_places X.good X.truth.1 X.truth.2 X.kids hb hi' w
    rw [si] at a a'
    exact ⟨by rw [abs_le]; omega, fun L hL r hr => ⟨a' L hL r hr, (a L hL).2 r hr⟩⟩
  · have oe : O.val = F.kids := by
      rw [hO]
      have : ∀ R : List Role, R = [] → (({ F with log := (F.log.push D y).val } : Flank A).exposesT D S.val R F.kids).val = F.kids := by rintro _ rfl; rfl
      exact this _ e
    exact ⟨s, J, by dsimp only; rw [oe]; exact j1, fun r hr => absurd (show r ∈ F.net.roles from hr) (by rw [e]; exact List.not_mem_nil)⟩

end RangeLIS.Curve.Size.High
