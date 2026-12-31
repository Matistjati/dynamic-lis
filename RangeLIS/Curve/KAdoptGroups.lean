import RangeLIS.Curve.KAdoptFlank

/-!
# D4, one adoption of one leg: the new version and the groups

**Paper:** `lem:high-step`.

* `Moving.profiles`: all profiles at the date `D`.
* `Moving.version`, `Moving.lent`: the flank with the new version lends right readers for all adoption dates; "Use the incident group's unchanged frozen family until **all** new profiles are available".
* `Moving.lists`: the new families; `Moving.groups`: every group has its new family, and the price of all is `≲ #roles + (incidences) (H + 1)`, (28).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Table tableGood vecGood)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D K κ P Φ nn b : ℕ} {F : Flank A} {T T' : ℕ → ℕ} {N N' : Num}

namespace Moving

theorem names_length (F : Flank A) : (names F).length = (F.n₁ + 1 - F.n₀).toNat := (countT_spec _ _).2.2.1

variable (M : Moving Z W p k κ₀ B fan D K κ P Φ nn b F T T' N N')
include M

/-- **All profiles at the date `D`.** -/
theorem profiles : ∃ v, F.log.top.val = some v ∧ ∃ G, Table.Is F.n₀ F.n₁ (F.movesT b (T F.log.size) D (names F) v.prof).val.1 G ∧ (∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ProfOk F W D i (G i)) ∧
    (F.movesT b (T F.log.size) D (names F) v.prof).val.2 = (names F).map (fun i => (i, turns F b (T F.log.size) D i)) ∧
      (F.movesT b (T F.log.size) D (names F) v.prof).cost ≤ (names F).length * ((F.net.width + F.m * fan + 1) * ((Pass.legGood.1.unit nn 0 + 4 * vecGood.1.unit W.n 0 + 2 * tableGood.1.unit W.n 0 + 13) * ((F.J.own W (T F.log.size) D).length + 1 + Φ))) + 1 := by
  obtain ⟨ver, lo, pr⟩ := M.own.prof
  obtain ⟨G, g1, g2⟩ := pr F.log.size le_rfl
  have lab := M.good.place.1.labels
  have nm := M.good.names
  obtain ⟨G', a1, a2, -, a4, a5⟩ := movesT_spec (n := W.n) (b := b) (π := T F.log.size) (t := D) (W := W) (F := F) (by omega) (by omega) nm.1 nm.2 (names F) (ver F.log.size).prof G M.nodup g1 fun i hi => by
    have hi' := M.mem_names.1 hi
    obtain ⟨r1, r2⟩ := M.runs hi
    exact ⟨hi', g2 i hi'.1 hi'.2, r1, r2⟩
  refine ⟨_, lo.top_val, G', a1, fun i h1 h2 => a2 i (M.mem_names.2 ⟨h1, h2⟩), a4, a5.trans (Nat.add_le_add_right ?_ _)⟩
  refine (List.sum_le_card_nsmul _ ((F.net.width + F.m * fan + 1) * ((Pass.legGood.1.unit nn 0 + 4 * vecGood.1.unit W.n 0 + 2 * tableGood.1.unit W.n 0 + 13) * ((F.J.own W (T F.log.size) D).length + 1 + Φ))) fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact M.move_cost hi

/-- The flank with the new version. -/
theorem version {y : Ver} {G : ℤ → Option (Array Stripe)} (hG : Table.Is F.n₀ F.n₁ y.prof G) (hP : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ProfOk F W D i (G i)) (Q : Table (Kid A)) : let F' : Flank A := { F with log := (F.log.push D y).val, kids := Q }
    F'.Own W N' P T' κ ∧ F'.log.size = F.log.size + 1 ∧ (∃ ver, F'.log.Is W.n T' ver) ∧ (F.log.push D y).cost ≤ Log.price.1.unit W.n 0 ∧
      ∀ m ≤ F'.log.size, ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ∀ c ∈ F.cuts i, ∀ x, (F.at_ i).2 ≤ x → x ≤ F.J.e → (F'.scoreT (T' m) c i x).val = F.kept W (T' m) c i x ∧ (F'.scoreT (T' m) c i x).cost ≤ κ₀ := by
  intro F'
  obtain ⟨a1, a2, a3, a4⟩ := Own.push M.own M.new.2.2 M.mono M.old M.new.1 hG hP Q
  refine ⟨a1, a2, a3, a4, fun m hm i i1 i2 c hc x x1 x2 => ?_⟩
  obtain ⟨b1, b2⟩ := Own.score M.good M.truth.1 M.small (F' := F') ⟨rfl, rfl, rfl, rfl⟩ (fun _ => rfl) a1 m hm i i1 i2 c hc x x1 x2
  exact ⟨b1, b2.trans M.read.1⟩

theorem geo : Geo F W (F.n₁ + 1 - F.n₀).toNat := ⟨M.good.place.1, ⟨M.good.names.1, M.good.names.2, by have := M.good.names.1; omega⟩, M.good.order, M.good.labels⟩

omit M in
/-- A group has at most `S` names: its first family was right. -/
theorem few {r : Role} {X : Kid A} {s : Script A} (h : X.Is Z W p k κ₀ F T D r s) : r.q + 1 - r.p ≤ p.S := by
  have m : T 0 ∈ s.starts s.cs.length := by rw [h.starts]; exact List.mem_map_of_mem (List.mem_range.2 (Nat.succ_pos _))
  unfold Script.starts at m
  obtain ⟨c, hc, -⟩ := List.mem_map.1 m
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
  have f := h.right.fam c (List.mem_of_mem_take h1) h2
  rw [h.place.2] at f
  exact f.few rfl

/-- A role with a name; both its cuts are cuts of the ways of its names. -/
theorem named {r : Role} (hr : r ∈ F.net.roles) (q : r.p ≤ r.q) : Named F r ∧ ∀ i, r.p ≤ i → i ≤ r.q → r ∈ F.net.route i ∧ r.x ∈ F.cuts i ∧ r.y ∈ F.cuts i := by
  have net := M.good.net M.truth.1 (le_refl D)
  obtain ⟨⟨q1, q2, q3⟩, q4, q5⟩ := Pass.Nest.Ok.role M.good.tree _ hr
  have on : ∀ i, r.p ≤ i → i ≤ r.q → r ∈ F.net.route i := fun i h1 h2 => (net.whole i (q4.trans h1) (h2.trans q5) r).2 ⟨hr, h1, h2⟩
  refine ⟨⟨⟨q4, q, q5⟩, ⟨q1, q2, q3⟩, fun i h1 h2 => linked_west (net.route i (q4.trans h1) (h2.trans q5)) r (on i h1 h2)⟩, fun i h1 h2 => ⟨on i h1 h2, ?_, List.mem_cons_of_mem _ (List.mem_map_of_mem (on i h1 h2))⟩⟩
  have li : Net.Linked (F.at_ i).1 (F.net.route i) F.J.b := net.route i (q4.trans h1) (h2.trans q5)
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem (on i h1 h2)
  have c := ((linked_cut li).1 j r (by rw [List.getElem?_eq_getElem hj, e])).1
  have hj' : j < (F.cuts i).length := by rw [F.cuts_length]; omega
  rw [← c]
  show (F.cuts i).getD j 0 ∈ _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact List.getElem_mem hj'

/-- **What the flank with the new version lends.** -/
theorem lent {y : Ver} {G : ℤ → Option (Array Stripe)} (hG : Table.Is F.n₀ F.n₁ y.prof G) (hP : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ProfOk F W D i (G i)) (Q : Table (Kid A)) {r : Role} (hr : r ∈ F.net.roles) (q : r.p ≤ r.q) :
    let F' : Flank A := { F with log := (F.log.push D y).val, kids := Q }
    ∀ m ≤ F'.log.size, (F'.lend r).Right (F.fam W r) W (F.spot r) κ₀ (T' m) := by
  intro F' m hm
  obtain ⟨-, -, -, -, sc⟩ := M.version hG hP Q
  obtain ⟨na, on⟩ := M.named hr q
  have g : Geo F' W (F.n₁ + 1 - F.n₀).toNat := ⟨M.geo.place, M.geo.names, M.geo.order, M.geo.labels⟩
  have na' : Named F' r := ⟨na.names, na.slots, na.west⟩
  exact g.lent M.truth.1 na' M.read.2 fun i h1 h2 c hc x x1 x2 => by
    obtain ⟨-, o1, o2⟩ := on i h1 h2
    refine sc m hm i (na.names.1.trans h1) (h2.trans na.names.2.2) c ?_ x x1 x2
    rcases hc with rfl | rfl
    · exact o1
    · exact o2

/-! ### The new families -/

theorem wide : F.kids.lo ≤ F.kids.hi ∨ F.net.roles = [] := by
  obtain ⟨G, -, -, h⟩ := M.good.kids
  cases e : F.net.roles with
  | nil => exact Or.inr rfl
  | cons r R => have := (h r (by rw [e]; exact List.mem_cons_self)).1; exact Or.inl (by omega)

/-- **The lists of all roles.** -/
theorem lists (hk : F.kids.lo ≤ F.kids.hi) : ∃ G, Table.Is F.kids.lo F.kids.hi (F.sendsT ((names F).map fun i => (i, turns F b (T F.log.size) D i)) (Table.start F.kids.lo F.kids.hi).val).val G ∧
    (∀ r, got G r = share F (turns F b (T F.log.size) D) (names F) r) ∧ (Table.start (α := List Shift) F.kids.lo F.kids.hi).cost ≤ tableGood.1.unit (16 * W.n) 0 ∧
      (F.sendsT ((names F).map fun i => (i, turns F b (T F.log.size) D i)) (Table.start F.kids.lo F.kids.hi).val).cost ≤ (names F).length * ((F.net.width + F.m * fan) * (4 * (F.J.own W (T F.log.size) D).length + 2 * tableGood.1.unit (16 * W.n) 0 + 5) + 2) + 1 := by
  obtain ⟨_, k1, -, k3⟩ := M.good.kids
  have net := M.good.net M.truth.1 (le_refl D)
  obtain ⟨⟨s1, s2⟩, -⟩ := tableGood.2 (List Shift) (16 * W.n) F.kids.lo F.kids.hi hk (by exact_mod_cast k1)
  obtain ⟨G, a1, a2, a3⟩ := sendsT_spec (F := F) (n := 16 * W.n) hk (by exact_mod_cast k1) (turns F b (T F.log.size) D) s1 (names F) fun i hi => by
    have hi' := M.mem_names.1 hi
    have se := M.sent hi
    rw [se.roles.1]
    exact ⟨fun r hr => (k3 r ((net.whole i hi'.1 hi'.2 r).1 hr).1).1, se.roles.2, by rw [se.length]; exact Nat.le_succ _⟩
  refine ⟨G, a1, fun r => by rw [a2 r]; exact List.append_nil _, s2, a3.trans (Nat.add_le_add_right ?_ _)⟩
  refine (List.sum_le_card_nsmul _ ((F.net.width + F.m * fan) * (4 * (F.J.own W (T F.log.size) D).length + 2 * tableGood.1.unit (16 * W.n) 0 + 5) + 2) fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact M.toll_cost hi _

open Classical in
/-- The incidences of a role. -/
theorem units {r : Role} (hr : r ∈ F.net.roles) : unitsOf (share F (turns F b (T F.log.size) D) (names F) r) ≤ ((names F).countP fun i => decide (r ∈ F.net.route i)) * (4 * (F.J.own W (T F.log.size) D).length + 1) := by
  have net := M.good.net M.truth.1 (le_refl D)
  refine (share_units (r := r) (names F) (fun i hi h => ?_) fun i hi => M.sent hi).trans (le_of_eq (by congr!))
  have hi' := M.mem_names.1 hi
  obtain ⟨r', h1, h2⟩ := List.mem_map.1 h
  rwa [← List.inj_on_of_nodup_map M.good.below.2 ((net.whole i hi'.1 hi'.2 r').1 h1).1 hr h2]

open Classical in
/-- **All groups with their new families.**  `s r`: any true lives of the groups. -/
theorem groups {y : Ver} {G : ℤ → Option (Array Stripe)} (hG : Table.Is F.n₀ F.n₁ y.prof G) (hP : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ProfOk F W D i (G i)) {S : Table (List Shift)} {GS : ℤ → Option (List Shift)} (hk : F.kids.lo ≤ F.kids.hi) (hS : Table.Is F.kids.lo F.kids.hi S GS)
    (hg : ∀ r, got GS r = share F (turns F b (T F.log.size) D) (names F) r) {J : ℤ → Option (Kid A)} (hJ : Table.Is F.kids.lo F.kids.hi F.kids J) {s : Role → Script A} (hs : ∀ r ∈ F.net.roles, r.p ≤ r.q → ∃ X, J r.id = some X ∧ X.Is Z W p k κ₀ F T D r (s r)) :
    let F' : Flank A := { F with log := (F.log.push D y).val }
    let o := F'.exposesT D S F.net.roles F.kids
    ∃ J', Table.Is F.kids.lo F.kids.hi o.val J' ∧ (∀ r ∈ F.net.roles, (r.q < r.p → J' r.id = none) ∧ (r.p ≤ r.q → ∃ X, J' r.id = some X ∧ X.Is Z W p k κ₀ F' T' D r (renewed F' D GS s r))) ∧
      (∀ r ∈ F.net.roles, r.p ≤ r.q → (renewed F' D GS s r).spent W.seed = (s r).spent W.seed) ∧
      o.cost ≤ F.net.roles.length * (3 * tableGood.1.unit (16 * W.n) 0 + 1 + K) + K * (4 * (F.J.own W (T F.log.size) D).length + 2) * ((names F).map fun i => (F.net.route i).length).sum + 1 := by
  intro F' o
  obtain ⟨J₀, k1, k2, k3⟩ := M.good.kids
  have net := M.good.net M.truth.1 (le_refl D)
  obtain ⟨-, size, -, -, -⟩ := M.version hG hP F.kids
  obtain ⟨_, lo⟩ := M.good.log
  have one := fun (r : Role) (hr : r ∈ F.net.roles) (q : r.p ≤ r.q) (X : Kid A) (hX : X.Is Z W p k κ₀ F T D r (s r)) =>
    have na := (M.named hr q).1
    have on := (M.named hr q).2
    expose_role (F := F) (F' := F') (T' := T') (N := N) (K := K) (B := B) (G := GS) M.kids M.truth.1 M.truth.2 hX ⟨rfl, rfl⟩ size M.old M.new.1 (fun m hm => (lo.mono.monotone hm).trans_lt M.new.2.1) (M.lent hG hP F.kids hr q) (let o := M.geo.fam_ok M.truth.1 na D; ⟨o.names, fun _ => few hX, o.whole, o.clip, o.rises, o.steps, o.small⟩) (fun i x f => by
      have i1 : r.p ≤ i := f.1.1
      have i2 : i ≤ r.q := Int.lt_add_one_iff.1 f.1.2
      have x2 : x ≤ F.J.e := Int.lt_add_one_iff.1 f.2.2
      have mi : i ∈ names F := M.mem_names.2 ⟨na.names.1.trans i1, i2.trans na.names.2.2⟩
      have l := share_line (x := x) (names F) M.nodup (fun i hi => M.sent hi) mi (on i i1 i2).1 f.2.1 x2
      rw [hg, l]
      show F.kept W D r.x i x = F.kept W (T F.log.size) r.x i x + (F.kept W D r.x i x - F.kept W (T F.log.size) r.x i x)
      ring)
  obtain ⟨J', a1, a2, -, a4⟩ := exposesT_spec (F' := F') (T' := T') (Z := Z) (W := W) (p := p) (k := k) (κ₀ := κ₀) (D := D) (s := s) (P := fun r => K * (1 + Role.many r + unitsOf (got GS r))) (n := 16 * W.n) hk (by exact_mod_cast k1) hS F.net.roles F.kids J hJ M.good.below.2 fun r hr =>
    ⟨(k3 r hr).1, fun q => by rw [table_eq hJ k2 (k3 r hr).1.1 (k3 r hr).1.2]; exact (k3 r hr).2.1 q, fun q => by
      obtain ⟨X, x1, x2⟩ := hs r hr q
      obtain ⟨c1, -, c3⟩ := one r hr q X x2
      exact ⟨X, x1, c1, c3⟩⟩
  refine ⟨J', a1, a2, fun r hr q => by obtain ⟨X, -, x2⟩ := hs r hr q; exact (one r hr q X x2).2.1, a4.trans (Nat.add_le_add_right ?_ _)⟩
  have inc : (F.net.roles.map fun r => (names F).countP fun i => decide (r ∈ F.net.route i)).sum = ((names F).map fun i => (F.net.route i).length).sum := by
   convert incidences (route := F.net.route) (M.good.below.2.of_map _) (names F) fun i hi => by
    have hi' := M.mem_names.1 hi
    exact ⟨(M.sent hi).roles.2.of_map _, fun r hr => ((net.whole i hi'.1 hi'.2 r).1 hr).1⟩
  rw [← inc]
  set c : Role → ℕ := fun r => (names F).countP fun i => decide (r ∈ F.net.route i) with hc
  set H := (F.J.own W (T F.log.size) D).length
  have e : ∀ L : List Role, L.length * (3 * tableGood.1.unit (16 * W.n) 0 + 1 + K) + K * (4 * H + 2) * (L.map c).sum = (L.map fun r => (3 * tableGood.1.unit (16 * W.n) 0 + 1 + K) + K * (4 * H + 2) * c r).sum := fun L => by
    induction L with
    | nil => simp
    | cons r L ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih, List.length_cons]; ring
  rw [e]
  refine List.sum_le_sum fun r hr => ?_
  split_ifs with q
  · obtain ⟨na, on⟩ := M.named hr q
    have u := M.units hr
    rw [← hg] at u
    have m : Role.many r ≤ c r := many_le (roles := fun i => r ∈ F.net.route i) fun i h1 h2 => ⟨M.mem_names.2 ⟨na.names.1.trans h1, h2.trans na.names.2.2⟩, (on i h1 h2).1⟩
    have : K * (1 + Role.many r + unitsOf (got GS r)) ≤ K + K * (4 * H + 2) * c r := by
      calc _ ≤ K * (1 + c r + c r * (4 * H + 1)) := Nat.mul_le_mul_left _ (by have : unitsOf (got GS r) ≤ c r * (4 * H + 1) := u; omega)
        _ = _ := by ring
    omega
  · omega

end Moving

end RangeLIS.Curve.Ind.Tall
