import RangeLIS.Curve.KAdoptGroups
import RangeLIS.Curve.KGrabDates

/-!
# D4, one adoption of one leg: **`Moving.adopt`**

**Paper:** `lem:high-step`.

The state after `Flank.adoptT` is right at the date `D` with one more version, what the groups have cost before has not changed, and the price is `adoptC · (names (ℓ + 1) + #roles + 1) (H + 1 + Φ)` with the index `ix` besides.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Table tableGood vecGood)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D K κ P Φ nn b : ℕ} {F : Flank A} {T T' : ℕ → ℕ} {N N' : Num}

theorem start_cost {α : Type} {lo hi : ℤ} {n : ℕ} (h : hi - lo ≤ n) : (Table.start (α := α) lo hi).cost ≤ tableGood.1.unit n 0 := by
  have e : (Table.start (α := α) lo hi).cost = (Table.start (α := α) 0 ((hi - lo).toNat : ℤ)).cost := by
    simp only [Table.start, cost_bind, cost_pure, sub_zero, Int.toNat_natCast]
  rw [e]
  exact (tableGood.2 α n 0 ((hi - lo).toNat : ℤ) (by omega) (by omega)).1.2

/-- Without a role no list is written. -/
theorem sends_none (V : ℤ → List (List Piece)) (S : Table (List Shift)) : ∀ I : List ℤ, (∀ i ∈ I, (F.way i).roles = []) → (F.sendsT (I.map fun i => (i, V i)) S).cost = 2 * I.length + 1
  | [], _ => rfl
  | i :: I, h => by
    have ih := sends_none V S I fun i hi => h i (List.mem_cons_of_mem _ hi)
    have e : ∀ (L : List (List Piece)) (S : Table (List Shift)), (sendT F.J.e i [] L S).cost = 1 := fun L _ => by cases L <;> rfl
    simp only [List.map_cons, Flank.sendsT, cost_bind, cost_tick, h i List.mem_cons_self, e, ih, List.length_cons]
    omega

namespace Moving
variable (M : Moving Z W p k κ₀ B fan D K κ P Φ nn b F T T' N N')
include M

/-- The names of the groups after the adoption, also for a leg without a role. -/
theorem told {y : Ver} {G : ℤ → Option (Array Stripe)} (hG : Table.Is F.n₀ F.n₁ y.prof G) (hP : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ProfOk F W D i (G i)) {J : ℤ → Option (Kid A)} (hJ : Table.Is F.kids.lo F.kids.hi F.kids J) {s : Role → Script A}
    (hs : ∀ r ∈ F.net.roles, r.p ≤ r.q → ∃ X, J r.id = some X ∧ X.Is Z W p k κ₀ F T D r (s r)) :
    let F' : Flank A := { F with log := (F.log.push D y).val }
    let S := F.sendsT ((names F).map fun i => (i, turns F b (T F.log.size) D i)) (Table.start F.kids.lo F.kids.hi).val
    let o := F'.exposesT D S.val F.net.roles F.kids
    ∃ GS J', Table.Is F.kids.lo F.kids.hi o.val J' ∧ (∀ r ∈ F.net.roles, (r.q < r.p → J' r.id = none) ∧ (r.p ≤ r.q → ∃ X, J' r.id = some X ∧ X.Is Z W p k κ₀ F' T' D r (renewed F' D GS s r))) ∧
      (∀ r ∈ F.net.roles, r.p ≤ r.q → (renewed F' D GS s r).spent W.seed = (s r).spent W.seed) ∧ (Table.start (α := List Shift) F.kids.lo F.kids.hi).cost ≤ tableGood.1.unit (16 * W.n) 0 ∧
      S.cost ≤ (names F).length * ((F.net.width + F.m * fan) * (4 * (F.J.own W (T F.log.size) D).length + 2 * tableGood.1.unit (16 * W.n) 0 + 5) + 2) + 1 ∧
      o.cost ≤ F.net.roles.length * (3 * tableGood.1.unit (16 * W.n) 0 + 1 + K) + K * (4 * (F.J.own W (T F.log.size) D).length + 2) * ((names F).map fun i => (F.net.route i).length).sum + 1 := by
  intro F' S o
  have k1 : F.kids.hi - F.kids.lo ≤ 16 * W.n := by obtain ⟨_, k1, -⟩ := M.good.kids; exact k1
  rcases M.wide with hk | e
  · obtain ⟨GS, l1, l2, l3, l4⟩ := M.lists hk
    obtain ⟨J', g1, g2, g3, g4⟩ := M.groups hG hP hk l1 l2 hJ hs
    exact ⟨GS, J', g1, g2, g3, l3, l4, g4⟩
  · have ro : ∀ i ∈ names F, (F.way i).roles = [] := fun i hi => by
      have hi' := M.mem_names.1 hi
      have net := M.good.net M.truth.1 (le_refl D)
      rw [(M.sent hi).roles.1]
      refine List.eq_nil_iff_forall_not_mem.2 fun r hr => ?_
      have := ((net.whole i hi'.1 hi'.2 r).1 hr).1
      rw [show (Pass.Nest.net (F.field W D D) F.J.b F.n₀ F.n₁ F.net).roles = F.net.roles from rfl, e] at this
      exact List.not_mem_nil this
    have oe : o = F'.exposesT D S.val [] F.kids := by show F'.exposesT D S.val F.net.roles F.kids = _; rw [e]
    refine ⟨fun _ => none, J, by rw [oe]; exact hJ, fun r hr => absurd (e ▸ hr) List.not_mem_nil, fun r hr => absurd (e ▸ hr) List.not_mem_nil, start_cost (by exact_mod_cast k1), ?_, ?_⟩
    · show (F.sendsT _ _).cost ≤ _
      rw [sends_none _ _ _ ro, Nat.mul_add]; omega
    · rw [oe]; exact Nat.le_add_left 1 _

/-- **One adoption of one leg.** -/
theorem adopt {f : ℤ → Piece → Shift} {s₀ h₀ : ℤ → ℤ} (tu : Turned f s₀ h₀) (ix : List Shift → Steps RectIndex) : let x := F.adoptT b D f ix
    ∃ y Q, x.val = { F with log := (F.log.push D y).val, kids := Q } ∧ x.val.Good Z W p k κ₀ B fan T' D ∧ x.val.Own W N' P T' κ ∧ (∀ X, F.Bill Z W p k κ₀ T D X → x.val.Bill Z W p k κ₀ T' D X) ∧ y.index = some (ix y.V).val ∧
      ((∀ v ∈ y.V, (∃ i, (F.n₀ ≤ i ∧ i ≤ F.n₁) ∧ v.1 = s₀ i) ∧ v.2.1 ≤ v.2.2.1) ∧ y.V.length ≤ (names F).length * (2 * (F.J.own W (T F.log.size) D).length + 1) ∧
        ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ∀ c, F.c₀ ≤ c → c ≤ F.c₁ → c ≤ F.J.e → nameLine y.V (s₀ i) (h₀ c) = if (F.at_ i).2 ≤ c then F.kept W D F.J.b i c - F.kept W (T F.log.size) F.J.b i c else 0) ∧
      x.cost ≤ (ix y.V).cost + adoptC B W.n nn K * (((names F).length * (F.net.width + F.m * fan + 1) + F.net.roles.length + 1) * ((F.J.own W (T F.log.size) D).length + 1 + Φ)) := by
  intro x
  obtain ⟨v, tv, G, m1, m2, m3, m4⟩ := M.profiles
  obtain ⟨MV, hMV⟩ : ∃ MV, MV = F.movesT b (T F.log.size) D (names F) v.prof := ⟨_, rfl⟩
  rw [← hMV] at m1 m3 m4
  obtain ⟨V, hV⟩ : ∃ V, V = F.finalT f ((names F).map fun i => (i, turns F b (T F.log.size) D i)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Ver, y = ⟨MV.val.1, V.val, some (ix V.val).val⟩ := ⟨_, rfl⟩
  have m1 : Table.Is F.n₀ F.n₁ y.prof G := by rw [hy]; exact m1
  obtain ⟨si, si2⟩ : (F.sinceT D).val = T F.log.size ∧ (F.sinceT D).cost ≤ 2 * Log.price.1.unit W.n 0 := by
    obtain ⟨m, w, -, a, b⟩ := M.good.since M.good.place.2.1 (le_refl D)
    obtain ⟨_, lo⟩ := M.good.log
    have : m = F.log.size := by
      by_contra c
      have h1 := w.until_ (by have := w.le; omega)
      have h2 := lo.mono.monotone (show m + 1 ≤ F.log.size by have := w.le; omega)
      have := M.new.2.1
      omega
    rw [this] at a; exact ⟨a, b⟩
  obtain ⟨S, hS⟩ : ∃ S, S = F.sendsT ((names F).map fun i => (i, turns F b (T F.log.size) D i)) (Table.start F.kids.lo F.kids.hi).val := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = ({ F with log := (F.log.push D y).val } : Flank A).exposesT D S.val F.net.roles F.kids := ⟨_, rfl⟩
  obtain ⟨ro, ro2⟩ := rolesT_spec F.net []
  rw [List.append_nil] at ro
  have ev : x.val = { F with log := (F.log.push D y).val, kids := O.val } := by
    show (F.adoptT b D f ix).val = _
    simp only [Flank.adoptT, val_bind, val_pure, tv, si, Flank.namesT]
    rw [show (countT (F.n₁ + 1 - F.n₀).toNat F.n₀).val = names F from rfl, ← hMV, m3, ← hV, ← hy, ro, ← hS, ← hO]
  have ec : x.cost = F.log.top.cost + ((F.sinceT D).cost + (F.namesT.cost + (MV.cost + (V.cost + ((ix V.val).cost + ((F.log.push D y).cost + ((rolesT F.net []).cost + ((Table.start (α := List Shift) F.kids.lo F.kids.hi).cost + (S.cost + O.cost))))))))) := by
    show (F.adoptT b D f ix).cost = _
    simp only [Flank.adoptT, cost_bind, val_bind, cost_pure, tv, si, Flank.namesT, Nat.add_zero]
    rw [show (countT (F.n₁ + 1 - F.n₀).toNat F.n₀).val = names F from rfl, ← hMV, m3, ← hV, ← hy, ro, ← hS, ← hO]
  obtain ⟨o1, o2, o3, o4, o5⟩ := M.version m1 m2 O.val
  have h := M.good
  have old0 : T' 0 = T 0 := M.old 0 (Nat.zero_le _)
  -- the changes at the last cut
  have fin := finalT_spec (F := F) tu M.exits (V := turns F b (T F.log.size) D) (g := fun i x => F.kept W D F.J.b i x - F.kept W (T F.log.size) F.J.b i x) (H := (F.J.own W (T F.log.size) D).length) (M := F.net.width + F.m * fan + 1) (names F) M.nodup fun i hi => by
    obtain ⟨a1, a2, -⟩ := M.pass hi
    have l := F.cuts_length i
    have len := Pass.Nest.route_length F.net h.below.1 i
    obtain ⟨b1, b2⟩ := a2 ((F.cuts i).length - 1) (by omega)
    rw [(h.cuts_up M.truth.1 (M.mem_names.1 hi)).2] at b1
    rw [a1]
    exact ⟨by omega, by omega, b1.1, b2⟩
  rw [← hV] at fin
  obtain ⟨f1, f2, f3, -, f5⟩ := fin
  have yV : y.V = V.val := by rw [hy]
  refine ⟨y, O.val, ev, ?_, by rw [ev]; exact o1, fun X hX => ?_, by rw [hy], ⟨fun u hu => ?_, by rw [yV]; exact f2, fun i i1 i2 c c1 c2 c3 => ?_⟩, ?_⟩
  · -- the state
    obtain ⟨J, k1, k2, k3⟩ := h.kids
    have : ∀ r : Role, ∃ s : Script A, r ∈ F.net.roles → r.p ≤ r.q → ∃ X, J r.id = some X ∧ X.Is Z W p k κ₀ F T D r s := fun r => by
      by_cases a : r ∈ F.net.roles ∧ r.p ≤ r.q
      · obtain ⟨X, s, e⟩ := (k3 r a.1).2.2 a.2; exact ⟨s, fun _ _ => ⟨X, e⟩⟩
      · exact ⟨⟨F.J, F.fam W r, fun _ => F.lend r, [], [], 0⟩, fun b c => absurd ⟨b, c⟩ a⟩
    choose s hs using this
    obtain ⟨GS, J', t1, t2, -⟩ := M.told m1 m2 k2 hs
    rw [← hS, ← hO] at t1
    have kids : ∃ G, O.val.hi - O.val.lo ≤ 16 * W.n ∧ Table.Is O.val.lo O.val.hi O.val G ∧ ∀ r ∈ F.net.roles, (O.val.lo ≤ r.id ∧ (r.id : ℤ) ≤ O.val.hi) ∧ (r.q < r.p → G r.id = none) ∧
        (r.p ≤ r.q → ∃ K s, G r.id = some K ∧ K.Is Z W p k κ₀ ({ F with log := (F.log.push D y).val, kids := O.val } : Flank A) T' D r s) := by
      rw [t1.lo_eq, t1.hi_eq]
      refine ⟨J', k1, t1, fun r hr => ⟨(k3 r hr).1, (t2 r hr).1, fun q => ?_⟩⟩
      obtain ⟨X, x1, x2⟩ := (t2 r hr).2 q
      exact ⟨X, _, x1, ⟨x2.role, x2.place, x2.now, x2.right, x2.state, x2.starts, x2.lent, x2.rank⟩⟩
    rw [ev]
    refine ⟨h.place, h.names, h.order, h.labels, h.tree, h.below, h.sizes, o3, ⟨old0.trans h.dates.1, fun i => ?_⟩, h.evs, o5, kids⟩
    show T' i ≤ D ↔ i ≤ (F.log.push D y).val.size
    rw [show (F.log.push D y).val.size = F.log.size + 1 from o2, ← M.mono.le_iff_le (a := i), M.new.1]
  · -- the bill
    obtain ⟨s, ⟨J, k2, k3⟩, hX⟩ := hX
    obtain ⟨GS, J', t1, t2, t3, -⟩ := M.told m1 m2 k2 k3
    rw [← hS, ← hO] at t1
    rw [ev]
    refine ⟨renewed { F with log := (F.log.push D y).val } D GS s, ⟨J', ?_, fun r hr q => ?_⟩, ?_⟩
    · show Table.Is O.val.lo O.val.hi O.val J'; rw [t1.lo_eq, t1.hi_eq]; exact t1
    · obtain ⟨X, x1, x2⟩ := (t2 r hr).2 q
      exact ⟨X, x1, ⟨x2.role, x2.place, x2.now, x2.right, x2.state, x2.starts, x2.lent, x2.rank⟩⟩
    · rw [hX]
      refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
      obtain ⟨hr, q⟩ := List.mem_filter.1 hr
      exact (t3 r hr (of_decide_eq_true q)).symm
  · rw [yV] at hu
    obtain ⟨⟨i, a, b⟩, c⟩ := f1 u hu
    exact ⟨⟨i, M.mem_names.1 a, b⟩, c⟩
  · rw [yV]; exact f3 i (M.mem_names.2 ⟨i1, i2⟩) c c1 c2 c3
  · -- the price
    obtain ⟨J, k1, k2, k3⟩ := h.kids
    have : ∀ r : Role, ∃ s : Script A, r ∈ F.net.roles → r.p ≤ r.q → ∃ X, J r.id = some X ∧ X.Is Z W p k κ₀ F T D r s := fun r => by
      by_cases a : r ∈ F.net.roles ∧ r.p ≤ r.q
      · obtain ⟨X, s, e⟩ := (k3 r a.1).2.2 a.2; exact ⟨s, fun _ _ => ⟨X, e⟩⟩
      · exact ⟨⟨F.J, F.fam W r, fun _ => F.lend r, [], [], 0⟩, fun b c => absurd ⟨b, c⟩ a⟩
    choose s hs using this
    obtain ⟨GS, J', -, -, -, t4, t5, t6⟩ := M.told m1 m2 k2 hs
    rw [← hS] at t5
    rw [← hS, ← hO] at t6
    have top : F.log.top.cost ≤ Log.price.1.unit W.n 0 := by
      obtain ⟨ver, lo⟩ := h.log
      obtain ⟨-, g, -⟩ := (Log.price.2 Ver W.n).2 F.log T ver lo
      simp only [Log.top, cost_bind, cost_pure, Nat.add_zero]; exact (g F.log.size le_rfl).2
    have nc : F.namesT.cost = (names F).length + 1 := by rw [names_length]; exact (countT_spec _ _).2.2.2
    have inc : ((names F).map fun i => (F.net.route i).length).sum ≤ (names F).length * (F.net.width + F.m * fan) := by
      refine (List.sum_le_card_nsmul _ (F.net.width + F.m * fan) fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact Pass.Nest.route_length F.net h.below.1 i
    have sum := adopt_sum (B := B) (n := W.n) (nn := nn) (K := K) (ℓ := F.net.width + F.m * fan) (H := (F.J.own W (T F.log.size) D).length) (Φ := Φ) (N := (names F).length) (R := F.net.roles.length) (m := F.m)
      (a₁ := F.log.top.cost + (F.sinceT D).cost + (F.log.push D y).cost) (a₂ := F.namesT.cost) (a₃ := MV.cost) (a₄ := V.cost) (a₅ := (rolesT F.net []).cost) (a₆ := (Table.start (α := List Shift) F.kids.lo F.kids.hi).cost) (a₇ := S.cost) (a₈ := O.cost - 1) (a₉ := 1)
      h.sizes.1.2 inc (by omega) nc.le m4 f5 ro2 t4 t5 (by omega) (by omega)
    rw [ec, yV]
    omega

end Moving

end RangeLIS.Curve.Ind.Tall
