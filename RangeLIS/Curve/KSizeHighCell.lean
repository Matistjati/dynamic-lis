import RangeLIS.Curve.KSizeHighTold

/-!
# The size of the stored numbers, high cells 10: a layer is in

**Paper:** `sec:formal`, "The size of the numbers".

From the invariant of the cell (`Flank.Good`, `Flank.Own`, `Layer.Good`) and what is stored (`Kept`, `LayKept`) follow the predicates `flankIn`, `layerIn`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.Curve.Net (Role)
open RangeLIS.BelowHalf.Store (tableGood)

variable {A : Maker} {F : Flank A} {L : Tall.Layer A} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ b κ D v t t' fan P : ℕ} {T : ℕ → ℕ} {N : Ind.Num} {I : Ind.Place} {q : Plot} {B M : ℤ} {Q : A.State → Prop}

/-- The names of every role are next to those of the tree. -/
theorem role_ends {X : Pass.Field} : ∀ {h : ℕ} {N : Pass.Nest h} {w y lo hi : ℤ}, N.Ok X w y lo hi → lo ≤ hi + 1 → ∀ r ∈ N.roles, r.p ≤ hi + 1 ∧ lo - 1 ≤ r.q
  | _, .zero, _, _, _, _, _, _, r, hr => by simp [Pass.Nest.roles] at hr
  | _, .row w' g cut a n₁ id kid, w, y, lo, hi, h, hl, r, hr => by
    obtain ⟨⟨-, -, rfl, rfl, -, h0⟩, h3, h4⟩ := h
    have up : ∀ k ≤ g, a k ≤ n₁ + 1 := fun k => by
      induction k with
      | zero => exact fun _ => h0
      | succ k ih => intro hk; exact (h3 k (by omega)).2.trans (ih (by omega))
    have down : ∀ j k, k + j = g → a g ≤ a k := fun j => by
      induction j with
      | zero => intro k hk; rw [← hk]; exact le_rfl
      | succ j ih => intro k hk; exact (ih (k + 1) (by omega)).trans (h3 k (by omega)).2
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
      exact ⟨up k (List.mem_range.1 hk).le, by show a g - 1 ≤ n₁; omega⟩
    · obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
      have hk : k ≤ g := by have := List.mem_range.1 hk; omega
      have low := down (g - k) k (by omega)
      cases k with
      | zero => have := role_ends (h4 0 hk) (show a 0 ≤ n₁ + 1 from h0) r hr
                change r.p ≤ n₁ + 1 ∧ _ at this; omega
      | succ k =>
        have s := (h3 k (by omega)).2
        have := role_ends (h4 (k + 1) hk) (show a (k + 1) ≤ a k - 1 + 1 by omega) r hr
        have u := up k (by omega)
        change r.p ≤ a k - 1 + 1 ∧ _ at this; omega

/-- Each tree goes from left to right. -/
theorem nest_le {X : Pass.Field} : ∀ {h : ℕ} {N : Pass.Nest h} {w y lo hi : ℤ}, N.Ok X w y lo hi → w ≤ y
  | _, .zero, _, _, _, _, h => h.1
  | _, .row w' g cut a n₁ id kid, w, y, lo, hi, h => by
    obtain ⟨⟨-, e, -⟩, h3, h4⟩ := h
    have up : ∀ k ≤ g, cut 0 ≤ cut k := fun k => by
      induction k with
      | zero => exact fun _ => le_rfl
      | succ k ih => intro hk; exact (ih (by omega)).trans (h3 k (by omega)).1.le
    have a : w ≤ cut 0 := nest_le (h4 0 (Nat.zero_le g))
    have := up g le_rfl
    omega

/-- **A right starting tree is in**: slots, sources and widths by its order, the names of the groups as said. -/
theorem nest_in {X : Pass.Field} {C : ℤ} {f : ℕ} (hf : (f : ℤ) ≤ C) : ∀ {h : ℕ} {N : Pass.Nest h} {w y lo hi : ℤ}, N.Ok X w y lo hi → (N.width : ℤ) ≤ C → N.Below f → (∀ r ∈ N.roles, (r.id : ℤ) ≤ C) →
    -C ≤ w → y ≤ C → -C ≤ lo → hi + 1 ≤ C → nestIn C N
  | _, .zero, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, .row w' g cut a n₁ id kid, w, y, lo, hi, h, hg, hb, hr, c1, c2, c3, c4 => by
    have hwy := nest_le h
    obtain ⟨⟨rfl, rfl, rfl, rfl, hl, h0⟩, h3, h4⟩ := h
    have up : ∀ k ≤ g, a k ≤ n₁ + 1 ∧ w' ≤ cut k := fun k => by
      induction k with
      | zero => exact fun _ => ⟨h0, nest_le (h4 0 (Nat.zero_le g))⟩
      | succ k ih => intro hk; have := ih (by omega); have := h3 k (by omega); omega
    have down : ∀ j k, k + j = g → a g ≤ a k ∧ cut k ≤ cut g := fun j => by
      induction j with
      | zero => intro k hk; rw [← hk]; exact ⟨le_rfl, le_rfl⟩
      | succ j ih => intro k hk; have := ih (k + 1) (by omega); have := h3 k (by omega); omega
    refine nestIn_row.2 ⟨⟨by rw [abs_le]; omega, hg, by rw [abs_le]; omega⟩, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · have := up k hk; have := down (g - k) k (by omega)
      constructor <;> rw [abs_le] <;> omega
    · exact hr (Pass.roleOf cut a n₁ id k) (List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
    · have t : (kid k).Tight f := hb k hk
      have t' : (kid k).width ≤ f ∧ (kid k).Below f := by
        revert t
        cases kid k with
        | zero => exact fun _ => ⟨Nat.zero_le _, trivial⟩
        | row _ g' _ _ _ _ _ => exact fun t => ⟨show g' ≤ f by have := t.1; omega, t.2.2⟩
      have low := down (g - k) k (by omega)
      refine nest_in hf (h4 k hk) (by have := t'.1; omega) t'.2 (fun r h => hr r (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), h⟩))) ?_ (by omega) (by omega) ?_
      · cases k with
        | zero => exact c1
        | succ k => have := (up k (by omega)).2; show -C ≤ cut k; omega
      · cases k with
        | zero => exact c4
        | succ k => have := (up k (by omega)).1; show a k - 1 + 1 ≤ C; omega

/-- **A leg is in.** -/
theorem flank_in (R : Room W.n B) (hW : W.Ok b) (g : F.Good Z W p k κ₀ b fan T D) (o : F.Own W N P T κ) (h : Kept B W.n (grow W.n) t F) (hn : (|F.n₀| ≤ W.n ∧ |F.n₁| ≤ W.n) ∧ |F.c₀| ≤ W.n ∧ |F.c₁| ≤ W.n) (hB : B ≤ M) (hm : (b : ℤ) + 1 ≤ M) (hf : (fan : ℤ) ≤ M)
    (ht : (t : ℤ) + W.n ≤ t' ∧ (t' : ℤ) ≤ M) (hD : D ≤ t) (tl : FlankTold Z W p k κ₀ (2 * W.n) F T D)
    (hQ : ∀ s : Script A, s.Right Z W p.S κ₀ → s.I.Rank W p k s.now → s.now = D → Quiet (2 * W.n) s → (|s.φ.n₀| ≤ M ∧ |s.φ.n₁| ≤ M) → Q (s.play W.seed s.cs.length)) : flankIn Q M t' F := by
  obtain ⟨r1, -, -⟩ := R.facts
  have hX := hW.pos.2
  have sl := g.place.1.slab
  have lab := g.place.1.labels
  have nm := g.names
  obtain ⟨n1, n2⟩ := hn
  have a0 := abs_le.1 n1.1
  have a1 := abs_le.1 n1.2
  obtain ⟨G, w1, w2, w3⟩ := g.kids
  have hi : F.kids.hi ≤ 16 * W.n := by have := h.kids.1.1; omega
  have ab : ∀ x : ℤ, -(12 * (W.n : ℤ) + 2) ≤ x → x ≤ 16 * W.n + 2 → |x| ≤ M := fun x h1 h2 => by rw [abs_le]; omega
  have roles : ∀ r ∈ F.net.roles, roleIn M r := fun r hr => by
    obtain ⟨⟨x1, x2, x3⟩, x4, x5⟩ := Pass.Nest.Ok.role g.tree r hr
    obtain ⟨y1, y2⟩ := role_ends g.tree (by omega) r hr
    exact ⟨by have := (w3 r hr).1.2; omega, ⟨ab _ (by omega) (by omega), ab _ (by omega) (by omega)⟩, ab _ (by omega) (by omega), ab _ (by omega) (by omega)⟩
  obtain ⟨_, l1⟩ := g.log
  obtain ⟨_, _, l2, -⟩ := g.evs
  have big : ∀ {x : ℤ}, |x| ≤ B → |x| ≤ M := fun hx => hx.trans hB
  have vers : ∀ x : Ver, verIn B x → verIn M x := fun x hx => by
    obtain ⟨⟨⟨z1, z2, z3⟩, z4⟩, z5, z6⟩ := hx
    exact ⟨⟨⟨z1.trans hB, z2.trans hB, z3.trans hB⟩, fun P hP X hX => (z4 P hP X hX).mono hB⟩, fun v hv => by obtain ⟨c1, c2, c3, c4⟩ := z5 v hv; exact ⟨big c1, big c2, big c3, big c4⟩, fun X hX => (z6 X hX).mono hB⟩
  have logs : ∀ {α : Type} {P P' : α → Prop} {Y : Little.Log α} {s : ℕ}, LogIn' B t s P Y → s ≤ W.n → (∀ x, P x → P' x) → LogIn' M t' t' P' Y := fun {α P P' Y s} hy hs hp => by
    obtain ⟨y1, ⟨y2, y3, y4⟩, y5⟩ := hy
    exact ⟨by omega, ⟨y2.trans hB, y3.trans hB, y4.trans hB⟩, fun x hx => ⟨(y5 x hx).1.trans (by omega), hp _ (y5 x hx).2⟩⟩
  refine ⟨⟨⟨⟨ab F.J.a (by omega) (by omega), ab F.J.b (by omega) (by omega)⟩, ⟨ab F.J.d (by omega) (by omega), ab F.J.e (by omega) (by omega)⟩, (by exact_mod_cast (g.place.2.1.trans hD).trans (Nat.le_trans (Nat.le_add_right t W.n) (by exact_mod_cast ht.1)) : ((F.J.D₀ : ℕ) : ℤ) ≤ t').trans ht.2⟩, ?_⟩, ?_, ?_, nest_in hf g.tree (by have := g.sizes.2; omega) g.below.1 (fun r hr => (roles r hr).1) (by omega) (by omega) (by omega) (by omega), ?_, ⟨⟨?_, ?_, ?_⟩, ?_⟩, logs h.log l1.few vers, logs h.evs l2.few fun _ => big⟩
  · refine sized_cons.2 ⟨by omega, sized_cons.2 ⟨by omega, sized_cons.2 ⟨by omega, sized_cons.2 ⟨by omega, sized_cons.2 ⟨?_, sized_nil⟩⟩⟩⟩⟩
    rw [abs_of_nonneg (by positivity)]; have := g.sizes.1.2; omega
  · exact fun z hz => ⟨big (h.src z hz).1, big (h.src z hz).2⟩
  · exact DynLIS.CubeBlock.Nums.snap_mono hB h.base
  · intro w hw
    obtain ⟨j, hj, hw'⟩ := List.getElem_of_mem hw
    rw [Array.length_toList] at hj
    rw [Array.getElem_toList] at hw'
    have hj' := hj.trans_le h.ways
    have i1 : F.n₀ ≤ F.n₀ + j := by omega
    have i2 : F.n₀ + j ≤ F.n₁ := by omega
    have e : F.way (F.n₀ + j) = w := by
      unfold Flank.way
      rw [show (F.n₀ + (j : ℤ) - F.n₀).toNat = j by omega, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some, hw']
    obtain ⟨c1, c2⟩ := o.ways _ i1 i2
    rw [show F.way (F.n₀ + (j : ℤ)) = w from e] at c1 c2
    have sub : ∀ r ∈ F.net.route (F.n₀ + j), r ∈ F.net.roles := fun r hr => ((Pass.Nest.Ok.whole g.tree _ i1 i2 r).1 hr).1
    refine ⟨fun r hr => roles r (sub r (c1 ▸ hr)), fun c hc => ?_⟩
    rw [c2] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · have := (g.labels _ i1 i2).1; exact ab _ (by omega) (by omega)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
      exact (roles r (sub r hr)).2.1.2
  · rw [h.kids.1.1]; exact ab _ (by omega) (by omega)
  · show |F.kids.hi| ≤ M
    have := h.kids.1.2; exact ab _ (by omega) (by omega)
  · have d1 := w2.small (16 * W.n) (by push_cast; exact w1)
    have d2 := lg_small (16 * W.n)
    show (F.kids.d : ℤ) ≤ M
    omega
  · intro x hx
    obtain ⟨x1, x2⟩ := h.kids.read x hx
    obtain ⟨⟨y0, y1⟩, y2, y3⟩ := w3 x.role x1
    have e := (((tableGood.2 (Tall.Kid A) (16 * W.n) F.kids.lo F.kids.hi (y0.trans y1) (by push_cast; exact w1)).2 F.kids G w2 x.role.id y0 y1).1).1
    rw [x2] at e
    refine ⟨roles _ x1, ?_⟩
    by_cases c : x.role.q < x.role.p
    · rw [y2 c] at e; exact absurd e (by simp)
    · obtain ⟨s, G', t1, t2⟩ := tl
      obtain ⟨⟨K, z1, z2⟩, z3⟩ := t2 x.role x1 (not_lt.1 c)
      rw [table_eq w2 t1 y0 y1, z1, Option.some_inj] at e
      rw [e, z2.state]
      exact hQ _ z2.right (by rw [z2.now]; exact z2.rank) z2.now z3 (by rw [z2.place.2]; exact ⟨(roles _ x1).2.2.1, (roles _ x1).2.2.2⟩)

theorem fixed_in {l : Little.Lay} {X : Fixed} {a c Λ : ℤ} {z : Box} {Y : List WaveLIS.Point} {κ n : ℕ} (h : StayGood X l a c z Λ Y κ n) (hl : |l.last| ≤ M) (hn : (n : ℤ) + 3 ≤ M) : fixedIn M X := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by rw [h1, abs_zero]; omega, by rw [h2]; exact hl, ?_⟩
  have d1 := h3.depth
  have d2 := lg_small n
  change (X.d : ℤ) ≤ M
  omega

/-- **A layer is in.** -/
theorem layer_in (R : Room W.n B) (hW : W.Ok b) (hS : Site W I N q v) (g : L.Good Z W p k κ₀ b κ I q T D) (h : LayKept B W.n t L) (hB : B ≤ M) (hm : (b : ℤ) + 1 ≤ M) (hf : (q.fx.N.F : ℤ) ≤ M) (ht : (t : ℤ) + W.n ≤ t' ∧ (t' : ℤ) ≤ M) (hD : D ≤ t)
    (tl : ∀ two, FlankTold Z W p k κ₀ (2 * W.n) (L.side two) T D)
    (hQ : ∀ s : Script A, s.Right Z W p.S κ₀ → s.I.Rank W p k s.now → s.now = D → Quiet (2 * W.n) s → (|s.φ.n₀| ≤ M ∧ |s.φ.n₁| ≤ M) → Q (s.play W.seed s.cs.length)) : layerIn Q M t' L := by
  obtain ⟨r1, -, -⟩ := R.facts
  have en : (q.fx.sd.n : ℤ) = W.n := by rw [hS.fix]; rfl
  have lab : 0 ≤ q.dom.r₁ ∧ q.dom.r₁ ≤ q.dom.c₂ ∧ q.dom.c₂ ≤ W.n := (home_ok hS).labels
  have box := hS.box.1
  have few := g.lay.few
  have last : L.lay.last = (L.lay.ps.size : ℤ) - 1 := rfl
  have some := g.lay.some
  obtain ⟨⟨-, ⟨a1, a2⟩, ⟨a3, a4⟩, -⟩, ⟨-, ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩⟩ := g.linked
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lay
  have big : ∀ {x : ℤ}, |x| ≤ B → |x| ≤ M := fun hx => hx.trans hB
  have tr := h.trees
  have ts := g.trees.size.2
  have ls : L.two.log.size ≤ W.n := by obtain ⟨_, l⟩ := (g.legs true).1.log; exact l.few
  have up : ∀ T : BelowHalf.Sel.Tree, treeIn B T → treeIn M T := fun T => by
    induction T with
    | one l r => exact fun h => ⟨big h.1, big h.2⟩
    | two l r sw p q ih1 ih2 => exact fun h => ⟨⟨big h.1.1, big h.1.2⟩, fun x hx => ⟨big (h.2.1 x hx).1, big (h.2.1 x hx).2⟩, ih1 h.2.2.1, ih2 h.2.2.2⟩
  refine ⟨⟨⟨fun z hz => ⟨big (l1 z hz).1, big (l1 z hz).2⟩, big l2, big l3, big l4, big l5⟩, fixed_in g.stay (by rw [abs_le]; omega) (by omega)⟩,
    flank_in R hW (g.legs false).1 (g.legs false).2 h.one ⟨⟨?_, ?_⟩, ?_, ?_⟩ hB hm hf ht hD (tl false) hQ, flank_in R hW (g.legs true).1 (g.legs true).2 h.two ⟨⟨?_, ?_⟩, ?_, ?_⟩ hB hm hf ht hD (tl true) hQ, ?_⟩
  · show |L.one.n₀| ≤ _; rw [abs_le]; omega
  · show |L.one.n₁| ≤ _; rw [abs_le]; omega
  · show |L.one.c₀| ≤ _; rw [abs_le]; omega
  · show |L.one.c₁| ≤ _; rw [abs_le]; omega
  · show |L.two.n₀| ≤ _; rw [abs_le]; omega
  · show |L.two.n₁| ≤ _; rw [abs_le]; omega
  · show |L.two.c₀| ≤ _; rw [abs_le]; omega
  · show |L.two.c₁| ≤ _; rw [abs_le]; omega
  · obtain ⟨y1, ⟨y2, y3, y4⟩, y5⟩ := tr
    refine ⟨by omega, ⟨y2.trans hB, y3.trans hB, y4.trans hB⟩, fun x hx => ⟨(y5 x hx).1.trans (by omega), ?_⟩⟩
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := (y5 x hx).2
    exact ⟨⟨up _ u1, up _ u2⟩, up _ u3, up _ u4⟩

end RangeLIS.Curve.Size.High
