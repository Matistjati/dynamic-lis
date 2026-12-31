import RangeLIS.Curve.QNetCuts
import RangeLIS.Curve.QRow

/-!
# P6, physical sources: one box

**Paper:** `lem:row-screen`, `cor:row-long`.

"The factorization can depend on the box."  `box_right`: for a box whose names are all, or none, in the list of every touched role, take the ends of the touched roles as cuts.  The product of the family at the first cut and of the slabs has the true scores as values, its least paths are the heights `hgt`, the slabs without a touched role and the first factor have not changed, and the others have passed the raw test of their role.  So S2 gives the answer (`answer_right`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (ch tr OneEach SlotInj)
open RangeLIS.Curve.Low (Src scores slab)
open RangeLIS.Curve.Pass (Row Twin Twins)

variable {N : Net} {h m : ℕ} {P : Bool → Finset Dot} {log : List ℤ}

/-- The two boxes of a role: between the least paths of the lower and of the upper corner. -/
noncomputable def roleBox (N : Net) (P : Bool → Finset Dot) (lo hi : ℤ × ℤ) (r : Role) (s : Bool) : Box :=
  ⟨hgt (P s) (N.v lo.1) N.z lo.2 r.x, hgt (P s) (N.v hi.1) N.z hi.2 r.x, hgt (P s) (N.v lo.1) N.z lo.2 r.y, hgt (P s) (N.v hi.1) N.z hi.2 r.y⟩

theorem shape_good (hN : N.Good h m) : N.shape.Good :=
  ⟨fun i i' r r' q => (hN.order i i' r.1 q (Int.lt_add_one_iff.1 r'.2)).1, fun i r => Int.lt_add_one_iff.2 (hN.labels i r.1 (Int.lt_add_one_iff.1 r.2)).2⟩

theorem mem_touched {r : Role} : r ∈ N.touched log ↔ r ∈ N.roles ∧ ∃ c ∈ log, r.Holds c := by
  simp [touched, List.mem_filter]

/-- Without a constant and without a feasible pair the answer is zero. -/
theorem answer_false {S : Shape} {c₀ : ℤ} {D : Mat} {b : Box} {c : Clip} (h : Clipped S b c) (hS : S.Good) (hb : b.In (rect S c₀)) {g : (ℤ × ℤ) × ℤ × ℤ} : ∀ v ∈ answer c g false, ∀ x j, b.Has x j → wide S D x j = v := by
  intro v hv x j hx
  unfold answer at hv
  split at hv
  · rename_i h0
    rw [h.none, decide_eq_true_eq] at h0
    have : v = 0 := by simpa using hv.symm
    have := hS.mono _ _ (rect_feas.1 (hb.2 b.r₁ b.c₂ ⟨⟨le_rfl, hb.1.1⟩, hb.1.2, le_rfl⟩)).1 (rect_feas.1 (hb.2 x j hx)).1 hx.1.1
    have := hx.2.2
    rw [wide, if_neg (by omega)]; omega
  · simp at hv

section one
variable (hN : N.Good h m) (one : ∀ s, OneEach (P s)) (quiet : ∀ c y, (N.v N.n₁).1 < c → c ≤ N.z → N.d < y → y ≤ N.e → c ∉ log → ((c, y) ∈ P false ↔ (c, y) ∈ P true))
include hN one quiet

theorem box_right {b : Box} (hb : b.In (rect N.shape N.d)) {c : Clip} (hc : Clipped N.shape b c)
    (keep : ∀ r ∈ N.touched log, ∀ i, b.r₁ ≤ i → i ≤ b.r₂ → ((r.p ≤ i ∧ i ≤ r.q) ↔ (r.p ≤ b.r₁ ∧ b.r₁ ≤ r.q)))
    (tests : ∀ r ∈ N.touched log, r.p ≤ b.r₁ → b.r₁ ≤ r.q → Test (N.slabOf P r) (N.roleBox P c.lo c.hi r)) (ok : Bool) :
    ∀ u ∈ answer c (cornerGains (gap fun s => N.last (P s)) c) ok, ∀ x j, b.Has x j → wide N.shape (gap fun s => N.last (P s)) x j = u := by
  have r₁ := (rect_feas.1 (hb.2 b.r₁ b.c₁ ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩)).1
  have r₂ := (rect_feas.1 (hb.2 b.r₂ b.c₁ ⟨⟨hb.1.1, le_rfl⟩, le_rfl, hb.1.2⟩)).1
  have names : ∀ i, b.r₁ ≤ i → i ≤ b.r₂ → N.a ≤ i ∧ i ≤ N.n₁ := fun i h1 h2 => ⟨r₁.1.trans h1, h2.trans (Int.lt_add_one_iff.1 r₂.2)⟩
  -- the touched roles of the box
  obtain ⟨T, hT⟩ : ∃ T, T = (N.touched log).filter fun r => decide (r.p ≤ b.r₁ ∧ b.r₁ ≤ r.q) := ⟨_, rfl⟩
  have mT : ∀ r, r ∈ T ↔ r ∈ N.touched log ∧ r.p ≤ b.r₁ ∧ b.r₁ ≤ r.q := fun r => by rw [hT, List.mem_filter, decide_eq_true_eq]
  have onT : ∀ i, b.r₁ ≤ i → i ≤ b.r₂ → ∀ r ∈ T, r ∈ N.route i := fun i h1 h2 r hr => by
    obtain ⟨g1, g2⟩ := (mT r).1 hr
    exact (hN.whole i (names i h1 h2).1 (names i h1 h2).2 r).2 ⟨(mem_touched.1 g1).1, (keep r g1 i h1 h2).2 g2⟩
  have inT : ∀ i, b.r₁ ≤ i → i ≤ b.r₂ → ∀ t ∈ log, (N.v i).1 < t → t ≤ N.z → ∃ r ∈ T, r.Holds t := fun i h1 h2 t ht h3 h4 => by
    obtain ⟨r, hr, ho⟩ := linked_cover (hN.route i (names i h1 h2).1 (names i h1 h2).2) t h3 h4
    obtain ⟨g1, g2⟩ := (hN.whole i (names i h1 h2).1 (names i h1 h2).2 r).1 hr
    have g3 : r ∈ N.touched log := mem_touched.2 ⟨g1, t, ht, ho⟩
    exact ⟨r, (mT r).2 ⟨g3, (keep r g3 i h1 h2).1 g2⟩, ho⟩
  have lb := fun i h1 h2 => linked_bounds (hN.route i (names i h1 h2).1 (names i h1 h2).2)
  have solid : ∀ r ∈ T, r.x < r.y ∧ r.y ≤ N.z := fun r hr => ⟨hN.solid r (mem_touched.1 ((mT r).1 hr).1).1, ((lb b.r₁ le_rfl hb.1.1).2 r (onT _ le_rfl hb.1.1 r hr)).2⟩
  have apart : ∀ r ∈ T, ∀ r' ∈ T, r = r' ∨ r.y ≤ r'.x ∨ r'.y ≤ r.x := fun r hr r' hr' => linked_apart (hN.route b.r₁ (names _ le_rfl hb.1.1).1 (names _ le_rfl hb.1.1).2) r (onT _ le_rfl hb.1.1 r hr) r' (onT _ le_rfl hb.1.1 r' hr')
  obtain ⟨g, cut, ⟨c1, c2⟩, c3, c4, c5⟩ := cuts_exist _ (endsOf T N.z) N.z rfl (mem_ends.2 (Or.inr rfl)) fun s hs => by
    rcases mem_ends.1 hs with ⟨r, hr, rfl | rfl⟩ | rfl
    · have := solid r hr; omega
    · exact (solid r hr).2
    · exact le_rfl
  have begun : ∀ i, b.r₁ ≤ i → i ≤ b.r₂ → (N.v i).1 ≤ cut 0 := fun i h1 h2 => by
    rcases mem_ends.1 (c4 0 (Nat.zero_le g)) with ⟨r, hr, e | e⟩ | e
    · rw [e]; exact ((lb i h1 h2).2 r (onT i h1 h2 r hr)).1
    · have := ((lb i h1 h2).2 r (onT i h1 h2 r hr)).1; have := solid r hr; omega
    · rw [e]; exact (lb i h1 h2).1
  have first : ∀ i, b.r₁ ≤ i → i ≤ b.r₂ → (N.v N.n₁).1 ≤ (N.v i).1 := fun i h1 h2 => (hN.order i N.n₁ (names i h1 h2).1 (names i h1 h2).2 le_rfl).2
  have up : ∀ k k', k ≤ k' → k' ≤ g → cut k ≤ cut k' := fun k k' hk => by
    induction k', hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k' _ ih => exact fun q => (ih (by omega)).trans (c3 k' (by omega)).le
  have below : ∀ k < g, cut k ≠ N.z := fun k hk => by have := c3 k hk; have := up (k + 1) g (by omega) le_rfl; omega
  -- the row
  let Z : Bool → Src := fun s => ⟨g, cut, N.d, N.e, b.r₂, fun _ => b.r₁, N.v, P s, []⟩
  have okZ : ∀ s, (Z s).Ok (N.v b.r₂).1 := fun s =>
    { one := one s, run := trivial, cuts := fun k hk => (c3 k hk).le, names := fun _ _ => le_rfl
      begun := fun k hk i h1 h2 => (begun i h1 h2).trans (up 0 k (Nat.zero_le k) hk)
      order := fun i i' h1 h2 h3 => hN.order i i' (names i h1 (h2.trans h3)).1 h2 (names i' (h1.trans h2) h3).2
      labels := fun i h1 h2 => hN.labels i (names i h1 h2).1 (names i h1 h2).2
      west := fun i h1 h2 => (hN.order i b.r₂ (names i h1 h2).1 h2 (names b.r₂ hb.1.1 le_rfl).2).2 }
  have good : ∀ s, ((Z s).row).Good 0 := fun s => (okZ s).good (le_of_eq rfl)
  have tw : Twins fun s => (Z s).row := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩
  have tg := fun s => tw.good (good s)
  obtain ⟨A, hA⟩ : ∃ A, A = Twin.of fun s => (Z s).row := ⟨_, rfl⟩
  rw [← hA] at tg
  have Ag : A.g = g := by rw [hA]; rfl
  have fac0 : ∀ i x, (A.factor 0).F i x → (b.r₁ ≤ i ∧ i ≤ b.r₂) ∧ (N.v i).2 ≤ x ∧ x ≤ N.e := fun i x hF => by rw [hA] at hF; exact hF
  have gain0 : ∀ i x, (A.factor 0).gain i x = (ch (P true) (N.v i) (cut 0, x) : ℤ) - ch (P false) (N.v i) (cut 0, x) := fun i x => by rw [hA]; rfl
  have facs : ∀ k, A.factor (k + 1) = ⟨fun x j => N.d ≤ x ∧ x ≤ j ∧ j ≤ N.e, fun s x j => (tr (P s) (cut k) (cut (k + 1)) x j : ℤ)⟩ := fun k => by
    rw [hA]
    show (⟨_, _⟩ : Factor) = ⟨_, _⟩
    congr 1
  -- its least paths
  let can : Bool → ℤ × ℤ → ℕ → ℤ := fun s x => Twin.cut x.1 ((List.range (g + 1)).map fun k => hgt (P s) (N.v x.1) N.z x.2 (cut k))
  have can0 : ∀ s x, can s x 0 = x.1 := fun s x => rfl
  have can1 : ∀ s x k, k ≤ g → can s x (k + 1) = hgt (P s) (N.v x.1) N.z x.2 (cut k) := fun s x k hk => by
    simp only [can, Twin.cut, List.getD_cons_succ]
    simp [List.getD_eq_getElem?_getD, List.getElem?_range (show k < g + 1 by omega)]
  have hcan : ∀ s x, A.shape.Feas x.1 x.2 → Canon A.factor (g + 1) s x.1 x.2 (can s x) := fun s x hx => by
    have hx' : (b.r₁ ≤ x.1 ∧ x.1 < b.r₂ + 1) ∧ (N.v x.1).2 ≤ x.2 ∧ x.2 < N.e + 1 := by rw [hA] at hx; exact hx
    have q : ∀ k ≤ g, ((List.range (g + 1)).map fun k => hgt (P s) (N.v x.1) N.z x.2 (cut k)).getD k 0 = hgt (P s) (N.v x.1) N.z x.2 (cut k) := fun k hk => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range (show k < g + 1 by omega)]
    have ip : (A.row s).IsPath x.1 x.2 ((List.range (g + 1)).map fun k => hgt (P s) (N.v x.1) N.z x.2 (cut k)) := by
      have ex : (A.row s).IsPath x.1 x.2 ((List.range (g + 1)).map fun k => hgt (P s) (N.v x.1) N.z x.2 (cut k)) ↔ ((Z s).row).IsPath x.1 x.2 ((List.range (g + 1)).map fun k => hgt (P s) (N.v x.1) N.z x.2 (cut k)) := by
        rw [hA, tw.row]; exact ⟨fun h => ⟨h.length, h.last, h.back, h.rest⟩, fun h => ⟨h.length, h.last, h.back, h.rest⟩⟩
      refine ex.2 ⟨by simp [Src.row, Z], ?_, fun k hk _ => ?_, fun k _ hk => absurd hk (not_lt.2 hx'.1.1)⟩
      · show List.getD _ g 0 = _
        rw [q g le_rfl, c1, hgt_last]
      · have hk : k < g := hk
        rw [q k hk.le, q (k + 1) hk]
        exact hgt_step (one s).slotInj hx'.2.1 ((begun x.1 hx'.1.1 (Int.lt_add_one_iff.1 hx'.1.2)).trans (up 0 k (Nat.zero_le k) hk.le)) (c3 k hk).le (c1 ▸ up (k + 1) g hk le_rfl) (below k hk)
    have := Twin.path_canon tg hx ip
    rwa [Ag] at this
  have lastA : ∀ s, A.last s = N.last (P s) := fun s => by
    rw [hA]; show (Twin.of fun s => (Z s).row).F s g = _
    show scores _ N.v (cut g) = _
    rw [c1]; cases s <;> rfl
  have shA : A.shape = ⟨b.r₁, b.r₂ + 1, N.e + 1, fun i => (N.v i).2⟩ := by rw [hA]; rfl
  have clA : Clipped A.shape b c := by rw [shA]; exact ⟨hc.row₁, hc.row₂, hc.col₁, hc.col₂, hc.last, hc.mid, hc.none, hc.whole⟩
  have hbA : b.In (rect A.shape N.d) := ⟨hb.1, fun x j hx => rect_feas.2 (by
    have := (rect_feas.1 (hb.2 x j hx)).2
    rw [shA]; exact ⟨⟨hx.1.1, Int.lt_add_one_iff.2 hx.1.2⟩, this⟩)⟩
  have loF := (clip_feas (Twin.shape_good tg) hbA clA).1
  -- the tests
  have tst : ∀ k < g + 1, Test (A.factor k) (shade (fun d => can d c.lo) (fun d => can d c.hi) k) := fun k hk => by
    cases k with
    | zero =>
      -- "the span from each source to the first relevant entrance has unchanged scores"
      refine .plain fun d => ⟨0, fun i x _ hF => ?_⟩
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := fac0 i x hF
      rw [gain0, sub_eq_zero]
      refine congrArg _ (ch_same fun t y a1 a2 a3 a4 => (quiet t y (lt_of_le_of_lt (first i h1 h2) a1) (a2.trans (c1 ▸ up 0 g (Nat.zero_le g) le_rfl)) ?_ (a4.trans h4) fun ht => ?_).symm)
      · have := (hN.labels i (names i h1 h2).1 (names i h1 h2).2).1; have a3 : (N.v i).2 < y := a3; omega
      · obtain ⟨r, hr, ho⟩ := inT i h1 h2 t ht a1 (a2.trans (c1 ▸ up 0 g (Nat.zero_le g) le_rfl))
        have := c2 r.x (mem_ends.2 (Or.inl ⟨r, hr, Or.inl rfl⟩))
        have := ho.1; have a2 : t ≤ cut 0 := a2; omega
    | succ k =>
      have hk : k < g := Nat.lt_of_succ_lt_succ hk
      by_cases ex : ∃ r ∈ T, cut k = r.x ∧ cut (k + 1) = r.y
      · obtain ⟨r, hr, e1, e2⟩ := ex
        have g1 := (mT r).1 hr
        have t := tests r g1.1 g1.2.1 g1.2.2
        rw [facs k, e1, e2]
        have e3 : shade (fun d => can d c.lo) (fun d => can d c.hi) (k + 1) = N.roleBox P c.lo c.hi r := by
          funext d
          simp only [shade, can1 _ _ _ hk.le, can1 _ _ _ hk, e1, e2]; rfl
        rw [e3]; exact t
      · refine .plain fun d => ⟨0, fun x j _ hF => ?_⟩
        rw [facs k] at hF ⊢
        obtain ⟨h1, h2, h3⟩ := hF
        show (tr (P true) (cut k) (cut (k + 1)) x j : ℤ) - tr (P false) (cut k) (cut (k + 1)) x j = 0
        rw [sub_eq_zero]
        refine congrArg _ (ch_same fun t y a1 a2 a3 a4 => (quiet t y (lt_of_le_of_lt (first b.r₁ le_rfl hb.1.1) (lt_of_le_of_lt ((begun _ le_rfl hb.1.1).trans (up 0 k (Nat.zero_le k) hk.le)) a1)) (a2.trans (c1 ▸ up (k + 1) g hk le_rfl)) (lt_of_le_of_lt h1 a3) (a4.trans h3) fun ht => ?_).symm)
        have a1 : cut k < t := a1
        have a2 : t ≤ cut (k + 1) := a2
        have cz : cut (k + 1) ≤ N.z := c1 ▸ up (k + 1) g hk le_rfl
        obtain ⟨r, hr, ho⟩ := inT b.r₁ le_rfl hb.1.1 t ht (lt_of_le_of_lt ((begun _ le_rfl hb.1.1).trans (up 0 k (Nat.zero_le k) hk.le)) a1) (a2.trans cz)
        have o1 := ho.1; have o2 := ho.2
        rcases span apart solid (c3 k hk) cz (c4 k hk.le) (c4 (k + 1) hk) (c5 k hk) hr with (q | q) | q
        · omega
        · omega
        · exact ex ⟨r, hr, q⟩
  have R := answer_right (Twin.shape_good tg) (n := g + 1) (f := A.factor) (D := fun s => N.last (P s)) (can := can) (Ag ▸ Twin.factor_good tg)
    (by have := Twin.value tg; rw [Ag] at this; rwa [funext lastA] at this) (by have := Twin.joined tg; rwa [Ag] at this) hcan hbA clA (ok := ok) fun _ => tst
  intro u hu x j hx
  have := R u hu x j hx
  rw [shA] at this
  exact this

end one

end RangeLIS.Curve.Net
