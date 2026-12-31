module

public import RangeLIS.CubeOuter.LocalWalk

/-!
# Why the search finds a key that grew (no program here)

`Scene`: the profile `D` enters, `z` is in `hi` and not in `lo`, and `f j`, `f' j` are what probes at the column `j` return without and with `z`.
The column `j` *grew* if `(f j).value < (f' j).value`. Everything is about the keys `S`. Used from other parts: `SweepStmt`, `KeyStmt`, `FloorStmt`.

* `before`, `stop`: no column below `y = z.2` grew, and none from a column on whose least winner in `lo` is not below `y`.
* `band_up`, `band_hits`: the test of a band stays true, and if a key grew whose least winner is seen by the short window, then the first key that
  passes the test of some band grew.
* `skip`: so if the bands found nothing and a short window sees the least winner at `q`, no key from `q` to the end of the window grew: the
  least winner only moves up.
* `hop`: a pivot on a best chain at `q` and at `e`; three keys to test for all keys between.
* `finish`: from a key that grew, the first key that grew and the first one after it that did not are the ends of the change.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open WaveLIS DirectLIS S6

structure Scene (V S : Finset ℤ) (D : ℤ → ℤ) (lo hi : Grid) (z : Point) (l r : ℤ) (f f' : ℤ → Found) : Prop where
  prof : IsProfile D
  grew : Grew lo hi z l r
  rows : HasRows V hi l r
  low : ∀ j, Ends none V D lo l (r, j) (f j)
  high : ∀ j, Ends none V D hi l (r, j) (f' j)

/-- The column grew. -/
def Up (f f' : ℤ → Found) (j : ℤ) : Prop := (f j).value < (f' j).value

/-- The test of a band. -/
def Pass (f' : ℤ → Found) (b : Band) (s : ℤ) : Prop := b.c0 ≤ s ∧ ∀ c ∈ b.r0, c ≤ (f' s).lo

namespace Scene

variable {V S : Finset ℤ} {D : ℤ → ℤ} {lo hi : Grid} {z : Point} {l r : ℤ} {f f' : ℤ → Found} {q j e : ℤ} {w : Win} {bs : List Band}

theorem zV (h : Scene V S D lo hi z l r f f') : z.2 ∈ V := h.rows z h.grew.mem h.grew.left h.grew.right

theorem rows_lo (h : Scene V S D lo hi z l r f f') : HasRows V lo l r :=
  fun x hx => h.rows x (List.mem_of_mem_erase (h.grew.eq ▸ hx))

theorem best (h : Scene V S D lo hi z l r f f') (j : ℤ) :
    IsBest none D lo l (r, j) (f j).value ∧ IsBest none D hi l (r, j) (f' j).value := ⟨ends_best (h.low j), ends_best (h.high j)⟩

theorem inside (h : Scene V S D lo hi z l r f f') (u : Up f f' j) : z.2 ≤ j ∧ (f j).lo < z.2 :=
  let ⟨a, b, _⟩ := insideStmt V D lo hi z l r j _ _ h.prof h.grew h.rows (h.low j) (h.high j) u
  ⟨a, b⟩

theorem before (h : Scene V S D lo hi z l r f f') (lt : j < z.2) : ¬ Up f f' j := fun u => (h.inside u).1.not_gt lt

/-- The least winner in `lo` moves up, seen from a row value. -/
theorem sweep_lo (hS : SweepStmt) (h : Scene V S D lo hi z l r f f') {u : ℤ} (uV : u ∈ V) (qj : q ≤ j) (c : u ≤ (f q).lo) : u ≤ (f j).lo :=
  (hS none V D lo l u (r, q) (r, j) _ _ h.prof (sorted_lo h.grew) h.rows_lo ⟨le_rfl, qj⟩ (h.low q) (h.low j)).2 (.inl uV) c

theorem sweep_up (hS : SweepStmt) (h : Scene V S D lo hi z l r f f') {u : ℤ} (uV : u ∈ V) (qj : q ≤ j) (c : u ≤ (f' q).lo) : u ≤ (f' j).lo :=
  (hS none V D hi l u (r, q) (r, j) _ _ h.prof h.grew.sorted h.rows ⟨le_rfl, qj⟩ (h.high q) (h.high j)).2 (.inl uV) c

theorem stop (hS : SweepStmt) (h : Scene V S D lo hi z l r f f') (c : z.2 ≤ (f q).lo) (qj : q ≤ j) : ¬ Up f f' j :=
  fun u => (h.inside u).2.not_ge (h.sweep_lo hS h.zV qj c)

/-! ### Bands -/

theorem row_mem (h : Scene V S D lo hi z l r f f') (hb : IsBands w lo hi l r bs) (wV : ∀ a ∈ w.a, a ∈ V) {b : Band} (bm : b ∈ bs) :
    ∀ c ∈ b.r0, c ∈ V := fun c hc => by
  rcases (hb.2.2 b bm).2 c hc with k | ⟨_, x, mx, lx, rx, rfl⟩
  · exact wV c k
  · exact h.rows x mx lx rx

theorem band_up (hS : SweepStmt) (h : Scene V S D lo hi z l r f f') (hb : IsBands w lo hi l r bs) (wV : ∀ a ∈ w.a, a ∈ V) {b : Band}
    (bm : b ∈ bs) (qj : q ≤ j) (p : Pass f' b q) : Pass f' b j :=
  ⟨p.1.trans qj, fun c hc => h.sweep_up hS (h.row_mem hb wV bm c hc) qj (p.2 c hc)⟩

theorem band_hits (h : Scene V S D lo hi z l r f f') (hb : IsBands w lo hi l r bs) (wV : ∀ a ∈ w.a, a ∈ V)
    (jS : j ∈ S) (u : Up f f' j) (c : w.Covers (f j).lo j) :
    ∃ b ∈ bs, Pass f' b j ∧ ∀ s ∈ S, Pass f' b s → (∀ s' ∈ S, Pass f' b s' → s ≤ s') → Up f f' s := by
  obtain ⟨b, bm, ok, first⟩ := bandStmt V S D lo hi z l r j w bs f f' h.prof h.grew h.rows hb wV (fun j => ⟨h.low j, h.high j⟩) jS u c
  refine ⟨b, bm, ⟨ok.1.1, ok.2⟩, fun s sS p least => ?_⟩
  have sj := least j jS ⟨ok.1.1, ok.2⟩
  exact first s sS ⟨⟨p.1, fun c hc => sj.trans (ok.1.2 c hc)⟩, p.2⟩ fun s' sS' p' => least s' sS' ⟨p'.1.1, p'.2⟩

theorem skip (hS : SweepStmt) (h : Scene V S D lo hi z l r f f') (wV : ∀ a ∈ w.a, a ∈ V)
    (clear : ∀ j ∈ S, Up f f' j → ¬ w.Covers (f j).lo j) (c : w.Covers (f q).lo q) (jS : j ∈ S) (qj : q ≤ j) (jb : ∀ b ∈ w.b, j ≤ b) :
    ¬ Up f f' j :=
  fun u => clear j jS u ⟨fun a ha => h.sweep_lo hS (wV a ha) qj (c.1 a ha), jb⟩

/-! ### One pivot -/

theorem hop (h : Scene V S D lo hi z l r f f') {p : Point} {W : ℤ} {o : Option Jump} (lp : l ≤ p.1) (pr : p.1 ≤ r) (pq : p.2 ≤ q)
    (hW : IsBest none D lo l p W) (hq : W + score lo p (r, q) = (f q).value) (he : W + score lo p (r, e) = (f e).value)
    (ho : ∀ j, q ≤ j → j ≤ e → score hi p (r, j) = score lo p (r, j) + bump o j) (qS : q ∈ S) (eS : e ∈ S)
    (tq : ¬ Up f f' q) (te : ¬ Up f f' e)
    (tt : ∀ I ∈ o, ∀ t ∈ S, q ≤ t → I.first ≤ t → (∀ t' ∈ S, q ≤ t' → I.first ≤ t' → t ≤ t') → ¬ Up f f' t)
    (jS : j ∈ S) (qj : q ≤ j) (je : j ≤ e) : ¬ Up f f' j := by
  intro u
  rcases walkStmt S D lo hi z p l r W q e j o (fun j => (f j).value) (fun j => (f' j).value) h.prof h.grew h.best lp pr pq hW hq he ho
    qS eS jS qj je u with k | k | ⟨t, tS, qt, _, ⟨I, hI, it⟩, least, k⟩
  · exact tq k
  · exact te k
  · refine tt I hI t tS qt it.1 (fun t' tS' qt' ft' => ?_) k
    by_contra! lt
    exact lt.not_ge (least t' tS' qt' ⟨I, hI, ft', fun b hb => lt.trans (it.2 b hb)⟩)

/-- If the pivot is on a best chain at `q` and not at `j ≥ q`, it is on none later. -/
theorem once (h : Scene V S D lo hi z l r f f') {p : Point} {W j' : ℤ} (lp : l ≤ p.1) (pr : p.1 ≤ r) (pq : p.2 ≤ q)
    (hW : IsBest none D lo l p W) (hq : W + score lo p (r, q) = (f q).value) (qj : q ≤ j) (jj : j ≤ j')
    (hj : W + score lo p (r, j) ≠ (f j).value) : W + score lo p (r, j') ≠ (f j').value :=
  fun k => hj (onceStmt D lo p l r W (fun j => (f j).value) h.prof (sorted_lo h.grew) lp pr (fun j => (h.best j).1) hW q j j' pq qj jj hq k)

/-! ### The end -/

/-- The changed columns are between two keys. -/
theorem finish (hK : KeyStmt) (hF : FloorStmt) (h : Scene V S D lo hi z l r f f') (kl : Keys S D D lo lo l r) (kh : Keys S D D hi hi l r)
    {a k : ℤ} {b : Option ℤ} (kS : k ∈ S) (ku : Up f f' k) (aS : a ∈ S) (ha : ∀ s ∈ S, (k ≤ s ∨ Up f f' s) ↔ a ≤ s)
    (hb : match b with
      | none => ∀ s ∈ S, k < s → Up f f' s
      | some b => b ∈ S ∧ ∀ s ∈ S, (k < s ∧ ¬ Up f f' s) ↔ b ≤ s)
    {g g' : ℤ → ℤ} (hg : ∀ j, IsBest none D lo l (r, j) (g j) ∧ IsBest none D hi l (r, j) (g' j)) : Raised g g' (some ⟨a, b⟩) := by
  have eg : ∀ j, g j = (f j).value := fun j => best_unique (hg j).1 (h.best j).1
  have eg' : ∀ j, g' j = (f' j).value := fun j => best_unique (hg j).2 (h.best j).2
  have conv := convexStmt D lo hi z l r _ _ h.prof h.grew h.best
  have ak : a ≤ k := (ha k kS).1 (.inl le_rfl)
  -- at the keys
  have key : ∀ s ∈ S, Up f f' s ↔ (⟨a, b⟩ : Jump).At s := by
    intro s sS
    have hs := ha s sS
    constructor
    · intro u
      refine ⟨hs.1 (.inr u), fun b' eb => ?_⟩
      cases eb
      by_contra! le
      exact ((hb.2 s sS).2 le).2 u
    · rintro ⟨as, sb⟩
      rcases hs.2 as with ks | u
      · rcases ks.eq_or_lt with rfl | ks
        · exact ku
        cases b with
        | none => exact hb s sS ks
        | some b =>
          by_contra nu
          exact (sb b rfl).not_ge ((hb.2 s sS).1 ⟨ks, nu⟩)
      · exact u
  intro i
  by_cases ex : ∃ s ∈ S, s ≤ i
  · classical
    have ne : (S.filter (· ≤ i)).Nonempty := let ⟨s, sS, si⟩ := ex; ⟨s, Finset.mem_filter.mpr ⟨sS, si⟩⟩
    obtain ⟨sS, si⟩ := Finset.mem_filter.mp ((S.filter (· ≤ i)).max'_mem ne)
    set s := (S.filter (· ≤ i)).max' ne
    have gap : ∀ t ∈ S, ¬ (s < t ∧ t ≤ i) := fun t tS c => c.1.not_ge (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨tS, c.2⟩))
    have e₁ := hK S D lo l r s i _ _ h.prof (sorted_lo h.grew) kl si gap (hg s).1 (hg i).1
    have e₂ := hK S D hi l r s i _ _ h.prof h.grew.sorted kh si gap (hg s).2 (hg i).2
    have at' : (⟨a, b⟩ : Jump).At i ↔ (⟨a, b⟩ : Jump).At s := by
      refine and_congr ⟨fun c => ?_, fun c => c.trans si⟩ ⟨fun c b' eb => si.trans_lt (c b' eb), fun c b' eb => ?_⟩
      · by_contra! lt
        exact gap a aS ⟨lt, c⟩
      · have eb' : b = some b' := eb
        subst eb'
        by_contra! le
        exact gap b' hb.1 ⟨c b' rfl, le⟩
    have u := conv.1 s
    have k' := key s sS
    unfold Up at k'
    rw [← e₁, ← e₂, eg, eg', bump]
    simp only [Option.mem_some_iff, exists_eq_left']
    split_ifs with c
    · have := k'.2 (at'.1 c); omega
    · have : ¬ (f s).value < (f' s).value := fun v => c (at'.2 (k'.1 v))
      omega
  · push Not at ex
    rw [hF S D lo l r i _ h.prof kl ex (hg i).1, hF S D hi l r i _ h.prof kh ex (hg i).2, bump, ite_eq_right]
    · rfl
    · rintro ⟨I, hI, c⟩
      cases hI
      exact (ex a aS).not_ge c.1

/-- If no key grew, nothing did. -/
theorem none_up (hK : KeyStmt) (hF : FloorStmt) (h : Scene V S D lo hi z l r f f') (kl : Keys S D D lo lo l r) (kh : Keys S D D hi hi l r)
    (no : ∀ s ∈ S, ¬ Up f f' s) {g g' : ℤ → ℤ} (hg : ∀ j, IsBest none D lo l (r, j) (g j) ∧ IsBest none D hi l (r, j) (g' j)) :
    Raised g g' none := by
  have eg : ∀ j, g j = (f j).value := fun j => best_unique (hg j).1 (h.best j).1
  have eg' : ∀ j, g' j = (f' j).value := fun j => best_unique (hg j).2 (h.best j).2
  have conv := convexStmt D lo hi z l r _ _ h.prof h.grew h.best
  intro i
  have b0 : bump none i = 0 := ite_eq_right (by simp)
  rw [b0, add_zero]
  by_cases ex : ∃ s ∈ S, s ≤ i
  · have ne : (S.filter (· ≤ i)).Nonempty := let ⟨s, sS, si⟩ := ex; ⟨s, Finset.mem_filter.mpr ⟨sS, si⟩⟩
    obtain ⟨sS, si⟩ := Finset.mem_filter.mp ((S.filter (· ≤ i)).max'_mem ne)
    set s := (S.filter (· ≤ i)).max' ne
    have gap : ∀ t ∈ S, ¬ (s < t ∧ t ≤ i) := fun t tS c => c.1.not_ge (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨tS, c.2⟩))
    rw [← hK S D lo l r s i _ _ h.prof (sorted_lo h.grew) kl si gap (hg s).1 (hg i).1,
      ← hK S D hi l r s i _ _ h.prof h.grew.sorted kh si gap (hg s).2 (hg i).2, eg, eg']
    have := no s sS
    unfold Up at this
    have := conv.1 s
    omega
  · push Not at ex
    rw [hF S D lo l r i _ h.prof kl ex (hg i).1, hF S D hi l r i _ h.prof kh ex (hg i).2]

end Scene

end DynLIS.CubeOuter.O6
