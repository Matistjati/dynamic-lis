module

public import RangeLIS.CubeOuter.CalmBest

/-!
# The probe of a block: values and steps

`KitGood` collects the contracts of the parts of a block. `RoomOk` is what `Rooms` says of one room (`rooms_iff`). The probe goes through the rooms at
the column; its answer stays `Sound`, never gets worse (`Above`), and after a room it serves every winner that this room covers (`askRooms_spec`).
Since the block is `Covered`, every winner is served at the end: `probe_spec`. Steps: the reading of `D`, `near`, and for each of at most `3 lg M`
rooms the probes of `R` layers and of the short window.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

/-- The parts of a block satisfy their contracts. -/
structure KitGood {β π τ : Type} {M R : ℕ} (K : Kit β π τ M R) (half : π → ℕ → ℤ → Run ℤ) (long : π → Sit → Prop) (short : τ → Sit → Prop)
    (table : β → List (Room π τ) → Prop) (PC PL PV PS PT : Price) (T n : ℕ) (l r : ℤ) : Prop where
  cutOk : CutterGood K.cut PC
  longOk : LongGood K.long half long PL T n l r
  pivotOk : PivotReads K.pivot long PV n
  shortOk : ShortPartGood K.short short PS T n l r
  tableOk : TableGood K.table table PT T M l r

namespace O5

variable {β π τ : Type} {M R : ℕ} {K : Kit β π τ M R} {half : π → ℕ → ℤ → Run ℤ} {long : π → Sit → Prop} {short : τ → Sit → Prop}
  {table : β → List (Room π τ) → Prop} {PC PL PV PS PT : Price} {T c n κ age : ℕ} {l r j : ℤ} {ω : Tape (Shared.Scale M) R}
  {Y X : Grid} {V : Finset ℤ} {D : ℤ → ℤ} {d : ℤ → Run ℤ}

/-- One room is right. -/
def RoomOk (long : π → Sit → Prop) (short : τ → Sit → Prop) (T c : ℕ) (l r : ℤ) (ω : Tape (Shared.Scale M) R) (Y : Grid) (V : Finset ℤ) (D : ℤ → ℤ)
    (X : Grid) (age : ℕ) (ρ : Room π τ) : Prop :=
  (ρ.win.k = 0 → ∃ s ∈ ρ.short, ∃ a ≤ age, short s ⟨ρ.win, V.filter fun v => ρ.win.Holds v, D, X, [], a⟩) ∧ ρ.layers.length = R ∧
    ∀ (q : Fin R) s, ρ.layers[q.val]? = some s → ∃ ps, Listed ρ.win Y l r T c ω q ps ∧
      ∃ a ≤ age, long s ⟨ρ.win, V.filter fun v => ρ.win.Holds v, D, X, ps, a⟩

theorem rooms_iff {rs : List (Room π τ)} : Rooms long short T c l r ω rs Y V D X age ↔
    (Sorted Y ∧ Sorted X ∧ IsProfile D ∧ HasRows V X l r ∧ HasRows V Y l r) ∧ (rs.map Room.win).Nodup ∧
      (rs.map Room.win).toFinset = winsOf T M Y l r ∧ ∀ ρ ∈ rs, RoomOk long short T c l r ω Y V D X age ρ := Iff.rfl

/-- What a probe knows of its pivot; the weight is only compared inside the window. -/
def TipIs (T c : ℕ) (l r : ℤ) (ω : Tape (Shared.Scale M) R) (Y : Grid) (D : ℤ → ℤ) (X : Grid) (j : ℤ) (u : Tip) (v : ℤ) : Prop :=
  u.win ∈ winsOf T M Y l r ∧ u.win.Covers u.p.2 j ∧ u.p.2 ≤ j ∧
    (∃ (q : Fin R) (ps : List Point), u.q = q ∧ Listed u.win Y l r T c ω q ps ∧ ps[u.t]? = some u.p) ∧
    IsBest u.win.a D X l u.p u.W ∧ u.W + score X u.p (r, j) = v

theorem pivot_pts {w : Win} {q : Fin R} {p : Point} (h : p ∈ w.pivots Y l r T c ω q) : p ∈ w.pts Y l r := by
  unfold Win.pivots Win.layer at h
  dsimp only at h
  split_ifs at h
  · exact List.mem_toFinset.1 (Finset.mem_filter.1 h).1
  · simp at h

theorem pts_iff {w : Win} {z : Point} : z ∈ w.pts Y l r ↔ z ∈ Y ∧ (l < z.1 ∧ z.1 ≤ r) ∧ w.Holds z.2 := by
  unfold Win.pts
  rw [List.mem_filter, Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]

/-! ### The layers of a window -/

theorem askLayers_spec (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) {w : Win} (hc : w.Covers j j) (hd : Reads D d κ)
    {tr : Tip → ℤ → Prop} : ∀ (ss : List π) (q : ℕ) (b : Found × Option Tip),
    (∀ (m : ℕ) s, ss[m]? = some s → ∃ ps, (∀ (t : ℕ) p W v, ps[t]? = some p → p.2 ≤ j → IsBest w.a D X l p W → W + score X p (r, j) = v →
      tr ⟨w, q + m, t, p, W⟩ v) ∧ ∃ a, long s ⟨w, V.filter fun v => w.Holds v, D, X, ps, a⟩) →
    (Sound tr (fun i => entry D X l i (r, j)) j b → Sound tr (fun i => entry D X l i (r, j)) j (askLayers K d j w ss q b).val) ∧
    Above V (fun i => entry D X l i (r, j)) b (askLayers K d j w ss q b).val ∧
    (∀ (m : ℕ) s ps a, ss[m]? = some s → long s ⟨w, V.filter fun v => w.Holds v, D, X, ps, a⟩ → ∀ i, w.Covers i j →
      (∃ p ∈ ps, i ≤ p.2 ∧ p.2 ≤ j ∧ route X (l, i) (r, j) p = score X (l, i) (r, j)) →
      Serves V (fun i => entry D X l i (r, j)) (askLayers K d j w ss q b).val i ∧ HasTip (askLayers K d j w ss q b).val (entry D X l i (r, j))) ∧
    (askLayers K d j w ss q b).cost ≤ ss.length * (PL.unit n κ + PV.unit n 0 + 1) + 1 := by
  intro ss
  induction ss with
  | nil => intro q b _; exact ⟨fun h => h, Above.refl b, by simp, by simp [askLayers]⟩
  | cons s ss ih =>
    intro q b hs
    obtain ⟨ps, h1, a, h2⟩ := hs 0 s rfl
    have rest : ∀ (m : ℕ) s, ss[m]? = some s → ∃ ps, (∀ (t : ℕ) p W v, ps[t]? = some p → p.2 ≤ j → IsBest w.a D X l p W →
        W + score X p (r, j) = v → tr ⟨w, q + 1 + m, t, p, W⟩ v) ∧ ∃ a, long s ⟨w, V.filter fun v => w.Holds v, D, X, ps, a⟩ := fun m s hm => by
      have := hs (m + 1) s hm
      rwa [show q + (m + 1) = q + 1 + m by ring] at this
    have probe := fun ps a (h : long s ⟨w, V.filter fun v => w.Holds v, D, X, ps, a⟩) => ((hK.longOk.1 hT).2 s _ κ h).2.1 d j hd hc
    have hp := probe ps a h2
    simp only [askLayers, val_bind, cost_bind, cost_tick, List.length_cons, Nat.succ_mul]
    cases e : (K.long.probe d s j).val with
    | none =>
      obtain ⟨i1, i2, i3, i4⟩ := ih (q + 1) b rest
      refine ⟨i1, i2, fun m s' ps' a' hm hl i hi hr => ?_, by dsimp only; omega⟩
      cases m with
      | zero =>
        obtain rfl := Option.some.inj hm
        have := layer_serves (probe ps' a' hl).1 hi hr
        rw [e] at this
        simp at this
      | succ m => exact i3 m s' ps' a' hm hl i hi hr
    | some o =>
      obtain ⟨f, t, W⟩ := o
      rw [e] at hp
      obtain ⟨p, hpt, -⟩ := (hp.1.1 f t W rfl).2.2.2.2
      have piv := hK.pivotOk s _ h2 t p hpt
      simp only [val_bind, cost_bind, piv.1]
      obtain ⟨i1, i2, i3, i4⟩ := ih (q + 1) (better b (f, some ⟨w, q, t, p, W⟩)) rest
      refine ⟨fun hb => i1 (hb.better (layer_sound hp.1 hpt fun g1 g2 g3 => h1 t p W _ hpt g1 g2 g3)), (above_left _ _).trans i2,
        fun m s' ps' a' hm hl i hi hr => ?_, by have := piv.2; omega⟩
      cases m with
      | zero =>
        obtain rfl := Option.some.inj hm
        obtain ⟨f', t', W', e', g⟩ := layer_serves (probe ps' a' hl).1 hi hr
        rw [e] at e'
        obtain ⟨rfl, rfl, rfl⟩ : f = f' ∧ t = t' ∧ W = W' := by simpa using e'
        have up := (above_right (V := V) (e := fun i => entry D X l i (r, j)) b (f, some ⟨w, q, t, p, W⟩)).trans i2
        exact ⟨up.1 i (g _).1, up.2 _ (g _).2⟩
      | succ m => exact i3 m s' ps' a' hm hl i hi hr

/-! ### Rooms -/

theorem askShort_spec (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hd : Reads D d κ) {tr : Tip → ℤ → Prop}
    {ρ : Room π τ} (hρ : RoomOk long short T c l r ω Y V D X age ρ) (hc : ρ.win.Covers j j) (b : Found × Option Tip) :
    (Sound tr (fun i => entry D X l i (r, j)) j b → Sound tr (fun i => entry D X l i (r, j)) j (askShort K d j ρ b).val) ∧
    Above V (fun i => entry D X l i (r, j)) b (askShort K d j ρ b).val ∧
    (∀ i, Winner none D X l (r, j) i → ρ.win.Covers i j → ρ.win.k = 0 → Serves V (fun i => entry D X l i (r, j)) (askShort K d j ρ b).val i) ∧
    (askShort K d j ρ b).cost ≤ PS.unit n κ + 1 := by
  simp only [askShort, val_bind, cost_bind, cost_tick, val_ite, cost_ite]
  split_ifs with h0
  · obtain ⟨s, hs, a, -, h⟩ := hρ.1 h0
    rw [Option.mem_def] at hs
    rw [hs]
    have hp := ((hK.shortOk hT).2 s _ κ h).2.1 d j hd hc
    refine ⟨fun hb => hb.better (short_sound hp.1), above_left _ _, fun i wi hi _ => (above_right _ _).1 i (short_serves hp.1 hi wi), ?_⟩
    simp only [cost_bind, cost_pure]
    omega
  · exact ⟨fun h => h, Above.refl b, fun i _ _ h => absurd h h0, by simp only [cost_pure]; omega⟩

theorem askRooms_spec (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hd : Reads D d κ) :
    ∀ (rs : List (Room π τ)) (b : Found × Option Tip),
    (∀ ρ ∈ rs, RoomOk long short T c l r ω Y V D X age ρ ∧ ρ.win ∈ winsOf T M Y l r ∧ ρ.win.Covers j j) →
    (Sound (TipIs T c l r ω Y D X j) (fun i => entry D X l i (r, j)) j b →
      Sound (TipIs T c l r ω Y D X j) (fun i => entry D X l i (r, j)) j (askRooms K d j rs b).val) ∧
    Above V (fun i => entry D X l i (r, j)) b (askRooms K d j rs b).val ∧
    (∀ ρ ∈ rs, ∀ i, Winner none D X l (r, j) i → ρ.win.Covers i j →
      (ρ.win.k = 0 → Serves V (fun i => entry D X l i (r, j)) (askRooms K d j rs b).val i) ∧
      ∀ q, ∀ p ∈ ρ.win.pivots Y l r T c ω q, i ≤ p.2 → p.2 ≤ j → route X (l, i) (r, j) p = score X (l, i) (r, j) →
        Serves V (fun i => entry D X l i (r, j)) (askRooms K d j rs b).val i ∧ HasTip (askRooms K d j rs b).val (entry D X l i (r, j))) ∧
    (askRooms K d j rs b).cost ≤ rs.length * (PS.unit n κ + R * (PL.unit n κ + PV.unit n 0 + 1) + 3) + 1 := by
  intro rs
  induction rs with
  | nil => intro b _; exact ⟨fun h => h, Above.refl b, by simp, by simp [askRooms]⟩
  | cons ρ rs ih =>
    intro b h
    obtain ⟨hρ, hw, hc⟩ := h ρ List.mem_cons_self
    obtain ⟨s1, s2, s3, s4⟩ := askShort_spec hK hT hd (tr := TipIs T c l r ω Y D X j) hρ hc b
    have fin : ∀ {m : ℕ} {s : π}, ρ.layers[m]? = some s → m < R := fun hm => hρ.2.1 ▸ (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨t1, t2, t3, t4⟩ := askLayers_spec (X := X) (V := V) hK hT hc hd (tr := TipIs T c l r ω Y D X j) ρ.layers 0 (askShort K d j ρ b).val
      (fun m s hm => by
        obtain ⟨ps, hl, a, -, g⟩ := hρ.2.2 ⟨m, fin hm⟩ s hm
        refine ⟨ps, fun t p W v hp hj hW e => ⟨hw, ⟨fun x hx => ?_, hc.2⟩, hj, ⟨⟨m, fin hm⟩, ps, Nat.zero_add m, hl, hp⟩, hW, e⟩, a, g⟩
        exact ((pts_iff.1 (pivot_pts ((hl.2.1 p).1 (List.mem_of_getElem? hp)))).2.2.1 x hx).le)
    obtain ⟨u1, u2, u3, u4⟩ := ih (askLayers K d j ρ.win ρ.layers 0 (askShort K d j ρ b).val).val fun ρ' h' => h ρ' (List.mem_cons_of_mem _ h')
    simp only [askRooms, val_bind, cost_bind, cost_tick, List.length_cons, Nat.succ_mul]
    refine ⟨fun hb => u1 (t1 (s1 hb)), (s2.trans t2).trans u2, fun ρ' h' i wi hi => ?_, by rw [hρ.2.1] at t4; omega⟩
    rcases List.mem_cons.1 h' with rfl | h'
    · refine ⟨fun h0 => (t2.trans u2).1 i (s3 i wi hi h0), fun q p hp g1 g2 g3 => ?_⟩
      have hq : q.val < ρ'.layers.length := by rw [hρ.2.1]; exact q.2
      obtain ⟨ps, hl, a, -, g⟩ := hρ.2.2 q _ (List.getElem?_eq_getElem hq)
      have := t3 q.val _ ps a (List.getElem?_eq_getElem hq) g i hi ⟨p, (hl.2.1 p).2 hp, g1, g2, g3⟩
      exact ⟨u2.1 i this.1, u2.2 _ this.2⟩
    · exact u3 ρ' h' i wi hi

/-! ### The probe -/

/-- The steps of a probe. -/
def probeCost (PL PV PS PT : Price) (M R n κ : ℕ) : ℕ :=
  κ + PT.unit M 0 + 3 * lg M * (PS.unit n κ + R * (PL.unit n κ + PV.unit n 0 + 1) + 3) + 1

theorem probe_spec (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hTM : T ≤ M) (lr : l ≤ r) (hM : (r - l).toNat ≤ M)
    {s : β} (hs : blockInv table long short T c l r ω s Y V D X age) (hd : Reads D d κ) (j : ℤ) :
    (probe K s d j).cost ≤ probeCost PL PV PS PT M R n κ ∧ (Covered T M c X Y l r ω → Ends none V D X l (r, j) (probe K s d j).val.1 ∧
      TipOk T c l r ω Y D X j (probe K s d j).val.1.value (probe K s d j).val.2) := by
  obtain ⟨rs, ht, hr⟩ := hs
  obtain ⟨⟨hY, hX, hD, -, -⟩, hn, hw, hρ⟩ := rooms_iff.1 hr
  obtain ⟨n1, n2, n3, n4⟩ := ((hK.tableOk Y rs hY hT hTM lr hM hn hw).2 s ht).1 j
  have win : ∀ ρ ∈ rs, ρ.win ∈ winsOf T M Y l r := fun ρ h => hw ▸ List.mem_toFinset.2 (List.mem_map_of_mem h)
  obtain ⟨a1, a2, a3, a4⟩ := askRooms_spec (X := X) (V := V) (Y := Y) (c := c) (ω := ω) (age := age) hK hT hd (K.table.near s j).val
    (⟨(d j).val, j, j⟩, none) fun ρ h => ⟨hρ ρ ((n2 ρ).1 h).1, win ρ ((n2 ρ).1 h).1, ((n2 ρ).1 h).2⟩
  have hd' := hd j
  constructor
  · simp only [probe, cost_bind, probeCost]
    have := Nat.mul_le_mul_right (PS.unit n κ + R * (PL.unit n κ + PV.unit n 0 + 1) + 3) n3
    omega
  intro cov
  have ej : entry D X l j (r, j) = D j := by rw [entry, S5.score_zero (q := (r, j)) (Or.inl le_rfl), add_zero]
  have sound := a1 ⟨le_rfl, le_rfl, by dsimp only; rw [ej, hd'.1], by dsimp only; rw [ej, hd'.1], by simp⟩
  have serve : ∀ i, Winner none D X l (r, j) i → Serves V (fun i => entry D X l i (r, j)) (probe K s d j).val i := by
    intro i wi
    obtain ⟨w, hw', hc, h⟩ := cov i j wi.1.2
    obtain ⟨ρ, h1, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (hw.symm ▸ hw'))
    have := a3 ρ ((n2 ρ).2 ⟨h1, ⟨fun a ha => (hc.1 a ha).trans wi.1.2, hc.2⟩⟩) i wi hc
    rcases h with h | ⟨q, p, hp, g1, g2, g3⟩
    · exact this.1 h
    · exact (this.2 q p hp g1 g2 g3).1
  have ends := ends_of hD sound serve
  refine ⟨ends, fun u hu => ?_, fun no i wi w hw' hc q p hp g1 g2 g3 => ?_⟩
  · obtain ⟨t1, t2, t3, ⟨q, ps, t4, t5, t6⟩, t7, t8⟩ := sound.tip u hu
    have hp := pts_iff.1 (pivot_pts ((t5.2.1 u.p).1 (List.mem_of_getElem? t6)))
    exact ⟨t1, t2, t3, ⟨q, ps, t4, t5, t6⟩, tip_best hX hp.2.1.1.le hp.2.1.2 t3 t7 ends t8, t8⟩
  · obtain ⟨ρ, h1, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (hw.symm ▸ hw'))
    have := ((a3 ρ ((n2 ρ).2 ⟨h1, ⟨fun a ha => (hc.1 a ha).trans wi.1.2, hc.2⟩⟩) i wi hc).2 q p hp g1 g2 g3).2
    exact this.2 ((S5.winner_eq wi ends.1).trans ends.2.2.1) no

end O5

end DynLIS.CubeOuter
