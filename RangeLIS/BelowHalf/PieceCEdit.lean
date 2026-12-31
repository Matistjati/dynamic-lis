module

public import RangeLIS.BelowHalf.PieceCRaw
public import RangeLIS.BelowHalf.PieceBPart

/-!
# Part 7, the geometry of a small piece: an edit of the whole piece

* `OneEdit`: the contract of the edit of one term that sees the point (`editTerm`).
* `editAll_does`: the loop over these terms. `still_off`: in the other terms no score changes.
* **`edit_of_one`**: then a whole edit is right (`EditGood`): the new version has the invariant, and the ticket is right (`Brings`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σs σl : Type} {K : Inner σs σl} {V : Keep σs σl} {A : Setup}

/-- **The edit of one term** that sees the point. -/
def OneEdit (K : Inner σs σl) (V : Keep σs σl) (P : Price) : Prop := ∀ (A : Setup) (κ₀ κ : ℕ) (e : Entry) (B : Birth σs σl) (G : TermGeo σs σl) (Z Z' : List Point) (z : Point) (up : Bool)
    (age : ℕ), A.Good → P.unit A.q.n 0 ≤ κ → Seat A.q A.Z₀ e → (e.term.kind = .high ↔ ∃ Ls, B.1 = .high Ls) → Fixed K A.q A.I A.W e.term κ₀ κ₀ A.Z₀ (A.layers e) B → A.q.Holds Z →
  A.q.Holds Z' → Turns up z Z Z' → e.term.Sees z.2 → age < A.q.T → Own V A.q e.term e.pts.length (band Z e.term.l e.term.w) age B.1 G → let r := editTerm K A.q e.term z up B.1 G
    Own V A.q e.term e.pts.length (band Z' e.term.l e.term.w) (age + 1) B.1 r.val.1 ∧ TermTick A.q e.term κ up Z Z' B.1 r.val.2 ∧ r.cost ≤ A.q.unit P 0 * (A.q.T + A.Z₀.length / A.q.T)

/-! ### The loop -/

theorem editAll_does {q : Spot} {s : Inst σs σl} {g : Geo σs σl} {z : Point} {up : Bool} {m c C : ℕ} (good : Entry → TermGeo σs σl → TermEdit → Prop) :
    ∀ (es : List Entry) (g' : Geo σs σl) (F : ℤ → Option (TermGeo σs σl)), Table.Is 0 (m : ℤ) g' F → (es.map Entry.id).Nodup →
      (∀ e ∈ es, e.id ≤ m ∧ ∃ B G, (geoAt s g e.id).val = some G ∧ (s.birth.get e.id).val = some B ∧ (geoAt s g e.id).cost + (s.birth.get e.id).cost ≤ c ∧
        good e (editTerm K q e.term z up B.1 G).val.1 (editTerm K q e.term z up B.1 G).val.2 ∧ (editTerm K q e.term z up B.1 G).cost ≤ C) →
      ∃ F', Table.Is 0 (m : ℤ) (editAll K q s g z up es g').val.1 F' ∧ (editAll K q s g z up es g').val.2.map Prod.fst = es ∧
        (∀ x ∈ (editAll K q s g z up es g').val.2, ∃ G', F' x.1.id = some G' ∧ good x.1 G' x.2) ∧ (∀ i, (∀ e ∈ es, (e.id : ℤ) ≠ i) → F' i = F i) ∧
        (editAll K q s g z up es g').cost ≤ es.length * (c + C + lg m + 3) + 1
  | [], g', F, H, _, _ => ⟨F, H, rfl, fun x hx => by simp [editAll] at hx, fun _ _ => rfl, by simp [editAll]⟩
  | e :: es, g', F, H, hd, h => by
    obtain ⟨i, B, G, h1, h2, h3, h4, h5⟩ := h e (by simp)
    obtain ⟨hd1, hd2⟩ := List.nodup_cons.1 hd
    obtain ⟨a, b⟩ := ((tab_spec (α := TermGeo σs σl) (m := m)).2.2 g' F H e.id i).2 (editTerm K q e.term z up B.1 G).val.1
    obtain ⟨F', c1, c2, c3, c4, c5⟩ := editAll_does good es _ _ a hd2 fun e he => h e (by simp [he])
    have out : ∀ e' ∈ es, (e'.id : ℤ) ≠ e.id := fun e' he h => hd1 (by rw [← Int.natCast_inj.1 h]; exact List.mem_map_of_mem he)
    simp only [editAll, val_bind, cost_bind, h1, h2, val_pure, cost_pure, cost_tick]
    refine ⟨F', c1, by rw [List.map_cons, c2], fun x hx => ?_, fun j hj => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, (c4 _ out).trans (if_pos rfl), h4⟩
      · exact c3 x hx
    · rw [c4 j fun e' he => hj e' (by simp [he])]
      exact if_neg fun h => hj e (by simp) h.symm
    · have : (es.length + 1) * (c + C + lg m + 3) = es.length * (c + C + lg m + 3) + (c + C + lg m + 3) := by ring
      rw [List.length_cons]; omega

/-! ### The other terms -/

/-- A term that does not see the point keeps its points. -/
theorem band_same_off {Z Z' : List Point} {z : Point} {up : Bool} (h : Turns up z Z Z') (hZ : Sorted Z) (hZ' : Sorted Z') {t : Term} (hz : ¬ t.Sees z.2) :
    band Z' t.l t.w = band Z t.l t.w := by
  cases up with
  | true => obtain ⟨-, rfl⟩ := h; exact (band_off hZ' hz).symm
  | false => obtain ⟨-, rfl⟩ := h; exact band_off hZ hz

theorem still_off {q : Spot} {Z Z' : List Point} {t : Term} {Ms : List (List Point)} (hb : band Z' t.l t.w = band Z t.l t.w) (hr : ∀ ps : Array Point, ps.toList ∈ Ms → Rim q t ps) :
    Still q t Ms Z Z' := by
  have key : ∀ p r : Point, t.l ≤ p.2 → r.2 ≤ t.w → score Z' p r = score Z p r := fun p r h1 h2 => by
    rw [← score_band (Z := Z) h1 h2, ← score_band (Z := Z') h1 h2, hb]
  refine ⟨fun i j h => key _ _ h.1.1.1 h.1.2.2, fun ps hps => ⟨fun i p h => key _ _ h.1.1.1 ?_, fun p j h => key _ _ ?_ h.1.2.2⟩⟩
  · exact ((hr ps hps).inside p h.1.2.1 h.1.2.2).2.2
  · exact ((hr ps hps).inside p h.1.1.1 h.1.1.2).2.1.le

/-! ### The whole edit -/

theorem edit_price {f N c U D x : ℕ} (hD : 1 ≤ D) (hx : 1 ≤ x) : f + (N * (c + U * D ^ 2 * x) + 1) ≤ (f + N * (c + U) + 1) * D ^ 2 * x := by
  have pos : 1 ≤ D ^ 2 * x := Nat.mul_pos (Nat.pow_pos hD) hx
  have a : (f + N * c + 1) * 1 ≤ (f + N * c + 1) * (D ^ 2 * x) := Nat.mul_le_mul_left _ pos
  have e1 : (f + N * (c + U) + 1) * D ^ 2 * x = (f + N * c + 1) * (D ^ 2 * x) + N * (U * D ^ 2 * x) := by ring
  have e2 : N * (c + U * D ^ 2 * x) = N * c + N * (U * D ^ 2 * x) := by ring
  omega

/-- **An edit of the piece, from the edit of one term.** -/
def edit_of_one (PL PS PE : Price) : {P : Price // ∀ {σs σl : Type} (K : Inner σs σl) (V : Keep σs σl), Imported K V PL PS → OneEdit K V PE → EditGood K V P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => (2 * ((400 * (lg n + 1)) ^ 2 * lg n) + 4 * lg n + 3 + ((400 * (lg n + 1)) ^ 2 * lg n + lg n + 1) * (121 * lg n + PE.unit n 0) + 1) +
    (PE.unit n 0 + PL.unit n 0 + PS.unit n 0 + 60 * lg n) := by cheap
  refine ⟨P, ?_⟩
  intro σs σl K V H h₁ A κ₀ κ s g Z age hA hκ hs hi z up Z' hage ht hZ'
  have hq := hA.spot
  have hP := hP A.q.n 0
  beta_reduce at hP
  have hZ := hi.holds
  have part := part_is hq hA.holds
  have fit : A.q.b - A.q.a < 2 ^ lg A.q.n := by
    have := DynLIS.CubeBlock.K3.lt_two_pow_lg A.q.n
    have := hq.heights
    have : ((A.q.n : ℕ) : ℤ) < ((2 ^ lg A.q.n : ℕ) : ℤ) := by exact_mod_cast (by omega : A.q.n < 2 ^ lg A.q.n)
    push_cast at this; omega
  obtain ⟨i1, i2, i3⟩ := incidentS_spec part z.2 fit
  rw [← hs.part] at i1 i2 i3
  obtain ⟨m, F, F', hm, f1, f2, f3⟩ := hi.tabs
  have sub : ∀ e ∈ (incidentS z.2 s.p).val, e ∈ s.p.entries ∧ e.term.Sees z.2 := fun e he => by
    rw [i1] at he; exact ⟨List.mem_of_mem_filter he, of_decide_eq_true (List.mem_filter.1 he).2⟩
  have nod : (s.p.entries.map Entry.id).Nodup := by rw [hs.part]; exact ids_nodup _ _
  obtain ⟨F'', c1, c2, c3, c4, c5⟩ := editAll_does (K := K) (q := A.q) (s := s) (g := g) (z := z) (up := up) (m := m) (c := 90 * lg A.q.n)
    (C := A.q.unit PE 0 * (A.q.T + A.Z₀.length / A.q.T))
    (fun e G' D => (∀ B, F e.id = some B → Own V A.q e.term e.pts.length (band Z' e.term.l e.term.w) (age + 1) B.1 G') ∧
      ∀ B, (s.birth.get e.id).val = some B → TermTick A.q e.term κ up Z Z' B.1 D) (incidentS z.2 s.p).val g F' f2 (by
        rw [i1]; exact nod.sublist (List.filter_sublist.map _)) fun e he => by
      obtain ⟨he, see⟩ := sub e he
      obtain ⟨B, G, b1, b2, b3, b4, b5⟩ := hi.at' he
      obtain ⟨-, B', e1, hk, fx⟩ := hs.births e he
      obtain rfl : B = B' := Option.some.inj (b1.symm.trans e1)
      obtain ⟨r1, r2, r3⟩ := h₁ A κ₀ κ e B G Z Z' z up age hA (by omega) (seat_of hq hA.holds (by rw [← hs.part]; exact he)) hk fx hZ hZ' ht see hage b5
      obtain ⟨j, B', f4, -⟩ := f3 e he
      have f5 := ((tab_spec (m := m)).2.2 _ _ f1 e.id j).1.1
      refine ⟨j, B, G, b2, b1, by omega, ⟨fun B₁ h => ?_, fun B₁ h => ?_⟩, r3⟩
      · obtain rfl : B = B₁ := Option.some.inj (b1.symm.trans (f5.trans h)); exact r1
      · obtain rfl : B = B₁ := Option.some.inj (b1.symm.trans h); exact r2
  have run : (edit K A.q s g z up).val = ((editAll K A.q s g z up (incidentS z.2 s.p).val g).val.1, ⟨up, g, (editAll K A.q s g z up (incidentS z.2 s.p).val g).val.1,
    (editAll K A.q s g z up (incidentS z.2 s.p).val g).val.2⟩) := by simp only [edit, val_bind, val_pure]
  have runC : (edit K A.q s g z up).cost = (incidentS z.2 s.p).cost + (editAll K A.q s g z up (incidentS z.2 s.p).val g).cost := by simp only [edit, cost_bind, cost_pure, Nat.add_zero]
  generalize editAll K A.q s g z up (incidentS z.2 s.p).val g = R at c1 c2 c3 c4 c5 run runC
  -- the terms without the point are not in the list
  have off : ∀ e ∈ s.p.entries, (∀ x ∈ R.val.2, x.1.id ≠ e.id) → ¬ e.term.Sees z.2 := fun e he h see => by
    have mem : e ∈ R.val.2.map Prod.fst := by rw [c2, i1]; exact List.mem_filter.2 ⟨he, decide_eq_true see⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
    exact h x hx rfl
  have new : Inv V A s R.val.1 Z' (age + 1) := by
    refine ⟨hZ', m, F, F'', hm, f1, c1, fun e he => ?_⟩
    obtain ⟨j, B, f4, f5⟩ := f3 e he
    refine ⟨j, B, f4, ?_⟩
    by_cases h : ∃ x ∈ R.val.2, x.1.id = e.id
    · obtain ⟨x, hx, eid⟩ := h
      have hx' : x.1 ∈ (incidentS z.2 s.p).val := by rw [← c2]; exact List.mem_map_of_mem hx
      obtain rfl : x.1 = e := List.inj_on_of_nodup_map nod (sub _ hx').1 he eid
      obtain ⟨G', g1, g2, -⟩ := c3 x hx
      rw [g1]; exact g2 B f4
    · have h := fun x hx eq => h ⟨x, hx, eq⟩
      have o := off e he h
      rw [c4 _ fun e' he' eq => by
        rw [← c2] at he'
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he'
        exact h x hx (Int.natCast_inj.1 eq), band_same_off ht hZ.sorted hZ'.sorted o]
      exact f5.older (Nat.le_succ _)
  intro r
  change (Inv V A s (edit K A.q s g z up).val.1 Z' (age + 1) ∧ Brings K A κ s (edit K A.q s g z up).val.2 up Z Z') ∧ (edit K A.q s g z up).cost ≤ _
  rw [run, runC]
  refine ⟨⟨new, ⟨rfl, ⟨z, ht⟩, ⟨hZ, hZ'⟩, hi.shows H hA (by omega) hs, new.shows H hA (by omega) hs, ?_, ?_, fun x hx => ?_, fun e he h => ?_⟩⟩, ?_⟩
  · change R.val.2.length ≤ _
    rw [← List.length_map (f := Prod.fst), c2]; exact i2
  · change (R.val.2.map fun x => x.1.id).Nodup
    have e : (R.val.2.map fun x => x.1.id) = (R.val.2.map Prod.fst).map Entry.id := by rw [List.map_map]; rfl
    rw [e, c2, i1]; exact nod.sublist (List.filter_sublist.map _)
  · have hx' : x.1 ∈ (incidentS z.2 s.p).val := by rw [← c2]; exact List.mem_map_of_mem hx
    obtain ⟨-, -, -, g3⟩ := c3 x hx
    exact ⟨(sub _ hx').1, g3⟩
  · exact still_off (band_same_off ht hZ.sorted hZ'.sorted (off e he h)) fun ps hps => rim_of hA.holds (seat_of hq hA.holds (by rw [← hs.part]; exact he)) hps
  · have pos : 1 ≤ A.q.T + A.Z₀.length / A.q.T := hq.scale.1.trans (Nat.le_add_right _ _)
    have g1 := DynLIS.CubeBlock.K3.one_le_lg A.q.n
    have a := i3.trans (hitC_le hq.bins.2)
    have b := i2.trans (perNode_le hq.bins.2)
    have c := c5.trans (Nat.add_le_add_right (Nat.mul_le_mul b (by omega : _ ≤ 121 * lg A.q.n + A.q.unit PE 0 * (A.q.T + A.Z₀.length / A.q.T))) 1)
    refine (Nat.add_le_add a c).trans ((edit_price (Nat.succ_pos A.q.ws.length) pos).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)))
    unfold hitC nearC; omega

end RangeLIS.BelowHalf.Piece
