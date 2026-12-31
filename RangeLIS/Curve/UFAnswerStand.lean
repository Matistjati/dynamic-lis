import RangeLIS.Curve.UFAnswerMiss

/-!
# `View.Good` and the notes, for a view that shows all terms

**Paper:** `lem:regions`.

| field of `View.Good` | source |
|---|---|
| `high`, `low`, `good`, `ordinary`, `lows`, `names` | `Shown`, `Kinds.tags` |
| `few` | `allOf_few` |
| `cover` | `History.Good.owner`, `Gen.Cut.one` |
| `cells`, `layers`, `pivots` | `Gen.Cut.proper`, `HighTerm.apart`, `HighTerm.few`, `Standing.axes` |
| `below`, `hit` | `Standing.offer`, `Standing.cover` with `η = bits ^ 3` |
| `slope` | `Standing.slope` at the reference (`LayOk`) |
| `deep`, `inside`, `apart`, `sharing` | `Kinds.nodes` |
| `load` | `allOf_load`, `allOf_seen` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind (Meaning Scene Kinds LogKit TermKit HighTerm FlatTerm term_range)

variable {σ τ : Type} {B K D now κ m c π t : ℕ} {N : Ind.Num} {W : Ind.Truth} {I : Ind.Place} {M : Meaning} {Y : Ind.Depth} {L : LogKit} {T : TermKit} {Name : ℤ → Prop} {f : Mat} {Λ : ℤ}

namespace Shown

variable {U : One.View σ τ} {cell : Gen × Term → One.CellS σ τ} {lw : Gen × Term → One.LowS τ}

/-- **The view is right**, and a right note for the pair is one of the group. -/
theorem stand (H : Shown W I M Y T Name f Λ π t κ c m U cell lw) (hS : Scene B N K W I M Y L T D now K) (hl : M.G.levels ≤ K) (hk : Kinds K M T (I.loc W D)) (hπ : I.D₀ ≤ π) (ht : π ≤ t ∧ t ≤ D) (hK : K * (K + 1) ≤ κ ∧ c ≤ κ ∧ K * c * (K * K + 1) ≤ κ) (hQ : 1 ≤ W.Q ∧ W.Q ≤ K) :
    ∃ G : One.Stand σ τ, G.age = m ∧ U.Good G Name f (I.score W t) Λ W.n κ (W.Q - 1) (W.Q / bits W.n ^ 3) κ (κ * (M.load W I t + (I.own W π t).length)) ∧
      ∀ x j a k, 20 * k ≤ W.Q - 1 → I.d ≤ x → x ≤ j → j ≤ I.e → One.Noted G (I.score W t) k x j a → Ind.Noted W.Q W I M Y T t x j a := by
  classical
  have ht' : I.D₀ ≤ t ∧ t ≤ D := ⟨hπ.trans ht.1, ht.2⟩
  obtain ⟨leg, w, ref, w', C1, C2⟩ := H.choice hS ht' hk
  obtain ⟨V, hV⟩ := hk.nodes
  obtain ⟨e1, e2⟩ := H.ends
  obtain ⟨d1, d2⟩ := hS.shows.ends
  set A := his M.G T (I.loc W t) with hA
  set E := los M.G T (I.loc W t) with hE
  have hs : I.loc W t ≤ I.loc W D := Ind.Place.loc_mono ht'.1 ht'.2
  have k1 : K ≤ κ := (Nat.le_mul_of_pos_right _ (Nat.succ_pos K)).trans hK.1
  have aA : ∀ x ∈ A, x ∈ allOf M.G (I.loc W t) ∧ T.high x.2 = true := fun x hx => mem_his.1 hx
  have lay := fun {x} (hx : x ∈ A) {Z} (hZ : Z ∈ (cell x).layers) => H.layer hx hZ
  have box : ∀ x ∈ A, (cell x).box = x.2.dom := fun x hx => (H.cells x (aA x hx).1 (aA x hx).2).1
  have len : ∀ x ∈ A, (cell x).layers.length = W.Q := fun x hx => (H.cells x (aA x hx).1 (aA x hx).2).2.1.trans (H.at_high hS ht' hx).1.few.1.1
  have gens : ∀ x ∈ allOf M.G (I.loc W t), ∀ y ∈ allOf M.G (I.loc W t), x.2 = y.2 → x = y := fun x hx y hy e => by
    obtain ⟨a1, a2⟩ := mem_allOf.1 hx
    obtain ⟨b1, b2⟩ := mem_allOf.1 hy
    exact Prod.ext (hS.good.terms _ _ _ a1 _ b1 _ a2 _ b2 (congrArg Term.name e)).1 e
  -- different terms have different names of layers
  have tags : ∀ x ∈ A, ∀ y ∈ A, ∀ γ γ', T.tag x.2 γ = T.tag y.2 γ' → x = y ∧ γ = γ' := fun x hx y hy γ γ' e => by
    have a := mem_allOf.1 (aA x hx).1
    have b := mem_allOf.1 (aA y hy).1
    obtain ⟨p, q⟩ := hk.tags _ _ a.1 _ a.2 _ b.1 _ b.2 _ _ e
    exact ⟨gens x (aA x hx).1 y (aA y hy).1 p, q⟩
  have inj : ∀ x ∈ A, ∀ y ∈ A, cell x = cell y → x = y := fun x hx y hy e => by
    obtain ⟨Z, hZ⟩ := List.exists_mem_of_length_pos (show 0 < (cell x).layers.length by rw [len x hx]; exact hQ.1)
    obtain ⟨γ, _, -, -, a⟩ := lay hx hZ
    obtain ⟨γ', _, -, -, b⟩ := lay hy (e ▸ hZ)
    exact (tags x hx y hy γ γ' (a.name.symm.trans b.name)).1
  -- the term of a cell
  obtain ⟨back, hb⟩ : ∃ back : One.CellS σ τ → Term, ∀ x ∈ A, back (cell x) = x.2 := by
    refine ⟨fun C => if h : ∃ x ∈ A, cell x = C then h.choose.2 else ⟨0, ⟨0, 0, 0, 0⟩⟩, fun x hx => ?_⟩
    have h : ∃ y ∈ A, cell y = cell x := ⟨x, hx, rfl⟩
    dsimp only; rw [dif_pos h]; exact congrArg Prod.snd (inj _ h.choose_spec.1 x hx h.choose_spec.2)
  have nodes : (M.G.V (I.loc W t)).flatMap (fun g => g.terms.filter T.high) = A.map Prod.snd := by
    rw [hA]; unfold his allOf
    generalize M.G.V (I.loc W t) = Vs
    induction Vs with
    | nil => rfl
    | cons g Vs ih => rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.map_append, ih, List.filter_map, List.map_map]; congr 1; simp [Function.comp_def]
  have hV' := hV _ hs
  dsimp only at hV'
  rw [nodes] at hV'
  have nd := fun x (hx : x ∈ A) => hV' x.2 (List.mem_map_of_mem hx)
  have ends : ∀ x ∈ A, _ := fun x hx => H.at_high hS ht' hx
  let G : One.Stand σ τ := ⟨A.map cell, E.map lw, leg, ref, ⟨fun C => V.dep (back C), fun C => V.lo (back C), fun C => V.hi (back C)⟩, w, w', m⟩
  have mG : ∀ C ∈ G.cells, ∃ x ∈ A, cell x = C := fun C hC => List.mem_map.1 hC
  have mL : ∀ Z ∈ G.lows, ∃ x ∈ E, lw x = Z := fun C hC => List.mem_map.1 hC
  have own : ∀ x j, I.d ≤ x → x ≤ j → j ≤ I.e → ∃ y ∈ allOf M.G (I.loc W t), y.2.dom.Owns x j := fun x j h1 h2 h3 => (allOf_owner hS.good).1 (d1 ▸ h1) h2 (d2 ▸ h3)
  have fexit : ∀ j, G.cells.filter (fun C => One.exit j C.box) = (((allOf M.G (I.loc W t)).filter fun x => One.exit j x.2.dom).filter fun x => T.high x.2).map cell := fun j => by
    show (A.map cell).filter _ = _
    rw [List.filter_map, List.filter_filter, hA]; unfold his; rw [List.filter_filter]
    congr 1
    refine List.filter_congr fun x hx => ?_
    cases hh : T.high x.2
    · simp
    · simp only [Function.comp_apply, (H.cells x hx hh).1, Bool.and_true, Bool.true_and]
  have fexit' : ∀ j, G.lows.filter (fun C => One.exit j C.box) = (((allOf M.G (I.loc W t)).filter fun x => One.exit j x.2.dom).filter fun x => !T.high x.2).map lw := fun j => by
    show (E.map lw).filter _ = _
    rw [List.filter_map, List.filter_filter, hE]; unfold los; rw [List.filter_filter]
    congr 1
    refine List.filter_congr fun x hx => ?_
    cases hh : T.high x.2
    · simp only [Function.comp_apply, (H.lows x hx hh).2.1, Bool.not_false, Bool.and_true, Bool.true_and]
    · simp
  refine ⟨G, rfl, ?_, ?_⟩
  · have hd : ∀ {j : ℤ}, U.d ≤ j → j ≤ U.e → I.d ≤ j ∧ j ≤ I.e := fun h1 h2 => ⟨e1 ▸ h1, e2 ▸ h2⟩
    have few : ∀ j, ((allOf M.G (I.loc W t)).filter fun x => One.exit j x.2.dom).length ≤ κ := fun j =>
      ((allOf_few hS.good _ j).trans (Nat.mul_le_mul_right _ hl)).trans hK.1
    refine {
      high := fun j h1 h2 => ⟨by rw [fexit]; exact (H.high j (hd h1 h2).1 (hd h1 h2).2).1, (H.high j (hd h1 h2).1 (hd h1 h2).2).2⟩
      low := fun j h1 h2 => ⟨by rw [fexit']; exact (H.low j (hd h1 h2).1 (hd h1 h2).2).1, (H.low j (hd h1 h2).1 (hd h1 h2).2).2⟩
      few := fun j _ _ => ⟨by rw [fexit, List.length_map]; exact (List.length_filter_le _ _).trans (few j), by rw [fexit', List.length_map]; exact (List.length_filter_le _ _).trans (few j)⟩
      cover := fun x j h1 h2 h3 => ?_
      cells := fun C hC => ?_
      lows := fun Z hZ => ?_
      names := ?_
      layers := fun C hC => ?_
      pivots := fun C hC Z hZ => ?_
      good := fun C hC Z hZ => ?_
      below := fun C hC Z hZ x j p hx p1 p2 => ?_
      hit := fun C hC x j hx => ?_
      slope := fun C hC Z hZ x p h1 h2 h3 h4 => ?_
      deep := fun C hC => ?_
      inside := fun C hC => ?_
      apart := fun C hC C' hC' => ?_
      sharing := fun C hC => ?_
      ordinary := fun Z hZ => ?_
      load := ?_ }
    · obtain ⟨y, hy, o⟩ := own x j (e1 ▸ h1) h2 (e2 ▸ h3)
      cases hh : T.high y.2 with
      | true => exact .inl ⟨_, List.mem_map_of_mem (mem_his.2 ⟨hy, hh⟩), by rw [box y (mem_his.2 ⟨hy, hh⟩)]; exact o.1⟩
      | false => exact .inr ⟨_, List.mem_map_of_mem (mem_los.2 ⟨hy, hh⟩), by rw [(H.lows y hy hh).2.1]; exact o.1⟩
    · obtain ⟨x, hx, rfl⟩ := mG C hC
      obtain ⟨hh, -, ⟨⟨q1, q2⟩, q3, q4⟩, q5, q6⟩ := ends x hx
      rw [box x hx, e1, e2]; exact ⟨⟨q5, q1⟩, hh.apart, q2, q6⟩
    · obtain ⟨x, hx, rfl⟩ := mL Z hZ
      obtain ⟨m1, m2⟩ := mem_los.1 hx
      obtain ⟨a, b⟩ := mem_allOf.1 m1
      obtain ⟨-, q⟩ := term_range hS.good a b
      rw [(H.lows x m1 m2).2.1, e1, e2, ← d1, ← d2]; exact q
    · show (((A.map cell).flatMap One.CellS.layers).map One.LayerS.name).Nodup
      rw [List.flatMap_map, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [H.names hx]
        exact (List.nodup_range).map_on fun γ _ γ' _ e => (tags x hx x hx γ γ' e).2
      · refine ((allOf_nodup hS.good).filter _).imp_of_mem fun {x y} hx hy ne => ?_
        intro ν h1 h2
        replace h1 : ν ∈ (cell x).layers.map One.LayerS.name := h1
        replace h2 : ν ∈ (cell y).layers.map One.LayerS.name := h2
        rw [H.names hx] at h1
        rw [H.names hy] at h2
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 h1
        obtain ⟨γ', -, e⟩ := List.mem_map.1 h2
        exact ne (tags x hx y hy γ γ' e.symm).1
    · obtain ⟨x, hx, rfl⟩ := mG C hC
      rw [len x hx]; omega
    · obtain ⟨x, hx, rfl⟩ := mG C hC
      obtain ⟨γ, l, h1, h2, z⟩ := lay hx hZ
      obtain ⟨_, st⟩ := (ends x hx).1.stand
      rw [z.axes.1, z.axes.2]; exact (st.axes l (List.mem_of_getElem? h1)).1.2.1
    · obtain ⟨x, hx, rfl⟩ := mG C hC
      obtain ⟨γ, l, h1, h2, z⟩ := lay hx hZ
      obtain ⟨a, b, -⟩ := C1 x hx γ l Z h1 h2
      show Z.Good (cell x).box Name f (leg Z.name) κ (w Z.name) m
      rw [box x hx, a]; exact b
    · obtain ⟨x', hx', rfl⟩ := mG C hC
      obtain ⟨γ, l, h1, h2, z⟩ := lay hx' hZ
      obtain ⟨-, -, ⟨a1, a2⟩, -⟩ := C1 x' hx' γ l Z h1 h2
      rw [box x' hx'] at hx
      rw [z.axes.1] at p1
      rw [z.axes.2] at p2
      obtain ⟨hh, ⟨s1, s2⟩, -⟩ := ends x' hx'
      obtain ⟨_, st⟩ := hh.stand
      show (leg Z.name).A x p + (leg Z.name).C p j ≤ _
      rw [a1 x p (feas_full.2 ⟨hx.1, p1, p2⟩), a2 p j (feas_full.2 ⟨⟨p1, p2⟩, hx.2⟩)]
      exact (st.offer l (List.mem_of_getElem? h1) t x j p s1 s2 hx p1 p2).1
    · obtain ⟨x', hx', rfl⟩ := mG C hC
      rw [box x' hx'] at hx
      refine le_trans (le_of_eq ?_) (H.miss hS ht' hx' (leg := leg) (fun γ l Z h1 h2 => (C1 x' hx' γ l Z h1 h2).2.2.1) hx)
      congr!
    · obtain ⟨x', hx', rfl⟩ := mG C hC
      obtain ⟨γ, l, g1, g2, z⟩ := lay hx' hZ
      rw [box x' hx'] at h1 h2
      rw [z.axes.1] at h3
      rw [z.axes.2] at h4
      exact (C1 x' hx' γ l Z g1 g2).2.2.2 x p h1 h2 h3 h4
    · obtain ⟨x, hx, rfl⟩ := mG C hC
      show V.dep (back (cell x)) < κ
      rw [hb x hx]; exact (nd x hx).1.1.trans_le k1
    · obtain ⟨x, hx, rfl⟩ := mG C hC
      show (V.lo (back (cell x)) ≤ _ ∧ _ ≤ V.hi (back (cell x))) ∧ V.lo (back (cell x)) ≤ _ ∧ _ ≤ V.hi (back (cell x))
      rw [hb x hx, box x hx]; exact (nd x hx).1.2
    · obtain ⟨x, hx, rfl⟩ := mG C hC
      obtain ⟨y, hy, rfl⟩ := mG C' hC'
      show V.dep (back (cell x)) = V.dep (back (cell y)) → (V.lo (back (cell x)) = V.lo (back (cell y)) ∧ V.hi (back (cell x)) = V.hi (back (cell y))) ∨ V.hi (back (cell x)) < V.lo (back (cell y)) ∨ V.hi (back (cell y)) < V.lo (back (cell x))
      rw [hb x hx, hb y hy]; exact (nd x hx).2.1 _ (List.mem_map_of_mem hy)
    · obtain ⟨x, hx, rfl⟩ := mG C hC
      refine le_trans (le_of_eq ?_) ((nd x hx).2.2.trans k1)
      show ((A.map cell).filter fun C' => decide (V.dep (back C') = V.dep (back (cell x)) ∧ V.lo (back C') = V.lo (back (cell x)) ∧ V.hi (back C') = V.hi (back (cell x)))).length = _
      rw [List.filter_map, List.filter_map, List.length_map, List.length_map, hb x hx]
      congr 1
      exact List.filter_congr fun y hy => by simp only [Function.comp_apply, hb y hy]
    · obtain ⟨x, hx, rfl⟩ := mL Z hZ
      obtain ⟨m1, m2⟩ := mem_los.1 hx
      obtain ⟨a, b⟩ := C2 x hx
      show (lw x).side.Good (One.half (lw x).box) Name f (ref (lw x).name) _ κ (w' (lw x).name) m
      rw [(H.lows x m1 m2).2.1, a]; exact b
    · -- the ages
      set h : Gen × Term → ℕ := fun x => M.PC x.2 + evs (I.seen W x.2.dom) π t with eh
      have wt : ∀ x : Gen × Term, wtOf c W I M π t x.2 ≤ κ + c * h x := fun x => by
        have : wtOf c W I M π t x.2 = c + c * h x := by unfold wtOf; rw [eh]; ring
        rw [this]; exact Nat.add_le_add_right hK.2.1 _
      have s1 : ((G.cells.flatMap One.CellS.layers).map fun Y => G.w Y.name - κ).sum ≤ K * c * (A.map h).sum := by
        show (((A.map cell).flatMap One.CellS.layers).map fun Y => w Y.name - κ).sum ≤ _
        rw [List.flatMap_map, sum_flat]
        refine le_trans (le_of_eq ?_) (excess (fun x => wtOf c W I M π t x.2) h (fun x => (cell x).layers.length) (κ := κ) A fun x hx => ⟨by rw [len x hx]; exact hQ.2, wt x⟩)
        refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
        rw [List.map_congr_left (g := fun _ => wtOf c W I M π t x.2 - κ) fun Z hZ => ?_, List.map_const', List.sum_replicate, smul_eq_mul]
        obtain ⟨γ, l, h1, h2, -⟩ := lay hx hZ
        rw [(C1 x hx γ l Z h1 h2).1]
      have s2 : (G.lows.map fun Z => G.w' Z.name - κ).sum ≤ K * c * (E.map h).sum := by
        show ((E.map lw).map fun Z => w' Z.name - κ).sum ≤ _
        rw [List.map_map]
        refine le_trans (le_of_eq ?_) (excess (fun x => wtOf c W I M π t x.2) h (fun _ => 1) (κ := κ) E fun x _ => ⟨hQ.1.trans hQ.2, wt x⟩)
        refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
        simp only [Function.comp_apply, (C2 x hx).1, one_mul]
      have s3 : (A.map h).sum + (E.map h).sum = ((allOf M.G (I.loc W t)).map h).sum := by
        rw [hA, hE]; unfold his los
        generalize allOf M.G (I.loc W t) = Xs
        induction Xs with
        | nil => rfl
        | cons x Xs ih => cases hh : T.high x.2 <;> simp [List.filter_cons, hh] <;> omega
      have s4 : ((allOf M.G (I.loc W t)).map h).sum = M.load W I t + ((allOf M.G (I.loc W t)).map fun x => evs (I.seen W x.2.dom) π t).sum := by
        have := allOf_load (G := M.G) (s := I.loc W t) M.PC fun g hg C hC hs => (hk.small _ g hg C hC hs).1
        unfold Ind.Meaning.load
        rw [← this, eh, List.sum_map_add]
      have s5 := (allOf_seen hS.shows hS.good hπ ht.1 (ht.2.trans hS.dates.2) (I.loc W t)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K hl))
      refine (Nat.add_le_add s1 s2).trans ?_
      rw [← Nat.mul_add, s3, s4]
      generalize ((allOf M.G (I.loc W t)).map fun x => evs (I.seen W x.2.dom) π t).sum = u at s5 ⊢
      generalize (I.own W π t).length = o at s5 ⊢
      calc K * c * (M.load W I t + u) ≤ K * c * ((K * K + 1) * (M.load W I t + o)) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (K * K * M.load W I t)])
        _ = K * c * (K * K + 1) * (M.load W I t + o) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hK.2.2
  · intro x j a k hk' x1 x2 x3 hn
    obtain ⟨n1, n2, n3, n4⟩ := hn
    refine ⟨?_, fun g hg C hC hh hx => ?_⟩
    · -- all entries belong to one cell
      rcases List.eq_nil_or_concat a with rfl | ⟨a', c', ea⟩
      · exact Nat.zero_le _
      obtain ⟨_, hC, o, -⟩ := n2 c'.1 (List.mem_map_of_mem (by rw [ea]; simp))
      obtain ⟨y, hy, rfl⟩ := mG _ hC
      rw [box y hy] at o
      rw [← len y hy, ← List.length_map (as := a) (f := Prod.fst), ← List.length_map (as := (cell y).layers) (f := One.LayerS.name)]
      refine (n1.subperm fun ν hν => ?_).length_le
      obtain ⟨_, hC', o', q⟩ := n2 ν hν
      obtain ⟨y', hy', rfl⟩ := mG _ hC'
      rw [box y' hy'] at o'
      rw [(allOf_owner hS.good).2 y (aA y hy).1 y' (aA y' hy').1 ⟨o, x2⟩ ⟨o', x2⟩]; exact q
    · have hy : (g, C) ∈ A := mem_his.2 ⟨mem_allOf.2 ⟨hg, hC⟩, hh⟩
      have hb' : (cell (g, C)).box.Has x j := by rw [box _ hy]; exact hx
      refine ⟨fun γ l h1 s h2 => ?_, ?_⟩
      · obtain ⟨Z, z1, z2⟩ := (H.cells _ (aA _ hy).1 hh).2.2 γ l h1
        have := n3 _ (List.mem_map_of_mem hy) hb' Z (List.mem_of_getElem? z1) s (by rw [z2.name]; exact h2)
        obtain ⟨-, -, ⟨a1, a2⟩, -⟩ := C1 _ hy γ l Z h1 z1
        have q : {p | One.Meets (G.leg Z.name) Z.p₀ Z.p₁ (I.score W t) x j p} = {q | (l.p₀ ≤ q ∧ q ≤ l.p₁) ∧ Y.A C l t x q + Y.C C l t q j = I.score W t x j} := by
          ext q
          simp only [Set.mem_setOf_eq, One.Meets, z2.axes.1, z2.axes.2]
          refine and_congr_right fun hq => ?_
          rw [show (G.leg Z.name).A x q = _ from a1 x q (feas_full.2 ⟨hx.1, hq⟩), show (G.leg Z.name).C q j = _ from a2 q j (feas_full.2 ⟨hq, hx.2⟩)]
        rwa [q] at this
      · have := n4 _ (List.mem_map_of_mem hy) hb'
        have e : (cell (g, C)).layers.countP (fun Y => decide (List.lookup Y.name a = none)) = (List.range (T.stand C).length).countP fun γ => decide (List.lookup (T.tag C γ) a = none) := by
          have h := congrArg (List.countP fun ν => decide (List.lookup ν a = none)) (H.names hy)
          rw [List.countP_map, List.countP_map] at h; exact h
        rw [← e, (ends _ hy).1.few.1.1]; omega

end Shown

end RangeLIS.Curve.Quest
