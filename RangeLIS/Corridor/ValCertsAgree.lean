module

public import RangeLIS.Corridor.ValCertsList
public import RangeLIS.Corridor.PathsBisect

/-!
# Stages 1 and 2 of the certificate (`AgreeStmt`)

The canonical paths of ordered asks are ordered at every boundary (`canonMonoStmt`), for the present and for the snapshot. So the pairs
of paths are pairs `certs` may be given, and they come in order.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V5

open Steps

variable {C : Type} {n : ℕ} {v : View} {rev : Bool}

/-- The boundaries of the two present paths, and of the two snapshot paths, of a pane. -/
def nowPair (p : Pane) : List ℕ × List ℕ := (p.now0.bd, p.now1.bd)
def oldPair (p : Pane) : List ℕ × List ℕ := (p.old0.bd, p.old1.bd)

/-- `IsNow` and `IsOld` without the score, for any transfers. -/
def IsCan (k : ℕ) (A P : ℕ → ℕ → ℕ → ℤ) (u : Word) (a : Ask) (l : List ℕ) : Prop :=
  l.length = k + 1 ∧ Canon A k P (wt u a.job.toReq) a.job.box (bdF l) a.x

theorem IsCan.of_now {a : Ask} {p : Path} (h : IsNow n v rev a p) : IsCan v.k (v.A n rev) (v.P n rev) (v.next n rev) a p.bd :=
  ⟨h.1, h.2.1⟩

theorem IsCan.of_old {a : Ask} {p : Path} (h : IsOld n v rev a p) : IsCan v.k (v.A₀ n rev) (v.P₀ n rev) (v.next n rev) a p.bd :=
  ⟨h.1, h.2.1⟩

/-- What the order of the paths needs of an ask. -/
def AskIn (n : ℕ) (a : Ask) : Prop := a.job.box.Good ∧ a.job.box.z1 ≤ n ∧ a.job.box.x0 ≤ a.x ∧ a.x ≤ a.job.box.x1

theorem AskIn.of_ok {b : Block C} {a : Ask} (h : AskOK n b rev a) : AskIn n a :=
  ⟨h.1.1, h.1.2.1.trans h.1.2.2.1, h.2.1, h.2.2.1⟩

section
variable {k : ℕ} {A P : ℕ → ℕ → ℕ → ℤ} {u : Word}

/-- The canonical paths of ordered asks are ordered. -/
theorem IsCan.mono (hk : 1 ≤ k) (hA : ∀ t < k, IsTransfer (A t)) (hP : ∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t) ∧ Joins A t (P t))
    {a a' : Ask} {l l' : List ℕ} (h : AskIn n a) (h' : AskIn n a') (hle : a.Le a') (hl : IsCan k A P u a l)
    (hl' : IsCan k A P u a' l') : ∀ t ≤ k, bdF l t ≤ bdF l' t := by
  have hx : a.x ≤ a'.x := by
    rcases hle with h1 | h1
    · exact h1.2
    · exact h.2.2.2.trans (h1.1.trans h'.2.2.1)
  refine canonMonoStmt k A P _ _ a.job.box a'.job.box _ _ a.x a'.x hk hA hP h.1 h'.1 ?_ h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2 hx hl.2 hl'.2
  rcases hle with h1 | h1
  · exact .inl ⟨congrArg Req.box h1.1, by rw [h1.1]⟩
  · exact .inr h1

/-- Two ordered asks make a pair of paths. -/
theorem IsCan.pair (hk : 1 ≤ v.k) (hA : ∀ t < v.k, IsTransfer (A t))
    (hP : ∀ t, 1 ≤ t → t ≤ v.k → IsTransfer (P t) ∧ Joins A t (P t)) {a a' : Ask} {l l' : List ℕ} (h : AskIn n a) (h' : AskIn n a')
    (hle : a.Le a') (hl : IsCan v.k A P u a l) (hl' : IsCan v.k A P u a' l') : PairOK n v (l, l') := by
  refine ⟨hl.1, hl'.1, fun t ht => ⟨hl.2.isPath.2.2 t ht, hl'.2.isPath.2.2 t ht⟩, fun t ht => ⟨hl.mono hk hA hP h h' hle hl' t ht, ?_⟩⟩
  exact (hl'.2.isPath.le_of_le ht le_rfl).trans (hl'.2.2.1.1.2.trans h'.2.1)
end

/-! ### The panes -/

/-- What `panes` returns for a pair of asks. -/
def PaneOf (n : ℕ) (v : View) (rev : Bool) (a : Ask × Ask) (p : Pane) : Prop :=
  IsNow n v rev a.1 p.now0 ∧ IsNow n v rev a.2 p.now1 ∧ IsOld n v rev a.1 p.old0 ∧ IsOld n v rev a.2 p.old1

theorem panes_val (V : Lvl C) (b : Block C) (rev : Bool) (asks : List Ask) :
    (panes V b rev asks).val = (pair4 (paths V b rev asks).val (asks.map fun a => (V.old b rev a).val)).val := by
  simp [panes]

theorem panes_spec {S : Block C → View → Prop} {V : Lvl C} (hV : LvlGood n S V) (hp : PathsGood n S V) {b : Block C} (hb : S b v)
    {as : List (Ask × Ask)} (ha : ∀ a ∈ as, AskOK n b rev a.1 ∧ AskOK n b rev a.2) (ho : (flat2 as).Pairwise Ask.Le) :
    List.Forall₂ (PaneOf n v rev) as (panes V b rev (flat2 as)).val := by
  have hall : ∀ a ∈ flat2 as, AskOK n b rev a := by
    intro a h
    obtain ⟨c, hc, rfl | rfl⟩ := mem_flat2.mp h
    · exact (ha c hc).1
    · exact (ha c hc).2
  rw [panes_val]
  refine pair4_forall₂ (hp b v hb rev _ hall ho) ?_
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  exact fun a h => hV.old b v hb rev a (hall a h)

/-- Both families of the panes are lists of pairs that `certs` may be given. -/
theorem panes_ordered (h0 : FactsStmt) {b : Block C} (hf : Frame n b v) {as : List (Ask × Ask)}
    (ha : ∀ a ∈ as, AskOK n b rev a.1 ∧ AskOK n b rev a.2) (ho : (flat2 as).Pairwise Ask.Le) {ps : List Pane}
    (hps : List.Forall₂ (PaneOf n v rev) as ps) :
    ((∀ p ∈ ps.map nowPair, PairOK n v p) ∧ (ps.map nowPair).Pairwise fun p p' => ∀ t ≤ v.k, bdF p.2 t ≤ bdF p'.1 t) ∧
    ((∀ p ∈ ps.map oldPair, PairOK n v p) ∧ (ps.map oldPair).Pairwise fun p p' => ∀ t ≤ v.k, bdF p.2 t ≤ bdF p'.1 t) := by
  obtain ⟨hk, hT, hJ, -⟩ := h0 C n b v hf rev
  have hA : ∀ t < v.k, IsTransfer (v.A n rev t) := fun t _ => (hT t).1
  have hA₀ : ∀ t < v.k, IsTransfer (v.A₀ n rev t) := fun t _ => (hT t).2.1
  have hP : ∀ t, 1 ≤ t → t ≤ v.k → IsTransfer (v.P n rev t) ∧ Joins (v.A n rev) t (v.P n rev t) :=
    fun t h1 h2 => ⟨(hT t).2.2.1, (hJ t h1 h2).1⟩
  have hP₀ : ∀ t, 1 ≤ t → t ≤ v.k → IsTransfer (v.P₀ n rev t) ∧ Joins (v.A₀ n rev) t (v.P₀ n rev t) :=
    fun t h1 h2 => ⟨(hT t).2.2.2, (hJ t h1 h2).2⟩
  obtain ⟨o1, o2⟩ := pairwise_flat2 ho
  have hin : ∀ a ∈ as, AskIn n a.1 ∧ AskIn n a.2 := fun a h => ⟨.of_ok (ha a h).1, .of_ok (ha a h).2⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a, h, h1, h2, -⟩ := mem_right_of_forall₂ hps hp
    exact (IsCan.of_now h1).pair hk hA hP (hin a h).1 (hin a h).2 (o1 a h) (.of_now h2)
  · rw [List.pairwise_map]
    exact pairwise_of_forall₂ (fun a a' p p' h h' hr h1 h2 =>
      (IsCan.of_now h1.2.1).mono hk hA hP h.2 h'.1 hr (.of_now h2.1)) hin hps o2
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a, h, -, -, h1, h2⟩ := mem_right_of_forall₂ hps hp
    exact (IsCan.of_old h1).pair hk hA₀ hP₀ (hin a h).1 (hin a h).2 (o1 a h) (.of_old h2)
  · rw [List.pairwise_map]
    exact pairwise_of_forall₂ (fun a a' p p' h h' hr h1 h2 =>
      (IsCan.of_old h1.2.2.2).mono hk hA₀ hP₀ h.2 h'.1 hr (.of_old h2.2.2.1)) hin hps o2

/-! ### The verdict -/

theorem agree_val (V : Lvl C) (b : Block C) (rev : Bool) (ps : List Pane) : (agree V b rev ps).val =
    (ps.zip ((V.certs b rev (ps.map nowPair)).val.zip (V.certs b rev (ps.map oldPair)).val)).map verdict := by
  simp only [agree, val_bind, val_mapL, zipL_val]; rfl

theorem verdict_some {t : Pane × (Bool × Bool)} {c : ℤ} (h : verdict t = some c) :
    (t.2.1 = true ∧ t.2.2 = true) ∧ t.1.now0.score - t.1.old0.score = c ∧ t.1.now1.score - t.1.old1.score = c := by
  simp only [verdict] at h
  split_ifs at h with h1
  obtain ⟨h2, h3, h4⟩ := h1
  have h5 := Option.some.inj h
  exact ⟨⟨h2, h3⟩, h5, h4.trans h5⟩

end RangeLIS.Corridor.Alg.V5

namespace RangeLIS.Corridor.Alg

open V5 in
theorem agreeStmt (h0 : FactsStmt) : AgreeStmt := by
  intro C n S V hV hp b v hb rev as ha ho ps
  have h1 : List.Forall₂ (PaneOf n v rev) as ps := panes_spec hV hp hb ha ho
  refine ⟨h1, ?_⟩
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := panes_ordered h0 (hV.frame b v hb) ha ho h1
  have u := hV.certs b v hb rev _ a1 a2
  have w := hV.certs b v hb rev _ a3 a4
  rw [List.forall₂_map_left_iff] at u w
  rw [agree_val]
  refine forall₂_zip_map verdict (fun p q hq c hc => ?_) (forall₂_and u w)
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := verdict_some hc
  exact ⟨hq.1 c1, hq.2 c2, c3, c4⟩

end RangeLIS.Corridor.Alg
