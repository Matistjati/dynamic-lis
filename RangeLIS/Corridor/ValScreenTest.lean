module

public import RangeLIS.Corridor.ValScreenPair

/-!
# The test of a list of ordered boxes as a pure function

* `corner_val`: one round of stage 3 compares every open trial with the difference at its corner (`fixT`).
* `test_val`: `test` is `finish`, box by box, on the panes and the answers of `agree`.
* `tested`: every box with its pane and its answer from stages 1 and 2, and what is known about them (`Known`).
* `finish_some`, `finish_none`: a kept answer is a constant of the difference; a lost one was lost by `agree`, or the difference is not
  constant.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V8

open Steps

variable {C : Type} {n : ℕ} {S : Block C → View → Prop} {V : Lvl C} {b : Block C} {v : View} {rev : Bool}

/-! ### Stage 3 -/

/-- One round of stage 3 for one trial; `D` is the difference. -/
def fixT (D : ℕ → ℕ → ℤ) (far : Bool) (t : Trial) : Trial :=
  if t.open = true then
    if t.ans.getD 0 = D (cornerOf t.box far).1 (cornerOf t.box far).2 then t else { t with ans := none }
  else t

theorem val_cornerAsks (far : Bool) : ∀ ts : List Trial, (cornerAsks far ts).val =
    (ts.filter Trial.open).map fun t => pairAsk (cornerOf t.box far).1 (cornerOf t.box far).2
  | [] => rfl
  | t :: ts => by
    simp only [cornerAsks, val_bind, val_pure, val_cornerAsks far ts, List.filter_cons]
    split_ifs <;> rfl

theorem cornerFix_val {K : Ker} {E D₀ : ℕ → ℕ → ℤ} (hK : ∀ x z, (kerAt K x z).val = D₀ x z) (far : Bool) :
    ∀ (ts : List Trial) (ps : List Path),
      List.Forall₂ (fun t p => p.score = E (cornerOf t.box far).1 (cornerOf t.box far).2) (ts.filter Trial.open) ps →
      (cornerFix K far ts ps).val = ts.map (fixT (fun x z => E x z - D₀ x z) far)
  | [], _, _ => by simp [cornerFix]
  | t :: ts, ps, h => by
    by_cases ho : t.open = true
    · rw [List.filter_cons_of_pos ho] at h
      cases h with
      | cons h1 h2 =>
        simp only [cornerFix, val_bind, ho, ite_true, val_pure, hK, List.map_cons, fixT, h1, cornerFix_val hK far ts _ h2]
    · rw [List.filter_cons_of_neg ho] at h
      simp only [cornerFix, val_bind, val_pure, ho, List.map_cons, fixT, cornerFix_val hK far ts _ h, Bool.false_eq_true, ite_false]

theorem fixT_box (D : ℕ → ℕ → ℤ) (far : Bool) (t : Trial) : (fixT D far t).box = t.box ∧ (fixT D far t).apart = t.apart := by
  unfold fixT; split_ifs <;> exact ⟨rfl, rfl⟩

/-- What stage 3 needs of its trials. -/
def TrialsOK (n : ℕ) (ts : List Trial) : Prop :=
  Batch n (ts.map Trial.box) ∧ ∀ t ∈ ts, t.apart = true → t.box.x1 ≤ t.box.z0

theorem TrialsOK.fix {ts : List Trial} (h : TrialsOK n ts) (D : ℕ → ℕ → ℤ) (far : Bool) : TrialsOK n (ts.map (fixT D far)) := by
  refine ⟨?_, fun t' ht' => ?_⟩
  · rw [List.map_map, show Trial.box ∘ fixT D far = Trial.box from funext fun t => (fixT_box D far t).1]
    exact h.1
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    rw [(fixT_box D far t).1, (fixT_box D far t).2]
    exact h.2 t ht

/-- The asks of a round of stage 3 are asks that `paths` may be given, and in order. -/
theorem TrialsOK.asks {ts : List Trial} (h : TrialsOK n ts) (b : Block C) (rev far : Bool) :
    (∀ t ∈ ts.filter Trial.open, (cornerOf t.box far).1 ≤ (cornerOf t.box far).2) ∧
    (∀ a ∈ (cornerAsks far ts).val, AskOK n b rev a) ∧ (cornerAsks far ts).val.Pairwise Ask.Le ∧
    (cornerAsks far ts).val.length ≤ ts.length := by
  have hG : ∀ t ∈ ts, t.box.Good ∧ t.box.z1 ≤ n := fun t ht => h.1.1 _ (List.mem_map_of_mem ht)
  have hf : ∀ t ∈ ts.filter Trial.open, (cornerOf t.box far).1 ≤ (cornerOf t.box far).2 ∧ (cornerOf t.box far).2 ≤ n := by
    intro t ht
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
    have h3 := h.2 t h1 (Bool.and_eq_true_iff.1 h2).1
    obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := hG t h1
    cases far <;> simp only [cornerOf, ite_true, Bool.false_eq_true, ite_false] <;> omega
  rw [val_cornerAsks]
  refine ⟨fun t ht => (hf t ht).1, fun a ha => ?_, ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact askOK_pair b rev (hf t ht).1 (hf t ht).2
  · refine List.pairwise_map.2 (((List.pairwise_map.1 h.1.2).sublist List.filter_sublist).imp_of_mem fun {t t'} ht ht' hlt => ?_)
    obtain ⟨⟨g1, g2, _⟩, _⟩ := hG t (List.mem_filter.1 ht).1
    obtain ⟨⟨g3, g4, _⟩, _⟩ := hG t' (List.mem_filter.1 ht').1
    obtain ⟨g5, g6⟩ := hlt
    cases far <;> simp only [cornerOf, ite_true, Bool.false_eq_true, ite_false] <;> exact pairAsk_le (by omega) (by omega)
  · rw [List.length_map]; exact List.length_filter_le _ _

theorem corner_val (hV : LvlGood n S V) (hP : PathsGood n S V) (hb : S b v) (far : Bool) {ts : List Trial} (h : TrialsOK n ts) :
    (corner V b rev far ts).val = ts.map (fixT (dif n v rev) far) := by
  have F := hV.frame b v hb
  obtain ⟨hf, h1, h2, _⟩ := h.asks b rev far
  have hp := hP b v hb rev _ h1 h2
  simp only [corner, val_bind]
  refine cornerFix_val (E := v.C n rev) (D₀ := v.C₀ n rev) (fun x z => by rw [F.ker, kerAt_val]; rfl) far ts _ ?_
  rw [val_cornerAsks, List.forall₂_map_left_iff] at hp
  rw [val_cornerAsks]
  refine List.forall₂_iff_zip.2 ⟨hp.length_eq, fun {t p} hz => ?_⟩
  exact now_score (hf t (List.of_mem_zip hz).1) ((List.forall₂_iff_zip.1 hp).2 hz)

/-! ### All stages -/

/-- The first and the last pair of a box. -/
def asksOf (q : Box) : Ask × Ask := (pairAsk q.x0 q.z0, pairAsk q.x1 q.z1)

theorem val_boxAsks : ∀ qs : List Box, (boxAsks qs).val = (qs.map asksOf).flatMap fun a => [a.1, a.2]
  | [] => rfl
  | q :: qs => by simp [boxAsks, val_boxAsks qs, asksOf, pairAsk]

theorem Batch.asks {qs : List Box} (h : Batch n qs) : (∀ a ∈ qs.map asksOf, AskOK n b rev a.1 ∧ AskOK n b rev a.2) ∧
    ((qs.map asksOf).flatMap fun a => [a.1, a.2]).Pairwise Ask.Le := by
  constructor
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := h.1 q hq
    exact ⟨askOK_pair b rev g3 (g2.trans g5), askOK_pair b rev g4 g5⟩
  · rw [List.flatMap_map, List.pairwise_flatMap]
    refine ⟨fun q hq => ?_, h.2.imp_of_mem fun {q q'} hq hq' hlt a ha a' ha' => ?_⟩
    · obtain ⟨⟨g1, g2, _⟩, _⟩ := h.1 q hq
      simpa [asksOf] using pairAsk_le g1 g2
    · obtain ⟨⟨g1, g2, _⟩, _⟩ := h.1 q hq
      obtain ⟨⟨g3, g4, _⟩, _⟩ := h.1 q' hq'
      obtain ⟨g5, g6⟩ := hlt
      simp only [asksOf, List.mem_cons, List.not_mem_nil, or_false] at ha ha'
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> exact pairAsk_le (by omega) (by omega)

/-- The panes of a list of boxes, and the answers of stages 1 and 2. -/
def panesOf (V : Lvl C) (b : Block C) (rev : Bool) (qs : List Box) : List Pane := (panes V b rev (boxAsks qs).val).val
def agreed (V : Lvl C) (b : Block C) (rev : Bool) (qs : List Box) : List (Option ℤ) := (agree V b rev (panesOf V b rev qs)).val

/-- What stages 1 and 2 promise for an answer. -/
def Says (n : ℕ) (v : View) (rev : Bool) (p : Pane) (o : Option ℤ) : Prop :=
  ∀ c, o = some c → Flat n v rev (p.now0.bd, p.now1.bd) ∧ Flat n v rev (p.old0.bd, p.old1.bd) ∧
    p.now0.score - p.old0.score = c ∧ p.now1.score - p.old1.score = c

/-- Every box with its pane and its answer from stages 1 and 2. -/
def tested (V : Lvl C) (b : Block C) (rev : Bool) (qs : List Box) : List (Box × (Pane × Option ℤ)) :=
  qs.zip ((panesOf V b rev qs).zip (agreed V b rev qs))

theorem zip3 {α β γ : Type} {R : α → β → Prop} {R' : β → γ → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) :
    ∀ {r : List γ}, List.Forall₂ R' m r → (l.zip (m.zip r)).map Prod.fst = l ∧ (l.zip (m.zip r)).map (fun t => t.2.2) = r ∧
      ∀ t ∈ l.zip (m.zip r), R t.1 t.2.1 ∧ R' t.2.1 t.2.2 := by
  induction h with
  | nil => intro r h; cases h; simp
  | cons h1 _ ih =>
    intro r h
    cases h with
    | cons h3 h4 =>
      obtain ⟨i1, i2, i3⟩ := ih h4
      refine ⟨by simp [i1], by simp [i2], fun t ht => ?_⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨h1, h3⟩
      · exact i3 t ht

section
variable (h2 : AgreeStmt) (hV : LvlGood n S V) (hP : PathsGood n S V) (hb : S b v) {qs : List Box} (hq : Batch n qs)
include h2 hV hP hb hq

theorem tested_spec : (tested V b rev qs).map Prod.fst = qs ∧ (tested V b rev qs).map (fun t => t.2.2) = agreed V b rev qs ∧
    ∀ t ∈ tested V b rev qs, Four n v rev t.1 t.2.1 ∧ Says n v rev t.2.1 t.2.2 := by
  obtain ⟨a1, a2⟩ := hq.asks (b := b) (rev := rev)
  obtain ⟨g1, g2⟩ := h2 C n S V hV hP b v hb rev _ a1 a2
  rw [← val_boxAsks] at g1 g2
  exact zip3 ((List.forall₂_map_left_iff.1 g1).imp fun q p h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) g2

end

/-- The answer of `test` for a box `q` with the pane `p` and the answer `o` of stages 1 and 2. -/
def finish (D : ℕ → ℕ → ℤ) (t : Box × (Pane × Option ℤ)) : Option ℤ :=
  (fixT D false (fixT D true ⟨t.1, t.2.2, missB t.2.1⟩)).ans

/-- The trials with which stage 3 begins. -/
def trials (V : Lvl C) (b : Block C) (rev : Bool) (qs : List Box) : List Trial :=
  (tested V b rev qs).map fun t => ⟨t.1, t.2.2, missB t.2.1⟩

theorem trials_ok (h0 : FactsStmt) (h1 : CanonOptStmt) (h2 : AgreeStmt) (hV : LvlGood n S V) (hP : PathsGood n S V) (hb : S b v)
    {qs : List Box} (hq : Batch n qs) : TrialsOK n (trials V b rev qs) := by
  obtain ⟨e1, _, e3⟩ := tested_spec (rev := rev) h2 hV hP hb hq
  refine ⟨by rw [trials, List.map_map]; exact e1.symm ▸ hq, fun t ht hm => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ht
  have H := (e3 w hw).1
  exact H.apart h0 h1 (hV.frame b v hb) (hq.1 _ (e1 ▸ List.mem_map_of_mem hw)).1 (H.missB.1 hm)

theorem test_val (h0 : FactsStmt) (h1 : CanonOptStmt) (h2 : AgreeStmt) (hV : LvlGood n S V) (hP : PathsGood n S V) (hb : S b v)
    {qs : List Box} (hq : Batch n qs) : (test V b rev qs).val = (tested V b rev qs).map (finish (dif n v rev)) := by
  have hT := trials_ok (rev := rev) h0 h1 h2 hV hP hb hq
  have e : (test V b rev qs).val =
      ((corner V b rev false (corner V b rev true (trials V b rev qs)).val).val).map Trial.ans := by
    simp only [test, val_bind, val_mapL, val_zipL, val_traverseL]; rfl
  rw [e, corner_val hV hP hb true hT, corner_val hV hP hb false (hT.fix _ _), trials, List.map_map, List.map_map, List.map_map]
  rfl

/-! ### One answer -/

theorem finish_eq (D : ℕ → ℕ → ℤ) (q : Box) (p : Pane) (o : Option ℤ) : finish D (q, p, o) =
    if missB p = true then o.filter fun c => decide (c = D q.x0 q.z1 ∧ c = D q.x1 q.z0) else o := by
  cases o with
  | none => simp [finish, fixT, Trial.open]
  | some c =>
    by_cases hm : missB p = true
    · have e : ∀ (far : Bool) (c : ℤ), fixT D far ⟨q, some c, true⟩ =
          if c = D (cornerOf q far).1 (cornerOf q far).2 then ⟨q, some c, true⟩ else ⟨q, none, true⟩ := fun far c => by
        simp [fixT, Trial.open]
      have e' : ∀ far : Bool, fixT D far ⟨q, none, true⟩ = ⟨q, none, true⟩ := fun far => by simp [fixT, Trial.open]
      simp only [finish, hm, ite_true, Option.filter, e]
      by_cases h3 : c = D (cornerOf q true).1 (cornerOf q true).2
      · by_cases h4 : c = D (cornerOf q false).1 (cornerOf q false).2
        · rw [ite_eq_left h3, e, ite_eq_left h4, ite_eq_left (decide_eq_true ⟨h3, h4⟩)]
        · rw [ite_eq_left h3, e, ite_eq_right h4, ite_eq_right fun h => h4 (of_decide_eq_true h).2]
      · rw [ite_eq_right h3, e', ite_eq_right fun h => h3 (of_decide_eq_true h).1]
    · simp [finish, fixT, Trial.open, hm]

end RangeLIS.Corridor.Alg.V8
