import RangeLIS.Machine.SafeAskPaths

/-!
# Word-size conditions of a query (4): the test of a list of ordered boxes

`panes_safe`, `agree_safe`: the present and the snapshot paths of ordered pairs of asks, and stages 1 and 2 of the certificate. The new numbers are differences of two scores, each at
most `3 n`. `corner_safe`: stage 3, a score minus an answer of the snapshot kernel. `test_safe`: all stages. That `certs` and `paths` are asked only what their contracts allow is
`V5.panes_ordered`, `V8.trials_ok` and `V8.TrialsOK.asks`, from the proof that the test is right.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n c : ℕ} {C : Type} {S : Block C → Alg.View → Prop} {V : Lvl C} {d₀ : Block C → Bool → List Mid → Prop} {d₁ : Block C → Bool → Ask → Prop}
  {d₂ : Block C → Bool → List (List ℕ × List ℕ) → Prop} {b : Block C} {v : Alg.View} {rev : Bool}

/-! ### Scores -/

theorem now_score_small (F : Frame n b v) {a : Ask} {p : Alg.Path} (ha : AskOK n b rev a) (hV : Light n a.job.runs) (h : IsNow n v rev a p) : |p.score| ≤ ((3 * n : ℕ) : ℤ) := by
  have := (now_small F rev ha hV h).1
  rwa [show 2 * n + n = 3 * n by omega] at this

theorem old_score_small (F : Frame n b v) {a : Ask} {p : Alg.Path} (ha : AskOK n b rev a) (hV : Light n a.job.runs) (h : IsOld n v rev a p) : |p.score| ≤ ((3 * n : ℕ) : ℤ) := by
  obtain ⟨-, -, h3⟩ := h
  obtain ⟨⟨good, z1, z2, -⟩, x0, x1, -⟩ := ha
  obtain ⟨L, L'⟩ := F.lengths rev
  have G := gain_between (u := dirW n rev v.old) (w := v.next n rev) (m := 2 * n) (by omega) hV good x1
  rw [h3, abs_le]
  change -((3 * n : ℕ) : ℤ) ≤ gain (T (dirW n rev v.old)) _ _ _ ∧ gain (T (dirW n rev v.old)) _ _ _ ≤ ((3 * n : ℕ) : ℤ)
  push_cast at G ⊢
  constructor <;> omega

theorem Ample.sub (hB : Ample σ n c) {x y : ℤ} (hx : |x| ≤ ((3 * n : ℕ) : ℤ)) (hy : |y| ≤ ((3 * n : ℕ) : ℤ)) : σ.fits (x - y) :=
  hB.int ((abs_sub _ _).trans ((add_le_add hx hy).trans (by push_cast; omega)))

/-- A pair of heights has no weight. -/
theorem pairAsk_light (x z : ℕ) : Light n (V8.pairAsk x z).job.runs := fun r hr => by
  rw [show r = ⟨z, z, 0⟩ from List.mem_singleton.1 hr]; simp

/-! ### Two pairs of corner paths -/

theorem panes_safe (hB : Ample σ n c) (hV : LvlGood n S V) (H : LvlSafe n c S V d₀ d₁ d₂) (hb : S b v) {asks : List Ask} (h1 : ∀ a ∈ asks, AskOK n b rev a)
    (h2 : asks.Pairwise Ask.Le) (h3 : ∀ a ∈ asks, Light n a.job.runs) (hc : (panes V b rev asks).cost ≤ c) : panes.Safe σ C V b rev asks d₀ d₁ d₂ := by
  simp only [panes, cost_bind, cost_tick] at hc
  refine ⟨paths_safe hB hV H hb h1 h2 h3 (by omega), traverseL_safe σ fun a ha => H.old b v hb rev a (h1 a ha) (h3 a ha) ?_⟩
  have := cost_mem (V.old b rev) ha
  omega

theorem agree_safe (hB : Ample σ n c) (hV : LvlGood n S V) (H : LvlSafe n c S V d₀ d₁ d₂) (hb : S b v) {as : List (Ask × Ask)} {ps : List Pane}
    (h1 : ∀ a ∈ as, AskOK n b rev a.1 ∧ AskOK n b rev a.2) (h2 : (V5.flat2 as).Pairwise Ask.Le) (h3 : ∀ a ∈ V5.flat2 as, Light n a.job.runs)
    (hp : List.Forall₂ (V5.PaneOf n v rev) as ps) (hc : (agree V b rev ps).cost ≤ c) : agree.Safe σ C V b rev ps d₀ d₁ d₂ := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := V5.panes_ordered factsStmt (hV.frame b v hb) h1 h2 hp
  simp only [agree, cost_bind, cost_tick, val_mapL] at hc
  have c1 : (V.certs b rev (ps.map V5.nowPair)).cost ≤ c := by unfold V5.nowPair; omega
  have c2 : (V.certs b rev (ps.map V5.oldPair)).cost ≤ c := by unfold V5.oldPair; omega
  refine ⟨mapL_safe σ fun _ _ => trivial, mapL_safe σ fun _ _ => trivial, ?_, ?_, ?_⟩
  · rintro _ rfl; exact H.certs b v hb rev _ a1 a2 c1
  · rintro _ rfl; exact H.certs b v hb rev _ a3 a4 c2
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    refine mapL_safe σ fun t ht => ?_
    rw [V5.zipL_val] at ht
    have F := hV.frame b v hb
    obtain ⟨a, ha, p1, p2, p3, p4⟩ := V5.mem_right_of_forall₂ hp (List.of_mem_zip (show (t.1, t.2) ∈ _ from ht)).1
    have l1 := h3 a.1 (V5.mem_flat2.2 ⟨a, ha, .inl rfl⟩)
    have l2 := h3 a.2 (V5.mem_flat2.2 ⟨a, ha, .inr rfl⟩)
    exact ⟨hB.sub (now_score_small F (h1 a ha).1 l1 p1) (old_score_small F (h1 a ha).1 l1 p3),
      hB.sub (now_score_small F (h1 a ha).2 l2 p2) (old_score_small F (h1 a ha).2 l2 p4)⟩

/-! ### Stage 3 -/

theorem frame_kerOK (F : Frame n b v) (rev : Bool) : KerOK n (b.kerD rev) := by
  rw [F.ker rev]
  have := (F.lengths rev).1
  exact (kerBuild_ok _).mono (by omega)

theorem cornerFix_safe (hB : Ample σ n c) {K : Ker} (hK : KerOK n K) (far : Bool) (ts : List Trial) {ps : List Alg.Path} (hp : ∀ p ∈ ps, |p.score| ≤ ((3 * n : ℕ) : ℤ)) :
    cornerFix.Safe σ K far ts ps := by
  refine ⟨fun K' _ _ ps => K' = K ∧ ∀ p ∈ ps, |p.score| ≤ ((3 * n : ℕ) : ℤ), ⟨rfl, hp⟩, ?_⟩
  rintro K' far ts ps ⟨rfl, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro t ts rfl _ p ps rfl _ rfl; exact kerAt_safe hK (by have := hB.num; omega) _ _
  · rintro t ts rfl _ p ps rfl; exact ⟨rfl, fun q hq => hp q (List.mem_cons_of_mem _ hq)⟩
  · rintro t ts rfl _ p ps rfl _ rfl _ rfl
    refine hB.sub (hp p List.mem_cons_self) ((kerAt_abs hK _ _).trans ?_)
    push_cast; omega
  · rintro t ts rfl _; exact ⟨rfl, hp⟩

theorem corner_safe (hB : Ample σ n c) (hV : LvlGood n S V) (H : LvlSafe n c S V d₀ d₁ d₂) (hb : S b v) (far : Bool) {ts : List Trial} (hT : V8.TrialsOK n ts)
    (hc : (corner V b rev far ts).cost ≤ c) : corner.Safe σ C V b rev far ts d₀ d₁ d₂ := by
  obtain ⟨-, h1, h2, -⟩ := hT.asks b rev far
  have h3 : ∀ a ∈ (cornerAsks far ts).val, Light n a.job.runs := fun a ha => by
    rw [V8.val_cornerAsks] at ha
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
    exact pairAsk_light _ _
  simp only [corner, cost_bind, cost_tick] at hc
  refine ⟨?_, ?_⟩
  · rintro _ rfl; exact paths_safe hB hV H hb h1 h2 h3 (by omega)
  · rintro _ rfl _ rfl
    refine cornerFix_safe hB (frame_kerOK (hV.frame b v hb) rev) far ts fun p hp => ?_
    obtain ⟨a, ha, hn⟩ := mem_forall₂ (bisectStmt factsStmt C n S V hV b v hb rev _ h1 h2) p hp
    exact now_score_small (hV.frame b v hb) (h1 a ha) (h3 a ha) hn

/-! ### All stages -/

/-- **The test of a list of ordered good boxes is safe.** -/
theorem test_safe (hB : Ample σ n c) (hV : LvlGood n S V) (H : LvlSafe n c S V d₀ d₁ d₂) (hb : S b v) {qs : List Box} (hq : V8.Batch n qs)
    (hc : (test V b rev qs).cost ≤ c) : test.Safe σ C V b rev qs d₀ d₁ d₂ := by
  have hP := bisectStmt factsStmt C n S V hV
  obtain ⟨a1, a2⟩ := hq.asks (b := b) (rev := rev)
  have e : (boxAsks qs).val = V5.flat2 (qs.map V8.asksOf) := V8.val_boxAsks qs
  have h1 : ∀ a ∈ (boxAsks qs).val, AskOK n b rev a := fun a ha => by
    rw [e] at ha
    obtain ⟨c, hc, rfl | rfl⟩ := V5.mem_flat2.1 ha
    · exact (a1 c hc).1
    · exact (a1 c hc).2
  have h3 : ∀ a ∈ (boxAsks qs).val, Light n a.job.runs := fun a ha => by
    rw [e] at ha
    obtain ⟨c, hc, h⟩ := V5.mem_flat2.1 ha
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc
    rcases h with rfl | rfl <;> exact pairAsk_light _ _
  have h2 : (boxAsks qs).val.Pairwise Ask.Le := by rw [e]; exact a2
  have hp : List.Forall₂ (V5.PaneOf n v rev) (qs.map V8.asksOf) (panes V b rev (boxAsks qs).val).val := by rw [e]; exact V5.panes_spec hV hP hb a1 a2
  have ht := V8.trials_ok (rev := rev) factsStmt canonOptStmt (agreeStmt factsStmt) hV hP hb hq
  have et : (traverseL trialOf (zipL qs (zipL (panes V b rev (boxAsks qs).val).val (agree V b rev (panes V b rev (boxAsks qs).val).val).val).val).val).val = V8.trials V b rev qs := by
    simp only [val_traverseL, V8.val_zipL]; rfl
  simp only [test, cost_bind, cost_tick] at hc
  rw [et] at hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact panes_safe hB hV H hb h1 h2 h3 (by omega)
  · rintro _ rfl _ rfl; exact agree_safe hB hV H hb a1 a2 (e ▸ h3) hp (by omega)
  · intros; exact traverseL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [et]; exact corner_safe hB hV H hb true ht (by omega)
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [et]
    refine corner_safe hB hV H hb false ?_ (by omega)
    rw [V8.corner_val hV hP hb true ht]
    exact ht.fix _ _
  · intros; exact mapL_safe σ fun _ _ => trivial

end RangeLIS.Machine
