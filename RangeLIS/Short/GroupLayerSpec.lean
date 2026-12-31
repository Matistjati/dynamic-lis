import RangeLIS.Short.GroupLayer

/-!
# Short proof: **`layerT_spec`**, one used layer of a high term

**Paper:** `lem:group-points`: "In a used layer … `≲ 1 + ℓ + ν + k_t + P` time."
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass
open OldRow (Old Req)

section
variable {τ : Type} {K : LayDesk τ} {t : Term} {a b : ℤ} {nF nT : ℕ} {Fo F N To T : Mat} {ξ : ℤ} {lo l : Layer} {κ φ ρ w M : ℕ}

/-- The runs of a list of pairs. -/
def lruns (rs : List LReq) : ℕ := (rs.map fun q => q.runs.length).sum

theorem forall_mem {α β : Type} {R : α → β → Prop} {A : List α} {B : List β} (h : List.Forall₂ R A B) : List.Forall₂ (fun x y => x ∈ A ∧ R x y) A B := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons ⟨List.mem_cons_self, a⟩ (ih.imp fun _ _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)

/-- Joined questions, place by place. -/
theorem zip_spec {α β γ : Type} {R : α → β → Prop} {f : α → β → γ} {A : List α} {B : List β} (h : List.Forall₂ R A B) : List.Forall₂ (fun a c => ∃ b, c = f a b ∧ a ∈ A ∧ R a b) A (List.zipWith f A B) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons ⟨_, rfl, List.mem_cons_self, a⟩ (ih.imp fun _ _ ⟨b, h1, h2, h3⟩ => ⟨b, h1, List.mem_cons_of_mem _ h2, h3⟩)

theorem zip_pairwise {α β γ : Type} {R : α → β → Prop} {P : α → α → Prop} {Q : γ → γ → Prop} {f : α → β → γ} {A : List α} {B : List β} (h : List.Forall₂ R A B) (hP : A.Pairwise P)
    (hQ : ∀ a ∈ A, ∀ a' ∈ A, P a a' → ∀ b b', R a b → R a' b' → Q (f a b) (f a' b')) : (List.zipWith f A B).Pairwise Q := by
  induction h with
  | nil => exact .nil
  | @cons x y A B h0 h ih =>
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hP
    rw [List.zipWith_cons_cons]
    refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih p2 fun a ha a' ha' => hQ a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha')⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    rw [List.length_zipWith] at hi
    rw [List.getElem_zipWith]
    exact hQ x List.mem_cons_self _ (List.mem_cons_of_mem _ (List.getElem_mem _)) (p1 _ (List.getElem_mem _)) _ _ h0 (h.get (i := i) (by omega) (by omega))

theorem mem_zip {α β γ : Type} {R : α → β → Prop} {f : α → β → γ} {A : List α} {B : List β} (h : List.Forall₂ R A B) {c : γ} (hc : c ∈ List.zipWith f A B) : ∃ a ∈ A, ∃ b, R a b ∧ c = f a b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  rw [List.length_zipWith] at hi
  rw [List.getElem_zipWith]
  exact ⟨_, List.getElem_mem _, _, h.get (i := i) (by omega) (by omega), rfl⟩

theorem runs_req2 {R : LReq → List Piece → Prop} {rs : List LReq} {P : List (List Piece)} (h : List.Forall₂ R rs P) : runsOf (List.zipWith req2 rs P) = tot P := by
  unfold runsOf tot
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, req2, ih]

theorem runs_req3 {R : LReq → ℤ × ℤ → Prop} {rs : List LReq} {v : List (ℤ × ℤ)} (h : List.Forall₂ R rs v) : runsOf (List.zipWith req3 rs v) = lruns rs := by
  unfold runsOf lruns
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, req3, ih]

theorem layerT_exact (S : LaySit K t a b nF nT Fo (fun i x => N i x + ξ) To T lo l κ φ ρ) (hN : Curve.Path (full a b t.X₀ t.X₁) nF Fo N) (hx : t.X₀ ≤ t.X₁) (hc : t.C₀ ≤ t.C₁) (ab : a ≤ b) (hW : 1 ≤ l.W) (hκ : 1 ≤ κ)
    (dp : Deep w M (nF + nT + nT)) (s1 : t.X₁ - t.X₀ ≤ M) (s2 : l.W ≤ M) {rs : List LReq} (ok : ∀ q ∈ rs, q.Ok t a b Fo (fun i x => N i x + ξ) l) (o : rs.Pairwise LReq.Before) (len : rs.length ≤ M) :
    List.Forall₂ (fun q u => LayRight t (fun i x => N i x + ξ) l q.i q.z u) rs (layerT K t w rs).val ∧
      (layerT K t w rs).cost ≤ 20 * (big w * pay κ (1 + rs.length + lruns rs + nF + nT + φ) ρ) := by
  obtain ⟨I, H⟩ := S.first hN hx ab hW dp s1
  obtain ⟨I', H'⟩ := S.second hN hx hc ab hW dp s2
  set F : Mat := fun i x => N i x + ξ with hF
  have sz : (2 * (M : ℤ) + 2) ≤ 2 ^ w := by exact_mod_cast dp.size
  have szn := dp.size
  have w1 : 1 ≤ w := by by_contra h; obtain rfl : w = 0 := by omega
                        norm_num at szn
  -- the runs of `Δw`
  have sp : Spans (axis a b t.X₀ t.X₁ 1 l.W) Fo F l.fl (l.w t.X₀ t.X₁ F) (rs.map req1) := by
    refine ⟨List.pairwise_map.2 (o.imp fun h => ⟨h.1, h.2.2.2, h.2.2.1⟩), fun B hB => ?_, fun B hB => ?_, fun B hB => ?_, fun B hB p s p1 p2 hs => ?_⟩ <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hB <;> have g := ok q hq
    · exact ⟨⟨g.name, g.cols.1, g.cols.2.1.trans g.cols.2.2⟩, ⟨g.name, g.cols.1.trans g.cols.2.1, g.cols.2.2⟩, g.cols.2.1⟩
    · exact ⟨g.rows.1, g.rows.2.2⟩
    · exact g.runs
    · exact g.site p p1 p2 s ((lbest_first H.new ⟨g.name, g.cols.1.trans p1, p2.trans g.cols.2.2⟩).1 hs)
  obtain ⟨a1, a2, a3⟩ := H.runs' sp (n := w) (fun B hB => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hB
    have := (ok q hq).cols
    simp only [req1]; omega) w1 (by simp only [axis]; omega) (by rw [List.length_map]; omega)
  have e0 : runsT K.site ⟨0, 0, t.X₀, t.X₁, 1, K.W⟩ K.qa w w w (rs.map req1) = runsT K.site (axis a b t.X₀ t.X₁ 1 l.W) K.qa w w w (rs.map req1) := by rw [S.W.2]; rfl
  set P := (runsT K.site (axis a b t.X₀ t.X₁ 1 l.W) K.qa w w w (rs.map req1)).val with hP
  have e1 : spanRuns (rs.map req1) = lruns rs := by simp [spanRuns, lruns, req1, Function.comp_def]
  rw [List.length_map] at a2; rw [List.length_map, e1] at a3
  have a1 : List.Forall₂ (fun (q : LReq) B => Runs (fun z => l.w t.X₀ t.X₁ F q.i z - lo.w t.X₀ t.X₁ Fo q.i z) q.pm q.pp B) rs P := List.forall₂_map_left_iff.1 a1
  have len1 := a1.length_eq
  -- value and pivot
  have li : Listed (axis a b 1 l.W t.C₀ t.C₁) (lo.w t.X₀ t.X₁ Fo) (l.w t.X₀ t.X₁ F) l.sl (l.g t.X₀ t.X₁ F) (List.zipWith req2 rs P) := by
    refine ⟨zip_pairwise a1 o fun q _ q' _ h B B' _ _ => ⟨h.1, h.2.1, h.2.2.2⟩, fun R hR => ?_, fun R hR => ?_, fun R hR => ?_, fun R hR s hs => ?_⟩ <;> obtain ⟨q, hq, B, hB, rfl⟩ := mem_zip a1 hR <;> have g := ok q hq
    · exact ⟨g.name, g.fin⟩
    · exact ⟨g.cols.1, g.cols.2.2⟩
    · exact hB.1
    · exact g.pivot s ((lbest_first H'.new ⟨g.name, g.fin⟩).1 hs)
  have lz : (List.zipWith req2 rs P).length = rs.length := by rw [List.length_zipWith]; omega
  obtain ⟨b1, b2⟩ := H'.points li (by rw [lz]; omega)
  have e2 : pointsT K.pivot ⟨0, 0, 1, K.W, t.C₀, t.C₁⟩ K.qc w w (List.zipWith req2 rs P) = pointsT K.pivot (axis a b 1 l.W t.C₀ t.C₁) K.qc w w (List.zipWith req2 rs P) := by rw [S.W.2]; rfl
  set v := (pointsT K.pivot (axis a b 1 l.W t.C₀ t.C₁) K.qc w w (List.zipWith req2 rs P)).val with hv
  have rz := runs_req2 a1
  rw [lz, rz] at b2
  have c1 : List.Forall₂ (fun (q : LReq) (p : ℤ × ℤ) => (LBest 1 l.W (fun p => l.w t.X₀ t.X₁ F q.i p + l.sl p q.z) p.1 ∧ p.2 = l.g t.X₀ t.X₁ F q.i q.z) ∧ q.pm ≤ p.1 ∧ p.1 ≤ q.pp) rs v := by
    have z := zip_spec (f := req2) a1
    refine List.forall₂_iff_get.2 ⟨by have := b1.length_eq; omega, fun i h1 h2 => ?_⟩
    have z := z.get (i := i) h1 (by omega)
    have y := b1.get (i := i) (by omega) h2
    simp only [List.get_eq_getElem] at y z ⊢
    obtain ⟨B, z1, z2, z3⟩ := z
    rw [z1] at y
    have g := ok _ z2
    have u := (lbest_first H'.new ⟨g.name, g.fin⟩).1 y.1
    exact ⟨⟨u, y.2⟩, g.pivot _ u⟩
  -- the site for the pivot
  have li3 : Listed (axis a b t.X₀ t.X₁ 1 l.W) Fo F l.fl (l.w t.X₀ t.X₁ F) (List.zipWith req3 rs v) := by
    refine ⟨zip_pairwise c1 o fun q _ q' _ h p p' h1 h2 => ⟨h.1, h1.2.2.trans (h.2.2.2.trans h2.2.1), h.2.2.1⟩, fun R hR => ?_, fun R hR => ?_, fun R hR => ?_, fun R hR s hs => ?_⟩ <;> obtain ⟨q, hq, p, hp, rfl⟩ := mem_zip c1 hR <;> have g := ok q hq
    · exact ⟨g.name, hp.1.1.1⟩
    · exact ⟨g.rows.1, g.rows.2.2⟩
    · exact g.runs
    · exact g.site p.1 hp.2.1 hp.2.2 s ((lbest_first H.new ⟨g.name, hp.1.1.1⟩).1 hs)
  have lz3 : (List.zipWith req3 rs v).length = rs.length := by rw [List.length_zipWith]; have := c1.length_eq; omega
  obtain ⟨d1, d2⟩ := H.points li3 (by rw [lz3]; omega)
  have e3 : pointsT K.site ⟨0, 0, t.X₀, t.X₁, 1, K.W⟩ K.qa w w (List.zipWith req3 rs v) = pointsT K.site (axis a b t.X₀ t.X₁ 1 l.W) K.qa w w (List.zipWith req3 rs v) := by rw [S.W.2]; rfl
  set s := (pointsT K.site (axis a b t.X₀ t.X₁ 1 l.W) K.qa w w (List.zipWith req3 rs v)).val with hs
  have rz3 := runs_req3 c1
  rw [lz3, rz3] at d2
  obtain ⟨z1, z1'⟩ := zipT_spec req2 rs P
  obtain ⟨z2, z2'⟩ := zipT_spec req3 rs v
  obtain ⟨z3, z3'⟩ := zipT_spec (fun p q : ℤ × ℤ => (p.2, q.1, p.1)) v s
  have lv := c1.length_eq
  have ls := d1.length_eq
  unfold layerT
  simp only [val_bind, cost_bind, val_mapL, cost_mapL, e0, ← hP, z1, e2, ← hv, z2, e3, ← hs, z3]
  refine ⟨List.forall₂_iff_get.2 ⟨by simp only [List.length_zipWith]; omega, fun i h1 h2 => ?_⟩, ?_⟩
  · have y1 := c1.get (i := i) h1 (by omega)
    have y2 := d1.get (i := i) (by omega) (by omega)
    simp only [List.get_eq_getElem, List.getElem_zipWith] at y1 y2 ⊢
    have g := ok _ (List.getElem_mem h1)
    exact ⟨y1.1.1, (lbest_first H.new ⟨g.name, y1.1.1.1⟩).1 y2.1, y1.1.2⟩
  · set x := 1 + rs.length + lruns rs + nF + nT + φ with hx'
    have p1 := a3.trans (runsN_pay hκ (nF + nT) φ ρ w rs.length (lruns rs))
    have p2 := b2.trans (pointsN_pay hκ (nF + nT + nT) φ ρ w rs.length (tot P))
    have p3 := d2.trans (pointsN_pay hκ (nF + nT) φ ρ w rs.length (lruns rs))
    have q : ∀ y, y ≤ 5 * x → big w * pay κ y ρ ≤ 5 * (big w * pay κ x ρ) := fun y hy => by
      calc _ ≤ big w * pay κ (5 * x) (5 * ρ) := Nat.mul_le_mul_left _ (pay_mono hy (by omega))
        _ = _ := by unfold pay; ring
    have q1 := q _ (by omega : 2 + rs.length + lruns rs + (nF + nT) + φ ≤ 5 * x)
    have q2 := q _ (by omega : 2 + rs.length + tot P + (nF + nT + nT) + φ ≤ 5 * x)
    have q3 : 5 * x ≤ 5 * (big w * pay κ x ρ) := by
      refine Nat.mul_le_mul_left _ ((up hκ x).trans ((Nat.le_add_right _ ρ).trans (Nat.le_mul_of_pos_left _ ?_)))
      unfold big; positivity
    omega

/-! ### Any family with the same numbers on the names of the list -/

theorem lbest_congr {u v : ℤ} {f f' : ℤ → ℤ} (h : ∀ y, u ≤ y → y ≤ v → f y = f' y) {s : ℤ} : LBest u v f s ↔ LBest u v f' s := by
  have k : ∀ {f f' : ℤ → ℤ}, (∀ y, u ≤ y → y ≤ v → f y = f' y) → LBest u v f s → LBest u v f' s := fun h b =>
    ⟨b.1, fun y a c => by rw [← h y a (by have := b.1; omega), ← h s b.1.1 b.1.2]; exact b.2.1 y a c, fun y a c => by rw [← h y (by have := b.1; omega) c, ← h s b.1.1 b.1.2]; exact b.2.2 y a c⟩
  exact ⟨k h, k fun y a b => (h y a b).symm⟩

theorem splits_iff {f g : ℤ → ℤ} {h u : ℤ} {P : List Piece} (e : ∀ i, u ≤ i → i ≤ h → f i = g i) : Splits f h u P ↔ Splits g h u P :=
  ⟨Curve.splits_congr fun i a b => (e i a b).symm, Curve.splits_congr e⟩

variable (e : ∀ i x, (a ≤ i ∧ i ≤ b) → (t.X₀ ≤ x ∧ x ≤ t.X₁) → F i x = N i x + ξ)
include e

theorem w_congr (hx : t.X₀ ≤ t.X₁) {i : ℤ} (hi : a ≤ i ∧ i ≤ b) (p : ℤ) : l.w t.X₀ t.X₁ F i p = l.w t.X₀ t.X₁ (fun i x => N i x + ξ) i p :=
  mx_congr hx fun y y1 y2 => by rw [e i y hi ⟨y1, y2⟩]

theorem layRight_congr (hx : t.X₀ ≤ t.X₁) {i z : ℤ} (hi : a ≤ i ∧ i ≤ b) {u : ℤ × ℤ × ℤ} : LayRight t F l i z u ↔ LayRight t (fun i x => N i x + ξ) l i z u := by
  unfold LayRight Layer.g
  rw [lbest_congr (f := fun p => l.w t.X₀ t.X₁ F i p + l.sl p z) (f' := fun p => l.w t.X₀ t.X₁ (fun i x => N i x + ξ) i p + l.sl p z) fun p _ _ => by rw [w_congr e hx hi],
    lbest_congr (f := fun x => F i x + l.fl x u.2.2) (f' := fun x => N i x + ξ + l.fl x u.2.2) fun y y1 y2 => by rw [e i y hi ⟨y1, y2⟩]]
  simp only [w_congr e hx hi]

theorem LReq.Ok.congr (hx : t.X₀ ≤ t.X₁) {q : LReq} (h : q.Ok t a b Fo F l) : q.Ok t a b Fo (fun i x => N i x + ξ) l := by
  refine ⟨h.name, h.fin, h.rows, h.cols, (splits_iff fun x x1 x2 => ?_).1 h.runs, fun p p1 p2 y hy => h.site p p1 p2 y ?_, fun p hp => h.pivot p ?_⟩
  · rw [e q.i x h.name ⟨h.rows.1.trans x1, x2.trans h.rows.2.2⟩]
  · exact (lbest_congr fun y y1 y2 => by rw [e q.i y h.name ⟨y1, y2⟩]).2 hy
  · exact (lbest_congr fun p _ _ => by rw [w_congr e hx h.name]).2 hp

omit e in
/-- **One used layer.** -/
theorem layerT_spec (S : LaySit K t a b nF nT Fo F To T lo l κ φ ρ) (hx : t.X₀ ≤ t.X₁) (hc : t.C₀ ≤ t.C₁) (ab : a ≤ b) (hW : 1 ≤ l.W) (hκ : 1 ≤ κ)
    (dp : Deep w M (nF + nT + nT)) (s1 : t.X₁ - t.X₀ ≤ M) (s2 : l.W ≤ M) {rs : List LReq} (ok : ∀ q ∈ rs, q.Ok t a b Fo F l) (o : rs.Pairwise LReq.Before) (len : rs.length ≤ M) :
    List.Forall₂ (fun q u => LayRight t F l q.i q.z u) rs (layerT K t w rs).val ∧ (layerT K t w rs).cost ≤ 20 * (big w * pay κ (1 + rs.length + lruns rs + nF + nT + φ) ρ) := by
  obtain ⟨N, ξ, p, e⟩ := S.moves.fam
  have S' : LaySit K t a b nF nT Fo (fun i x => N i x + ξ) To T lo l κ φ ρ := ⟨⟨⟨N, ξ, p, fun _ _ _ _ => rfl⟩, S.moves.fst, S.moves.snd⟩, S.okO, S.okN, S.W, S.site, S.pivot, S.edge, S.qa, S.qc⟩
  obtain ⟨h1, h2⟩ := layerT_exact S' p hx hc ab hW hκ dp s1 s2 (fun q hq => (ok q hq).congr e hx) o len
  exact ⟨(forall_mem h1).imp fun q u h => (layRight_congr e hx (ok q h.1).name).2 h.2, h2⟩

end

end RangeLIS.Short.Grp
