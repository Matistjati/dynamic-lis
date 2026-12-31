import RangeLIS.Short.GroupBoxHigh

/-!
# Short proof: lem:group-boxes, the program for one marked term

`highB_spec` for a high term, `ordB_spec` for an ordinary one, **`boxT_spec`** for both.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

theorem mem_zipWith' {α β γ : Type} {f : α → β → γ} {c : γ} : ∀ {A : List α} {B : List β}, c ∈ List.zipWith f A B → ∃ a b, c = f a b
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: A, b :: B, h => by
    rw [List.zipWith_cons_cons] at h
    rcases List.mem_cons.1 h with h | h
    · exact ⟨a, b, h⟩
    · exact mem_zipWith' h

theorem fold_rows {β γ : Type} {Q : ℕ} (g : Fin Q → Option (β × Option γ)) : ∀ l : List (Fin Q), l.foldr (fun q r => (g q).bind Prod.snd :: r) [] = l.map fun q => (g q).bind Prod.snd
  | [] => rfl
  | q :: l => by rw [List.foldr_cons, List.map_cons, fold_rows g l]

/-- The price of a high term, summed up. -/
theorem high_cost {ω κ ρ N Q a b c d e : ℕ} (h1 : 1 ≤ ω) (k1 : 1 ≤ κ) (hQ : Q ≤ ω) (ha : a ≤ (2 * ω + 2 + 1) * N + 1) (hb : b ≤ (14 * (ω * κ) * (N + 1) + 2 * ρ + 8 * N + 8 + 1) * Q + 1) (hc : c ≤ Q * (N + 2) + 1) (hd : d ≤ (Q * (Q + 2) + 1 + 1) * N + 1) (he : e ≤ 4 * Q + 4 * N + 10) :
    a + b + c + d + e ≤ 70 * ω ^ 2 * (κ * (N + 1) + ρ) := by
  have q2 : Q * (Q + 2) ≤ 3 * ω ^ 2 := by nlinarith
  have w1 : ω ≤ ω ^ 2 := Nat.le_self_pow (by norm_num) ω
  have w0 : 1 ≤ ω ^ 2 := h1.trans w1
  have m1 : N + 1 ≤ κ * (N + 1) := Nat.le_mul_of_pos_left _ k1
  set Z := κ * (N + 1) with hZ
  have a' : a ≤ 6 * (ω ^ 2 * Z) := ha.trans (by
    calc _ ≤ 5 * ω ^ 2 * N + ω ^ 2 := by nlinarith
      _ ≤ 6 * (ω ^ 2 * (N + 1)) := by nlinarith
      _ ≤ _ := by gcongr)
  have b' : b ≤ 24 * (ω ^ 2 * Z) + 2 * (ω ^ 2 * ρ) := hb.trans (by
    have x1 : (14 * (ω * κ) * (N + 1) + 2 * ρ + 8 * N + 8 + 1) * Q ≤ (14 * (ω * κ) * (N + 1) + 2 * ρ + 8 * N + 8 + 1) * ω := Nat.mul_le_mul_left _ hQ
    have x2 : (14 * (ω * κ) * (N + 1) + 2 * ρ + 8 * N + 8 + 1) * ω = 14 * (ω ^ 2 * Z) + 2 * (ω * ρ) + 8 * (ω * (N + 1)) + ω := by rw [hZ]; ring
    have x3 : ω * ρ ≤ ω ^ 2 * ρ := Nat.mul_le_mul_right _ w1
    have x4 : ω * (N + 1) ≤ ω ^ 2 * Z := Nat.mul_le_mul w1 m1
    have x5 : ω ≤ ω * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    omega)
  have c' : c ≤ 3 * (ω ^ 2 * Z) := hc.trans (by
    have x1 : Q * (N + 2) ≤ ω * (N + 2) := Nat.mul_le_mul_right _ hQ
    have x2 : ω * (N + 2) ≤ 2 * (ω * (N + 1)) := by nlinarith
    have x4 : ω * (N + 1) ≤ ω ^ 2 * Z := Nat.mul_le_mul w1 m1
    have x5 : ω ≤ ω * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    omega)
  have d' : d ≤ 6 * (ω ^ 2 * Z) := hd.trans (by
    calc _ ≤ 5 * ω ^ 2 * N + ω ^ 2 := by nlinarith
      _ ≤ 6 * (ω ^ 2 * (N + 1)) := by nlinarith
      _ ≤ _ := by gcongr)
  have e' : e ≤ 14 * (ω ^ 2 * Z) := he.trans (by
    have x4 : ω * (N + 1) ≤ ω ^ 2 * Z := Nat.mul_le_mul w1 m1
    have x5 : ω ≤ ω * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    have x6 : N + 1 ≤ ω * (N + 1) := Nat.le_mul_of_pos_left _ h1
    omega)
  have : 70 * ω ^ 2 * (Z + ρ) = 70 * (ω ^ 2 * Z) + 70 * (ω ^ 2 * ρ) := by ring
  rw [this]; omega

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ} {P : Mk (X.group f) → Placed}

/-- The boxes that one term gets. -/
structure Boxes (C : Calc) (W : Truth) (G : GView) (D f u : ℕ) (t : TermView) (B : List Pre) : Prop where
  ne : B ≠ []
  good : ∀ p ∈ B, PreGood C W G D f u p ∧ inT t.box p = true
  ord : B.Pairwise After

theorem names_ne (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {t : TermView} {B : List Pre} (H : Boxes C W (X.group f) D f u t B) : C.fst (f - 1) ≤ C.i₁ := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ H.ne
  have h := (H.good p hp).1.half
  exact (half_facts A hf h).1.1.1.trans (h.names.2.2.trans (half_facts A hf h).1.1.2)

/-- **An ordinary marked term.** -/
theorem ordB_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (t : Mk (X.group f)) {s : Side} (hb : (tvOf (X.group f) t.1).body = .ord s) {B : List Pre} (H : Boxes C W (X.group f) D f u (tvOf (X.group f) t.1) B) :
    let r := boxM (stationOf n C W K X u D f) t.1 (tvOf (X.group f) t.1) B
    (∃ Ws, TermOut C W (X.group f) u D f P t B r.val (cφ * seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁) Ws) ∧
      r.cost ≤ 4 * κ * (B.length + 1) + cρ * seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁ := by
  classical
  have ht := (mk_term A hf t.2).1
  have g := (term_good A hf ht).ord s hb
  have ok := fun p hp => pre_ok A hf (H.good p hp).1 ht (H.good p hp).2
  have o : Ordered (B.map fun p => (⟨p.q.fst.x, p.q.lst.x, p.q.B.c₁, p.q.B.c₂⟩ : Box)) := List.pairwise_map.2 (H.ord.imp_of_mem fun {p p'} hp hp' h => ⟨pre_after (ok p hp) (ok p' hp') h, h.2⟩)
  obtain ⟨t1, t2, t3⟩ := g.diff.test (B.map fun p => (⟨p.q.fst.x, p.q.lst.x, p.q.B.c₁, p.q.B.c₂⟩ : Box)) (fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    have S := ok p hp
    exact boxIn ⟨pre_le S, S.1.ne.2⟩ ⟨S.1.inX.1.1, S.1.inX.2.2⟩ S.1.ends) o
  rw [List.length_map] at t3
  have k1 := A.size.2.2
  intro r
  have hr : r = boxM (stationOf n C W K X u D f) t.1 (tvOf (X.group f) t.1) B := rfl
  unfold boxM at hr
  rw [hb] at hr
  dsimp only at hr
  rw [hr]
  simp only [val_bind, cost_bind, val_mapL, cost_mapL]
  set As := (s.diff.test (B.map fun p => (⟨p.q.fst.x, p.q.lst.x, p.q.B.c₁, p.q.B.c₂⟩ : Box))).val with hA
  obtain ⟨z1, z2⟩ := zipT_spec (fun (p : Pre) a => (p.item a).accept) B As
  have t1' := List.forall₂_map_left_iff.1 t1
  have e : κ * (B.length + 1) = κ * B.length + κ := by ring
  have e' : 4 * κ * (B.length + 1) = 4 * (κ * B.length) + 4 * κ := by ring
  have e2 : B.length ≤ κ * B.length := Nat.le_mul_of_pos_left _ k1
  refine ⟨⟨List.zipWith (fun p a => workOf (X.group f) p .low a fun _ => none) B As, ?_, ?_, ?_, fun γ => ?_, fun γ => ?_⟩, by omega⟩
  · have : List.Forall₂ (fun p a => p ∈ B ∧ ∀ c ∈ a, ∀ x z, (⟨p.q.fst.x, p.q.lst.x, p.q.B.c₁, p.q.B.c₂⟩ : Box).Has x z → transAt W (C.slab C.I f) D x z - transAt W (C.slab C.I f) u x z = c) B As := forall_imp_mem t1' fun p hp a h => ⟨hp, h⟩
    clear z1 z2 t2 hA hr r
    generalize As = As' at this
    clear t1' t1 t3 o ok
    have key : ∀ {B' : List Pre} {As' : List (Option ℤ)}, List.Forall₂ (fun p a => p ∈ B ∧ ∀ c ∈ a, ∀ x z, (⟨p.q.fst.x, p.q.lst.x, p.q.B.c₁, p.q.B.c₂⟩ : Box).Has x z → transAt W (C.slab C.I f) D x z - transAt W (C.slab C.I f) u x z = c) B' As' →
        List.Forall₂ (fun p (w : Work (Mk (X.group f)) fun t => Fin (lays (tvOf (X.group f) t.1)).length) => w.B = p.q.B ∧ w.Good (stepOf C W (X.group f) u D f P) (High (X.group f)) ∧ (w.kind = .low ∨ w.kind = .high t) ∧
          ∀ t', w.kind = .high t' → 3 * (stepOf C W (X.group f) u D f P).m t' < (Finset.univ.filter fun γ => (w.job t' γ).isSome).card) B' (List.zipWith (fun p a => workOf (X.group f) p .low a fun _ => none) B' As') := fun {B' As'} h => by
      induction h with
      | nil => exact .nil
      | cons h _ ih =>
        refine .cons ⟨rfl, work_good A hf (H.good _ h.1).1 (fun h => by cases h) (fun _ c hc x z hx hz => h.2 c hc x z ⟨hx, hz⟩) (fun t h => by cases h), Or.inl rfl, fun t' h => by cases h⟩ ih
    exact key this
  · rw [z1, List.map_zipWith]; rfl
  · refine le_trans (le_of_eq ?_) t2
    clear z1 z2 t2 hr r t3
    have l := t1'.length_eq
    generalize As = As' at l
    clear t1' t1 hA o ok H e e' e2
    induction B generalizing As' with
    | nil => cases As' with
      | nil => rfl
      | cons _ _ => simp at l
    | cons p B ih => cases As' with
      | nil => simp at l
      | cons a As' =>
        rw [List.zipWith_cons_cons, List.countP_cons, List.countP_cons, ih _ (by simpa using l)]
        cases a <;> simp [workOf]
  · refine (List.countP_eq_zero.2 fun w hw => ?_).trans_le (Nat.zero_le _)
    obtain ⟨p, a, rfl⟩ := mem_zipWith' hw
    simp [workOf]
  · refine (List.countP_eq_zero.2 fun w hw => ?_).trans_le (Nat.zero_le _)
    obtain ⟨p, a, rfl⟩ := mem_zipWith' hw
    simp [workOf]

end

end RangeLIS.Short.Grp
