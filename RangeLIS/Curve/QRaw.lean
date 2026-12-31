import RangeLIS.Curve.QRawDefs

/-!
# The raw test of a group: the retired regions

**Paper:** `lem:dates`.

`quietT_spec`: one call of `lostT` for one date list, on the different boxes only.  `sortOutT_perm`: the services of the listed terms.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)
open Steps

variable {ι ν : Type}

/-! ### The kinds -/

theorem sortOutT_perm : ∀ S : List (TermS ι), ((sortOutT S).val.usual.map TermS.usual ++ (sortOutT S).val.high.map TermS.high).Perm S ∧ (sortOutT S).cost = S.length + 1
  | [] => ⟨.nil, rfl⟩
  | .usual z :: S => by
    obtain ⟨h1, h2⟩ := sortOutT_perm S
    simp only [sortOutT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h2, List.length_cons, List.map_cons, List.cons_append]
    exact ⟨h1.cons _, by omega⟩
  | .high h :: S => by
    obtain ⟨h1, h2⟩ := sortOutT_perm S
    simp only [sortOutT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h2, List.length_cons, List.map_cons]
    exact ⟨List.perm_middle.trans (h1.cons _), by omega⟩

/-! ### Copies -/

theorem spreadBoxT_spec {A : Box → Bool → Prop} : ∀ {G : List (Box × ℕ)} {B : List Bool}, List.Forall₂ A (G.map Prod.fst) B → (∀ x ∈ G, 1 ≤ x.2) → (∀ x ∈ G, ∀ b, A x.1 b → b = false → x.2 = 1) →
    List.Forall₂ A (copies G) (spreadBoxT G B).val ∧ (spreadBoxT G B).val.countP (fun t => !t) ≤ B.countP (fun t => !t) ∧ (spreadBoxT G B).cost ≤ 5 * (copies G).length + 1
  | [], [], _, _, _ => ⟨.nil, Nat.zero_le _, le_rfl⟩
  | x :: G, b :: B, h, h1, h2 => by
    obtain ⟨g1, g2⟩ := List.forall₂_cons.1 h
    obtain ⟨k1, k2, k3⟩ := spreadBoxT_spec g2 (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) fun y hy => h2 y (List.mem_cons_of_mem _ hy)
    have e : copies (x :: G) = List.replicate x.2 x.1 ++ copies G := rfl
    have hx := h1 x List.mem_cons_self
    simp only [spreadBoxT, val_bind, cost_bind, cost_tick, val_replicateL, cost_replicateL, val_appendL, cost_appendL, e, List.length_append, List.length_replicate]
    refine ⟨List.rel_append (List.forall₂_iff_get.2 ⟨by simp, fun i hi hi' => by simpa using g1⟩) k1, ?_, by omega⟩
    rw [List.countP_append, List.countP_cons]
    have : (List.replicate x.2 b).countP (fun t => !t) ≤ if (!b) = true then 1 else 0 := by
      cases b with
      | true => simp [List.countP_replicate]
      | false => rw [h2 x List.mem_cons_self false g1 rfl]; simp
    omega

/-! ### The retired regions -/

variable {f : ℕ → Factor} {k : ℕ} {G : History} {w κ φ n u t : ℕ} {PC : Term → ℕ} {Q : Services}

/-- What is right for a box: a passed box has one value of `lost`. -/
def Calm (G : History) (u t : ℕ) (b : Box) (a : Bool) : Prop := (a = true → FlatOn (fun x j => x ≤ j) (G.lost u t) b) ∧ (a = false → ¬ b.isPoint = true)

theorem calm_of {b : Box} {o : Option ℤ} (h : Sure (G.lost u t) b o) : Calm G u t b (o.isSome || b.isPoint) := by
  refine ⟨fun ha => ?_, fun ha => by simp only [Bool.or_eq_false_iff] at ha; simp [ha.2]⟩
  rcases Bool.or_eq_true_iff.1 ha with ha | ha
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ha
    exact ⟨c, fun x j hx hF => h c hc x j hx hF⟩
  · simp only [Box.isPoint, decide_eq_true_eq] at ha
    refine ⟨G.lost u t b.r₁ b.c₁, fun x j hx _ => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    rw [show x = b.r₁ by omega, show j = b.c₁ by omega]

theorem calm_all : ∀ {M : List Box} {W : List (Option ℤ)}, List.Forall₂ (Sure (G.lost u t)) M W →
    List.Forall₂ (Calm G u t) M (List.zipWith (fun (b : Box) (o : Option ℤ) => o.isSome || b.isPoint) M W)
  | _, _, .nil => .nil
  | _, _, .cons h r => .cons (calm_of h) (calm_all r)

/-- **One date list against the retired regions.** -/
theorem quietT_spec (hG : G.Good w) (hQ : Q.Good G n κ φ PC) (hut : u ≤ t) {F : ℤ → ℤ → Prop} (hF : ∀ x j, F x j ↔ G.d ≤ x ∧ x ≤ j ∧ j ≤ G.e) (hn : 4 * (G.e - G.d) + 1 ≤ n) (hs : seen G w u t ≤ n) (d : Bool)
    {L : List (Case ν)} (ok : ∀ x ∈ L, Ends F (x.box d)) (ord : L.Pairwise Case.Before) :
    List.Forall₂ (fun x a => a = true → FlatOn F (G.lost u t) (x.box d)) L (quietT Q G.y u t d L).val ∧
      (quietT Q G.y u t d L).val.countP (fun a => !a) ≤ (6 + (4 + φ) * w) * ((t - u) * G.levels) ∧
        (quietT Q G.y u t d L).cost ≤ 9 * (L.length + 1) + (⟨200, 1⟩ : Price).unit n κ * (L.length + seen G w u t + G.used PC u t u + G.used PC u t t + 1) := by
  set B := L.map fun x : Case ν => x.box d with hB
  have hBf : ∀ b ∈ B, Ends F b := fun b hb => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; exact ok x hx
  have oB : Ordered B := List.pairwise_map.2 (ord.imp fun h => h d)
  obtain ⟨p1, p2, p3, p4⟩ := pack_spec B (fun b hb => (hBf b hb).1) oB
  set K := (packT B).val with hK
  have oK : Ordered (K.map Prod.fst) := List.pairwise_map.2 (p3.imp fun h => h.1)
  have kK : ∀ b ∈ K.map Prod.fst, b ∈ B := fun b hb => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; exact (p2 x hx).1
  have lK : K.length ≤ B.length := by
    have : ∀ K : List Pack, (∀ x ∈ K, 1 ≤ x.2) → K.length ≤ (copies K).length := fun K => by
      induction K with
      | nil => intro _; exact le_rfl
      | cons x K ih =>
        intro h
        have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        have := h x List.mem_cons_self
        simp only [copies, List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons] at *
        omega
    have := this K fun x hx => (p2 x hx).2.1
    rwa [p1] at this
  have lK' : K.length ≤ n := by
    cases hc : K with
    | nil => simp
    | cons y K' =>
      have bd : ∀ b ∈ B, 4 * G.d ≤ b.key ∧ b.key ≤ 4 * G.e := fun b hb => by
        obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hBf b hb
        have a1 := (hF _ _).1 g3; have a2 := (hF _ _).1 g4
        unfold Box.key; omega
      have b1 := bd y.1 (p2 y (by rw [hc]; exact List.mem_cons_self)).1
      have := keys_length (fun x : Pack => x.1.key) K (4 * G.d) (hi := 4 * G.e) (by omega) (p3.imp fun h => h.2) fun x hx => bd _ (p2 x hx).1
      rw [hc] at this
      zify; omega
  obtain ⟨v1, v2, v3⟩ := lost_good G w κ φ n PC Q hG hQ u t (K.map Prod.fst) hut oK (fun b hb => by
      obtain ⟨g1, g3, g4⟩ := hBf b (kK b hb)
      have a1 := (hF _ _).1 g3; have a2 := (hF _ _).1 g4
      exact ⟨⟨g1, a1.2.1, a2.2.1⟩, a1.1, a2.2.2⟩) (by rw [List.length_map]; exact lK') hs
  set V := lostT Q G.y u t (K.map Prod.fst) with hV
  obtain ⟨z1, z2⟩ := zipT_spec (fun (b : Box) (o : Option ℤ) => o.isSome || b.isPoint) (K.map Prod.fst) V.val
  have A : List.Forall₂ (Calm G u t) (K.map Prod.fst) (zipT (fun (b : Box) (o : Option ℤ) => o.isSome || b.isPoint) (K.map Prod.fst) V.val).val := by
    rw [z1]
    exact calm_all v1
  have few : (zipT (fun (b : Box) (o : Option ℤ) => o.isSome || b.isPoint) (K.map Prod.fst) V.val).val.countP (fun a => !a) ≤ V.val.countP Option.isNone := by
    rw [z1]
    have hl := v1.length_eq
    clear z1 z2 v2 v3 v1 A
    generalize V.val = W at hl ⊢
    generalize K.map Prod.fst = M at hl ⊢
    induction M generalizing W with
    | nil => simp
    | cons b M ih =>
      cases W with
      | nil => simp at hl
      | cons o W =>
        have := ih W (by simpa using hl)
        rw [List.zipWith_cons_cons, List.countP_cons, List.countP_cons]
        cases o <;> cases b.isPoint <;> simp <;> omega
  obtain ⟨s1, s2, s3⟩ := spreadBoxT_spec (G := K) A (fun x hx => (p2 x hx).2.1) fun x hx b hb hb' => (p2 x hx).2.2.resolve_right (hb.2 hb')
  rw [p1] at s1 s3
  have ev : (quietT Q G.y u t d L).val = (spreadBoxT K (zipT (fun (b : Box) (o : Option ℤ) => o.isSome || b.isPoint) (K.map Prod.fst) V.val).val).val := by simp [quietT, hK, hV, hB]
  have ec : (quietT Q G.y u t d L).cost = (L.length + 1) + ((packT B).cost + ((K.length + 1) + (V.cost + ((zipT (fun (b : Box) (o : Option ℤ) => o.isSome || b.isPoint) (K.map Prod.fst) V.val).cost +
      (spreadBoxT K (zipT (fun (b : Box) (o : Option ℤ) => o.isSome || b.isPoint) (K.map Prod.fst) V.val).val).cost)))) := by simp [quietT, hK, hV, hB]
  have lB : B.length = L.length := by rw [hB, List.length_map]
  rw [ev, ec]
  refine ⟨?_, s2.trans (few.trans v2), ?_⟩
  · rw [hB] at s1
    refine (List.forall₂_map_left_iff.1 s1).imp fun x a h ha => ?_
    obtain ⟨c, hc⟩ := h.1 ha
    exact ⟨c, fun p j hp hj => hc p j hp ((hF p j).1 hj).2.1⟩
  · rw [List.length_map] at z2 v3
    have : (⟨200, 1⟩ : Price).unit n κ * (K.length + (t - u) * G.levels * (w + 1) + G.used PC u t u + G.used PC u t t + 1) ≤ (⟨200, 1⟩ : Price).unit n κ * (L.length + seen G w u t + G.used PC u t u + G.used PC u t t + 1) :=
      Nat.mul_le_mul_left _ (by unfold seen; omega)
    omega

end RangeLIS.Curve
