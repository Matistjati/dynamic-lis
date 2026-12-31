import RangeLIS.Short.UnitView

/-!
# Short proof, units, part 16: every unit of the clock has what its contract says

**Paper:** `lem:units` (a), (b), `lem:suspend`.

**`tree_fine`**: from the contracts of the programs, each unit of the height tree is `Fine` after every command.  **`start_legs`**: the starting unit gives the starting legs of the group.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.Curve.Ind (Place Truth)

variable {b h k t τ D ω ω' K K' cF cR cF' cR' : ℕ} {W : Truth} {r : Life} {E : Env} {G : Given} {A : Makers} {P : Part} {fin : Prop} {Dom : ℤ → ℤ → Prop} {M : GMaker}

/-- **The contracts of the units**, with one `ω`. -/
structure Makers.Good (A : Makers) (E : Env) (ω K h : ℕ) : Prop where
  leaf : LeafClaims E ω K A.leaf
  inner : ∀ h', h = h' + 1 → CrossClaims E ω K h' A.cross ∧ LegClaims E ω K h' A.leg
  bottom : BottomClaims E ω K A.bottom
  fixLeg : FixedLegClaims E ω K A.fixLeg
  fixTrans : FixedTransClaims E ω K A.fixTrans

theorem Makers.Good.times (H : A.Good E ω K h) : A.Ok E ω K h where
  leaf := H.leaf
  inner h' e := ⟨⟨fun W r ok s m x i => (H.inner h' e).1.birth W r ok ⟨s, m, x, i⟩, fun W r ok s m x i => (H.inner h' e).1.run W r ok ⟨s, m, x, i⟩⟩, (H.inner h' e).2⟩
  bottom := H.bottom
  fixLeg := H.fixLeg
  fixTrans := H.fixTrans

theorem Served.larger (H : Served M W r ω K cF cR Dom) (h1 : ω ≤ ω') (h2 : K ≤ K') (h3 : cF ≤ cF') (h4 : cR ≤ cR') : Served M W r ω' K' cF' cR' Dom := by
  classical
  refine ⟨fun k hk => (H.view k hk).larger h1 ?_ ?_ ?_, H.first, H.fresh, H.plain, fun k hk j τ ls a c l hl => (H.narrow k hk j τ ls a c l hl).trans (Nat.mul_le_mul_right _ h1), fun k hk => (H.size k hk).trans (Nat.mul_le_mul_right _ h2)⟩
  · split_ifs <;> assumption
  · split_ifs
    · exact h1
    · exact Nat.mul_le_mul h2 h3
  · split_ifs
    · exact h1
    · exact Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h4

/-- The job of the programs that work now. -/
theorem work_mem (P : Part) (D : ℕ) : (⟨P.does, P.work D⟩ : Job) ∈ P.jobs D := by
  unfold Part.does Part.work Part.jobs
  cases P.sus with
  | none => exact List.mem_singleton_self _
  | some f => exact List.mem_cons_of_mem _ (List.mem_singleton.2 (by unfold Part.fixKind UPart.fixOf; rfl))

/-- What is said of the present units of the clock. -/
theorem present {s : State} {U : Part} (hU : U ∈ s.parts) (D : ℕ) : (⟨U.does, U.work D⟩ : Job) ∈ s.jobs D :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨U, hU, work_mem U D⟩)

theorem fresh_place {I J : Place} {u : ℕ} {σ : TermView} (e : I = { J with D₀ := I.D₀ }) (h : Fresh W I u σ) : Fresh W J u σ := by
  obtain ⟨g, a, b, d, e', D₁⟩ := J
  obtain ⟨g', a', b', d', e'', D₂⟩ := I
  cases e
  exact ⟨h.rows, h.points⟩

/-- **A unit of the height tree.** -/
theorem fine_of {u : ℕ} (H : A.Good E ω K h) (h1 : 1 ≤ ω) (h2 : 1 ≤ K) (f : Fit u W G τ D fin P) (g : P.Good G.N) (hx : P.kind = .leaf ∧ P.G.mid = 0 ∨ P.kind = .cross)
    (o : (⟨P.does, P.work D⟩ : Job).Ok W (P.work D).G.N) (ok : (P.work D).Ok W E)
    (inner : P.does = .leg ∨ P.does = .cross → (P.work D).G.x = sizeOf (P.work D).G.N.S (P.work D).G.Z.length → (P.work D).Quota W → ∃ h', h = h' + 1 ∧ InUnit h' W (P.work D)) (hg : 1 ≤ P.G.N.g) :
    Fine A W P τ D (2 * ω) (2 * K) := by
  have g2 : 1 ≤ P.G.N.g ^ 2 := Nat.one_le_pow _ _ hg
  have lab := ok.right.place.labels
  cases hs : P.sus with
  | none =>
    have e1 : P.does = P.kind := by unfold Part.does; rw [hs]
    have e2 : P.work D = ⟨P.G, P.cs, D⟩ := by unfold Part.work; rw [hs]
    rw [e1] at o inner; rw [e2] at o inner ok lab
    refine ⟨?_, ?_, fun f q => by rw [hs] at q; cases q⟩
    · rw [e1, e2]
      rcases hx with ⟨k, m⟩ | k
      · rw [k] at o ⊢
        have S := H.leaf.served ok o.2.2
        have dm : domOf P.G = Pairs P.G.I := by unfold domOf; rw [ite_eq_left (by rw [m]; exact lab.1)]
        rw [dm]; exact S.larger (by omega) (by omega) hg g2
      · rw [k] at o ⊢
        obtain ⟨h', e, i⟩ := inner (Or.inr k) o.2.2.2.2.1 o.2.2.2.2.2
        have S := (H.inner h' e).1.served ok ⟨o.2.2.1, o.2.2.2.1, o.2.2.2.2.1, i⟩
        have dm : domOf P.G = Crosses P.G.I P.G.mid := by unfold domOf; rw [ite_eq_right (by have := o.2.2.2.1.1; dsimp only at this; omega)]
        rw [dm]; exact S.larger (by omega) (by omega) le_rfl le_rfl
    · rw [e2]
      rcases hx with ⟨k, m⟩ | k <;> rw [k] at o <;> exact o.2.2.1
  | some f' =>
    have fk : UPart.fixOf P.kind = .fixTrans := by rcases hx with ⟨k, m⟩ | k <;> rw [k] <;> rfl
    have e1 : P.does = .fixTrans := by unfold Part.does; rw [hs]; exact fk
    have e2 : P.work D = ⟨f'.G, f'.cs, D⟩ := by unfold Part.work; rw [hs]
    have made := (f.old f' hs).2.made
    rw [e1] at o; rw [e2] at o ok lab
    have hm : P.G.mid ≤ P.G.I.e := by
      rcases hx with ⟨k, m⟩ | k
      · rw [m]; rw [made] at lab; exact lab.1.trans lab.2.1
      · unfold Part.Good at g; rw [k] at g; exact g.2.1.2
    have hm' : f'.G.mid ≤ f'.G.I.e := by rw [made]; exact hm
    have S := sole_served H.fixTrans ok o.2.2.1 o.2.2.2.1 hm' h1 h2
    refine ⟨?_, by rw [e2]; exact o.2.2.2.1, fun f q => ?_⟩
    · rw [e1, e2]
      have eN : f'.G.N = P.G.N ∧ domOf f'.G = domOf P.G := by rw [made]; exact ⟨rfl, rfl⟩
      rw [← eN.1, ← eN.2]; exact S
    · rw [hs] at q; cases q
      have sh : P.shows A D = (soleG A.fixTrans).view ((⟨f'.G, f'.cs, D⟩ : Life).gplay (soleG A.fixTrans) f'.cs.length) := by unfold Part.shows; rw [e1, e2]; rfl
      rw [sh]
      refine ⟨by rw [sole_play _ _ _ le_rfl]; rfl, fun i σ w => ?_⟩
      obtain ⟨w1, w2⟩ := (sole_term (r := ⟨f'.G, f'.cs, D⟩) A.fixTrans le_rfl i σ).1 w
      refine ⟨w1, ?_, fun _ => by rw [w2]; exact ⟨_, rfl⟩⟩
      have F := sole_fresh (A := A.fixTrans) (k := f'.cs.length) (u := τ) ok (Nat.zero_le _) hm' (by rw [made]; rfl)
      rw [w2]
      exact fresh_place (by rw [made]; rfl) F

/-! ### The flat trees -/

theorem build_flat (G : Given) (D : ℕ) : ∀ (f : ℕ) (d e : ℤ) (Z : List PaperText.Below.Pt), (build G D f d e Z).Flat
  | 0, d, e, Z => fun P hP _ => by rw [List.mem_singleton.1 hP]; rfl
  | f + 1, d, e, Z => by
    unfold build; split_ifs
    · exact fun P hP _ => by rw [List.mem_singleton.1 hP]; rfl
    · intro P hP q
      rcases List.mem_cons.1 hP with rfl | hP
      · cases q
      · rcases List.mem_append.1 hP with hP | hP
        · exact build_flat G D f _ _ _ P hP q
        · exact build_flat G D f _ _ _ P hP q

theorem flat_map {F : Part → Part} (hF : ∀ P, (F P).G = P.G ∧ (F P).kind = P.kind) {l : List Part} (h : ∀ P ∈ l, P.kind = .leaf → P.G.mid = 0) : ∀ P ∈ l.map F, P.kind = .leaf → P.G.mid = 0 := by
  intro P hP q
  obtain ⟨V, hV, rfl⟩ := List.mem_map.1 hP
  rw [(hF V).1]; exact h V hV (by rw [← (hF V).2]; exact q)

theorem step_flat (R : Rule) (τ D : ℕ) : ∀ T : Tree, T.Flat → (∀ v, (T.event R τ D v).Flat) ∧ (T.finish R τ D).Flat ∧ (T.renew D G).Flat := by
  have one : ∀ {Q V : Part}, V.G = Q.G ∧ V.kind = Q.kind → (Q.kind = .leaf → Q.G.mid = 0) → V.kind = .leaf → V.G.mid = 0 := fun h q k => by rw [h.1]; exact q (by rw [← h.2]; exact k)
  have node : ∀ {V : Part} {lo hi : Tree}, (V.kind = .leaf → V.G.mid = 0) → lo.Flat → hi.Flat → (Tree.cross V lo hi).Flat := fun {V lo hi} a b c P hP => by
    rcases List.mem_cons.1 hP with rfl | hP
    · exact a
    · rcases List.mem_append.1 hP with hP | hP
      · exact b P hP
      · exact c P hP
  have single : ∀ {V : Part}, (V.kind = .leaf → V.G.mid = 0) → (Tree.leaf V).Flat := fun a P hP => by rw [List.mem_singleton.1 hP]; exact a
  intro T
  induction T with
  | leaf Q =>
    intro h
    have q := h Q (List.mem_singleton_self _)
    refine ⟨fun v => ?_, single (one (finish_keep R τ D Q) q), ?_⟩
    · unfold Tree.event; split_ifs
      · exact single (one (keep_event _ _) q)
      · exact h
    · unfold Tree.renew; split
      · exact build_flat _ _ _ _ _ _
      · exact single (one Q.renew_keep q)
  | cross Q lo hi ih ih' =>
    intro h
    have q := h Q List.mem_cons_self
    obtain ⟨a1, a2, a3⟩ := ih h.sub.1
    obtain ⟨b1, b2, b3⟩ := ih' h.sub.2
    refine ⟨fun v => ?_, node (one (finish_keep R τ D Q) q) a2 b2, ?_⟩
    · unfold Tree.event; split_ifs
      · exact node (one (keep_event _ _) q) (a1 v) (b1 v)
      · exact h
    · show (Tree.cross (Tree.recross D G Q) (lo.renew D G) (hi.renew D G)).Flat
      refine node ?_ a3 b3
      unfold Tree.recross; split
      · exact fun w => by cases w
      · exact one Q.renew_keep q

theorem clock_flat (R : Rule) (r : Life) : ∀ k, k ≤ r.cs.length → (clock R r k).tree.Flat
  | 0, _ => build_flat _ _ _ _ _ _
  | k + 1, hk => by
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨⟨D', c⟩, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
    rw [← hc'] at hc
    rw [clock_succ hc]
    have ih := clock_flat R r k (by omega)
    cases c with
    | event v => exact (step_flat (G := r.G) R _ _ _ ih).1 v
    | finish => exact (step_flat (G := r.G) R _ _ _ ih).2.1
    | renew => exact (step_flat (G := r.G) R (clock R r k).save _ _ ih).2.2

/-- **Each unit of the height tree, after every command.** -/
theorem tree_fine (H : A.Good E ω K h) (h1 : 1 ≤ ω) (h2 : 1 ≤ K) (ok : r.Ok W E) (cap : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → Cap r.G.N.g r.G.N.S h (r.G.I.pop W D).card) (hk : k ≤ r.cs.length) :
    ∀ P ∈ (clock (paper (quota W.n r.G.N.S)) r k).tree.parts, Fine A W P (r.saved k) (r.date k) (2 * ω) (2 * K) := by
  intro P hP
  have z : Sizes r.G.N.g E.H W.n r.G.N.S := by rw [ok.size]; exact ok.nums.2
  obtain ⟨nice, g1, -⟩ := nice_of z
  have co := clock_ok ok.truth nice.quota.1 ok.right hk
  obtain ⟨f, g⟩ := co.tree.good P hP
  obtain ⟨o, ok', -, inner⟩ := job_ready ok cap hk _ (present (List.mem_append_left _ hP) (r.date k))
  have kd : P.kind = .leaf ∨ P.kind = .cross := by
    have : ∀ {T : Tree} {d e : ℤ}, T.Ok (quota W.n r.G.N.S) W r.G (r.saved k) (r.date k) (r.fin k) d e → ∀ P ∈ T.parts, P.kind = .leaf ∨ P.kind = .cross := by
      intro T
      induction T with
      | leaf Q => intro d e x V hV; rw [List.mem_singleton.1 hV]; exact Or.inl x.2.2.1.1
      | cross Q lo hi i1 i2 =>
        intro d e x V hV
        rcases List.mem_cons.1 hV with rfl | hV
        · exact Or.inr x.2.2.1.1
        · rcases List.mem_append.1 hV with hV | hV
          · exact i1 x.2.2.2.2.1 V hV
          · exact i2 x.2.2.2.2.2 V hV
    exact this co.tree P hP
  exact fine_of H h1 h2 f g (kd.imp (fun q => ⟨q, clock_flat _ r k hk P hP q⟩) id) o ok' inner (by rw [f.same.1]; exact g1)

/-! ### The starting legs -/

theorem plain_play (B : SMaker) (r : Life) : ∀ k, r.gplay (plainG B) k = r.splay B k
  | 0 => rfl
  | k + 1 => by
    show (match r.cs[k]? with | some c => _ | none => _) = (match r.cs[k]? with | some c => _ | none => _)
    cases r.cs[k]? with
    | none => exact plain_play B r k
    | some c => show (B.act (r.gplay (plainG B) k) c.1 c.2).val = _; rw [plain_play B r k]

end RangeLIS.Short.Clock
