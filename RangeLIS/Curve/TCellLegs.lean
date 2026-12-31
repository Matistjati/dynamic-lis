import RangeLIS.Curve.TCellLists

/-!
# T3: the tests (6) of all layers on an ordered list of boxes

**Paper:** `lem:endpoints`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)

variable {E : List Leg} {x₀ x₁ z₀ z₁ : ℤ} {T : Bool → Mat} {g κ n : ℕ}

/-- The lists of contacts are right for the layers `E`. -/
structure ProbeOk (T : Bool → Mat) (E : List Leg) (b : Box) (p : Probe) : Prop where
  box : p.b = b
  p₀ : List.Forall₂ (fun l o => Contact (l.on false) (T false) (b.row false) (b.col false) o) E p.p₀
  p₁ : List.Forall₂ (fun l o => Contact (l.on true) (T true) (b.row false) (b.col false) o) E p.p₁
  q₀ : List.Forall₂ (fun l o => Contact (l.on false) (T false) (b.row true) (b.col true) o) E p.q₀
  q₁ : List.Forall₂ (fun l o => Contact (l.on true) (T true) (b.row true) (b.col true) o) E p.q₁

/-- The four contacts by date and corner. -/
def pick4 (s : (ℤ × ℤ) × ℤ × ℤ) (d e : Bool) : ℤ := let i := if d then s.2 else s.1; if e then i.2 else i.1

theorem ProbeOk.spans {l : Leg} {b : Box} {p : Probe} (h : ProbeOk T (l :: E) b p) : (∀ s, p.spans = some s → ∀ d e, IsLeast {q | (l.on d).Hit (T d) (b.row e) (b.col e) q} (pick4 s d e)) ∧
    ∀ s : Bool → Bool → ℤ, (∀ d e, IsLeast {q | (l.on d).Hit (T d) (b.row e) (b.col e) q} (s d e)) → p.spans = some ((s false false, s false true), s true false, s true true) := by
  obtain ⟨_, h1, h2, h3, h4⟩ := h
  have none' : ∀ {d e o s}, Contact (l.on d) (T d) (b.row e) (b.col e) o → IsLeast {q | (l.on d).Hit (T d) (b.row e) (b.col e) q} s → o = some s := by
    intro d e o s ho hs
    cases o with
    | none => exact absurd hs.1 (ho s)
    | some c => rw [ho.unique hs]
  unfold Probe.spans
  generalize p.p₀ = A at h1; generalize p.p₁ = B at h2; generalize p.q₀ = C at h3; generalize p.q₁ = D at h4
  cases h1 with
  | @cons _ a _ _ h1 _ => cases h2 with
    | @cons _ b' _ _ h2 _ => cases h3 with
      | @cons _ c _ _ h3 _ => cases h4 with
        | @cons _ d' _ _ h4 _ =>
          simp only [List.headD_cons]
          refine ⟨fun s hs => ?_, fun s hs => ?_⟩
          · cases a with
            | none => cases hs
            | some a => cases b' with
              | none => cases hs
              | some b' => cases c with
                | none => cases hs
                | some c => cases d' with
                  | none => cases hs
                  | some d' =>
                    simp only [Option.some.injEq] at hs
                    subst hs
                    intro d e
                    cases d <;> cases e
                    exacts [h1, h3, h2, h4]
          · rw [none' h1 (hs false false), none' h2 (hs true false), none' h3 (hs false true), none' h4 (hs true true)]

theorem forall₂_tail {α β : Type} {R : α → β → Prop} {a : α} {L : List α} {M : List β} (h : List.Forall₂ R (a :: L) M) : List.Forall₂ R L M.tail := by
  cases h with | cons _ h => exact h

theorem ProbeOk.next {l : Leg} {b : Box} {p : Probe} (h : ProbeOk T (l :: E) b p) : ProbeOk T E b p.next := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨h0, forall₂_tail h1, forall₂_tail h2, forall₂_tail h3, forall₂_tail h4⟩

theorem boxA_some {d : Bool} {p : Probe} {b : Box} : p.boxA d = some b ↔ ∃ s, p.spans = some s ∧ b = ⟨p.b.r₁, p.b.r₂, pick4 s d false, pick4 s d true⟩ := by
  unfold Probe.boxA
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨s, h1, h2⟩ => ⟨s, h1, h2.symm⟩, fun ⟨s, h1, h2⟩ => ⟨s, h1, h2.symm⟩⟩

theorem boxC_some {d : Bool} {p : Probe} {b : Box} : p.boxC d = some b ↔ ∃ s, p.spans = some s ∧ b = ⟨pick4 s d false, pick4 s d true, p.b.c₁, p.b.c₂⟩ := by
  unfold Probe.boxC
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨s, h1, h2⟩ => ⟨s, h1, h2.symm⟩, fun ⟨s, h1, h2⟩ => ⟨s, h1, h2.symm⟩⟩

/-- The box is in the cell. -/
def Cellular (x₀ x₁ z₀ z₁ : ℤ) (b : Box) : Prop := (b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) ∧ ∀ e e', InCell x₀ x₁ z₀ z₁ (b.row e) (b.col e')

/-- The two contacts of one date are in order and are pivots. -/
theorem spans_ends {l : Leg} (hl : ∀ d, (l.on d).Good x₀ x₁ z₀ z₁ (T d) κ n) {b : Box} (hb : Cellular x₀ x₁ z₀ z₁ b) {p : Probe} (hp : ProbeOk T (l :: E) b p) {s : (ℤ × ℤ) × ℤ × ℤ} (hs : p.spans = some s) (d : Bool) :
    l.1.base.p₀ ≤ pick4 s d false ∧ pick4 s d false ≤ pick4 s d true ∧ pick4 s d true ≤ l.1.base.p₁ := by
  have h1 := hp.spans.1 s hs d
  have m := (hl d).contact_mono (hb.2 false false) (hb.2 true true) hb.1.1 hb.1.2 (h1 false) (h1 true)
  have a := ((Leg.on_may l d _ _ _).1 (h1 false).1.1).1
  have c := ((Leg.on_may l d _ _ _).1 (h1 true).1.1).1
  exact ⟨a.1, m, c.2⟩

/-- **The boxes of one layer and date form ordered lists.** -/
theorem boxes_ok {l : Leg} (hl : ∀ d, (l.on d).Good x₀ x₁ z₀ z₁ (T d) κ n) {BS : List Box} (hB : ∀ b ∈ BS, Cellular x₀ x₁ z₀ z₁ b) (ho : Ordered BS) {K : List Probe} (hK : List.Forall₂ (ProbeOk T (l :: E)) BS K) (d : Bool) :
    ((∀ b, some b ∈ K.map (Probe.boxA d) → b.In (full x₀ x₁ l.1.base.p₀ l.1.base.p₁)) ∧ (K.map (Probe.boxA d)).Pairwise Parted) ∧
      (∀ b, some b ∈ K.map (Probe.boxC d) → b.In (full l.1.base.p₀ l.1.base.p₁ z₀ z₁)) ∧ (K.map (Probe.boxC d)).Pairwise Parted := by
  have cor : ∀ b ∈ BS, (x₀ ≤ b.r₁ ∧ b.r₂ ≤ x₁) ∧ z₀ ≤ b.c₁ ∧ b.c₂ ≤ z₁ := fun b hb => by
    have h1 := (hB b hb).2 false false; have h2 := (hB b hb).2 true true
    exact ⟨⟨h1.1.1, h2.1.2⟩, h1.2.1, h2.2.2⟩
  have ord := pairwise_along (S' := fun p p' : Probe => ∃ b ∈ BS, ∃ b' ∈ BS, ProbeOk T (l :: E) b p ∧ ProbeOk T (l :: E) b' p' ∧ b.r₂ ≤ b'.r₁ ∧ b.c₂ ≤ b'.c₁)
    (S := fun b b' => b.r₂ ≤ b'.r₁ ∧ b.c₂ ≤ b'.c₁) (R := fun b p => b ∈ BS ∧ ProbeOk T (l :: E) b p) (fun a a' b b' h h' hs => ⟨a, h.1, a', h'.1, h.2, h'.2, hs⟩) (forall₂_left hK) ho
  have cross : ∀ {b b' p p' s s'}, b ∈ BS → b' ∈ BS → ProbeOk T (l :: E) b p → ProbeOk T (l :: E) b' p' → b.r₂ ≤ b'.r₁ → b.c₂ ≤ b'.c₁ → p.spans = some s → p'.spans = some s' → pick4 s d true ≤ pick4 s' d false :=
    fun hb hb' hp hp' h1 h2 hs hs' => (hl d).contact_mono ((hB _ hb).2 true true) ((hB _ hb').2 false false) h1 h2 (hp.spans.1 _ hs d true) (hp'.spans.1 _ hs' d false)
  refine ⟨⟨fun c hc => ?_, ?_⟩, fun c hc => ?_, ?_⟩
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 hc
    obtain ⟨b, hb, hpb⟩ := forall₂_mem_right hK p hp
    obtain ⟨s, h1, rfl⟩ := boxA_some.1 e
    have h2 := spans_ends hl (hB b hb) hpb h1 d
    have h3 := (hB b hb).1; have h4 := cor b hb
    rw [hpb.box]
    refine ⟨⟨h3.1, h2.2.1⟩, fun x q hx => ?_⟩
    unfold Box.Has at hx; dsimp only at hx
    unfold full Shape.Feas Shape.Row; dsimp only; omega
  · refine List.pairwise_map.2 (ord.imp fun {p p'} h c hc c' hc' => ?_)
    obtain ⟨b, hb, b', hb', h1, h2, h3, h4⟩ := h
    obtain ⟨s, k1, rfl⟩ := boxA_some.1 hc
    obtain ⟨s', k1', rfl⟩ := boxA_some.1 hc'
    refine ⟨?_, cross hb hb' h1 h2 h3 h4 k1 k1'⟩
    dsimp only; rw [h1.box, h2.box]; exact h3
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 hc
    obtain ⟨b, hb, hpb⟩ := forall₂_mem_right hK p hp
    obtain ⟨s, h1, rfl⟩ := boxC_some.1 e
    have h2 := spans_ends hl (hB b hb) hpb h1 d
    have h3 := (hB b hb).1; have h4 := cor b hb
    rw [hpb.box]
    refine ⟨⟨h2.2.1, h3.2⟩, fun x q hx => ?_⟩
    unfold Box.Has at hx; dsimp only at hx
    unfold full Shape.Feas Shape.Row; dsimp only; omega
  · refine List.pairwise_map.2 (ord.imp fun {p p'} h c hc c' hc' => ?_)
    obtain ⟨b, hb, b', hb', h1, h2, h3, h4⟩ := h
    obtain ⟨s, k1, rfl⟩ := boxC_some.1 hc
    obtain ⟨s', k1', rfl⟩ := boxC_some.1 hc'
    refine ⟨cross hb hb' h1 h2 h3 h4 k1 k1', ?_⟩
    dsimp only; rw [h1.box, h2.box]; exact h4

/-- The flags of the layers. -/
def redsOf (E : List Leg) : ℕ := (E.map fun l => l.2.φ).sum

/-- **The tests (6)**: a box that passes has passed in every layer; at most `4 φ` boxes fail in one layer. -/
theorem legsT_spec {BS : List Box} (hB : ∀ b ∈ BS, Cellular x₀ x₁ z₀ z₁ b) (ho : Ordered BS) : ∀ (E : List Leg) {Past : Box → Prop} {K : List Probe} {ok : List Bool}, (∀ l ∈ E, ∀ d, (l.on d).Good x₀ x₁ z₀ z₁ (T d) κ n) →
    List.Forall₂ (ProbeOk T E) BS K → List.Forall₂ (fun b t => t = true → Past b) BS ok → let r := legsT (E.map Prod.fst) K ok
    List.Forall₂ (fun b t => t = true → Past b ∧ ∀ l ∈ E, l.Passed T b) BS r.val ∧ r.val.countP (fun t => !t) ≤ ok.countP (fun t => !t) + 4 * redsOf E ∧ r.cost ≤ (4 * κ + 17) * ((BS.length + 1) * E.length) + 4 * loads E + 1
  | [], Past, K, ok, _, _, h => by
    refine ⟨h.imp fun b t h ht => ⟨h ht, fun l hl => by simp at hl⟩, Nat.le_add_right _ _, ?_⟩
    simp only [List.map_nil, legsT, cost_bind, cost_tick, cost_pure]; omega
  | l :: E, Past, K, ok, hE, hK, h => by
    have hl := hE l List.mem_cons_self
    have hl' := hl true
    have hlen : K.length = BS.length := hK.length_eq.symm
    obtain ⟨⟨a1, a2⟩, c1, c2⟩ := boxes_ok hl hB ho hK false
    obtain ⟨⟨a3, a4⟩, c3, c4⟩ := boxes_ok hl hB ho hK true
    obtain ⟨s1, s2, s3⟩ := someT_spec hl'.testA a1 a2
    obtain ⟨t1, t2, t3⟩ := someT_spec hl'.testA a3 a4
    obtain ⟨u1, u2, u3⟩ := someT_spec hl'.testC c1 c2
    obtain ⟨v1, v2, v3⟩ := someT_spec hl'.testC c3 c4
    have alongA : ∀ {d R}, List.Forall₂ (fun (o : Option Box) t => t = true → ∀ b ∈ o, ∃ c, ∀ p j, b.Has p j → l.clipA p j = c) (K.map (Probe.boxA d)) R →
        List.Forall₂ (fun (b : Box) t => t = true → ∀ s : Bool → Bool → ℤ, (∀ d e, IsLeast {q | (l.on d).Hit (T d) (b.row e) (b.col e) q} (s d e)) → ∃ c, ∀ x p, (⟨b.r₁, b.r₂, s d false, s d true⟩ : Box).Has x p → l.clipA x p = c) BS R := by
      intro d R hR
      rw [forall₂_map_same] at hR
      refine forall₂_through hK hR fun b p t h1 h2 ht s hs => h2 ht _ (boxA_some.2 ⟨_, h1.spans.2 s hs, ?_⟩)
      rw [h1.box]; cases d <;> rfl
    have alongC : ∀ {d R}, List.Forall₂ (fun (o : Option Box) t => t = true → ∀ b ∈ o, ∃ c, ∀ p j, b.Has p j → l.clipC p j = c) (K.map (Probe.boxC d)) R →
        List.Forall₂ (fun (b : Box) t => t = true → ∀ s : Bool → Bool → ℤ, (∀ d e, IsLeast {q | (l.on d).Hit (T d) (b.row e) (b.col e) q} (s d e)) → ∃ c, ∀ p j, (⟨s d false, s d true, b.c₁, b.c₂⟩ : Box).Has p j → l.clipC p j = c) BS R := by
      intro d R hR
      rw [forall₂_map_same] at hR
      refine forall₂_through hK hR fun b p t h1 h2 ht s hs => h2 ht _ (boxC_some.2 ⟨_, h1.spans.2 s hs, ?_⟩)
      rw [h1.box]; cases d <;> rfl
    obtain ⟨k1, k2, k3⟩ := andT_spec h (alongA s1)
    obtain ⟨m1, m2, m3⟩ := andT_spec k1 (alongA t1)
    obtain ⟨n1, n2, n3⟩ := andT_spec m1 (alongC u1)
    obtain ⟨o1, o2, o3⟩ := andT_spec n1 (alongC v1)
    have hK' : List.Forall₂ (ProbeOk T E) BS (K.map Probe.next) := by rw [List.forall₂_map_right_iff]; exact hK.imp fun _ _ h => h.next
    obtain ⟨r1, r2, r3⟩ := legsT_spec hB ho E (fun l hl => hE l (List.mem_cons_of_mem _ hl)) hK' o1
    simp only [List.map_cons, legsT, val_bind, cost_bind, val_mapL, cost_mapL]
    have b1 : redsOf (l :: E) = l.2.φ + redsOf E := by unfold redsOf; rw [List.map_cons, List.sum_cons]
    have b2 : loads (l :: E) = l.2.φ + l.2.ρ + loads E := by unfold loads; rw [List.map_cons, List.sum_cons]
    refine ⟨r1.imp fun b t h ht => ?_, by rw [b1]; dsimp only [Leg.on] at *; omega, ?_⟩
    · obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h ht
      refine ⟨h0, fun l' hl' => ?_⟩
      rcases List.mem_cons.1 hl' with rfl | hl'
      · intro s hs d; cases d
        · exact ⟨h1 s hs, h3 s hs⟩
        · exact ⟨h2 s hs, h4 s hs⟩
      · exact h5 l' hl'
    · rw [b2, List.length_cons]
      simp only [List.length_map, hlen] at s3 t3 u3 v3 ⊢
      have e1 : (4 * κ + 17) * ((BS.length + 1) * (E.length + 1)) = (4 * κ + 17) * ((BS.length + 1) * E.length) + 4 * ((κ + 2) * (BS.length + 1)) + 9 * (BS.length + 1) := by ring
      dsimp only [Leg.on] at *
      omega

end RangeLIS.Curve
