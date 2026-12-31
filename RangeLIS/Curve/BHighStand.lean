import RangeLIS.Curve.BHighGood

/-!
# B4, a high cell: the contract `High.Good`

**Paper:** `lem:small`, `lem:small-lists`.

**`high_good`**: a high cell in the state `HighIs` is `High.Good`: `Standing` of T2 for every slope `Λ ≥ L`, with `H = P_C = 1` and two flags for one event.
"keep duplicates and count empty layers": here an empty draw is a copy of another one, so no more layers miss a pair than the sample says (`cover_good`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band layersS layersS_spec sorted_band)
open RangeLIS.BelowHalf.Piece (Turns Keep mark mark_of mark_mem score_band)
open RangeLIS.BelowHalf.Meet (Mat Shape)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now last : ℕ} {c : High σl} {l : Lay} {k κ : ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)}

/-- A pivot offers at most the raw score, and less if it is not eligible. -/
theorem lay_offer (hq : q.Good) (hs : Story q Z act s₀ last) {t : Term} {Z₀ : List Point} (L : LayIs q t Z₀ k l κ) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ last) {x j p : ℤ} (hx : t.l ≤ x ∧ x ≤ j ∧ j ≤ t.w) (hp : 0 ≤ p ∧ p ≤ l.last) :
    l.one q t (Z s) x p + l.two q t (Z s) p j ≤ Story.T q Z s x j ∧ (¬ (x ≤ l.ht p ∧ l.ht p ≤ j) → l.one q t (Z s) x p + l.two q t (Z s) p j < Story.T q Z s x j) := by
  obtain ⟨g1, g2, g3⟩ := span_good hs h1 h2 t
  have sl := hq.slope; have sl' := hq.labels
  have few := span_few hs hq h1 h2 t
  have i := (L.rim.inside p hp.1 hp.2).1
  have o := legs_offer (mk := l.pt) (p := p) (L := q.L) (x := x) (j := j) g1 (by omega) (⟨i.1.le, i.2⟩ : q.a ≤ (l.pt p).1 ∧ (l.pt p).1 ≤ q.b) hx.2.1
  have e : Story.T q Z s x j = score (band (Z s) t.l t.w) (q.a, x) (q.b, j) := by
    rw [score_band (p := (q.a, x)) (r := (q.b, j)) hx.1 hx.2.2]; exact if_pos hx.2.1
  rw [e]; exact o

/-- Two lists of the same length: the second has at least as many bad places. -/
theorem card_move {α β : Type} (L : List α) (W : List β) (len : L.length = W.length) (P : α → Prop) (Q : β → Prop) (h : ∀ i (hi : i < L.length) (hi' : i < W.length), Q W[i] → P L[i]) :
    Nat.card {γ : Fin L.length // ¬ P (L.get γ)} ≤ Nat.card {γ : Fin W.length // ¬ Q (W.get γ)} :=
  Nat.card_le_card_of_injective (fun γ : {γ : Fin L.length // ¬ P (L.get γ)} => (⟨Fin.cast len γ.1, fun hC => γ.2 (h γ.1.1 γ.1.2 (len ▸ γ.1.2) hC)⟩ : {γ : Fin W.length // ¬ Q (W.get γ)})) fun a b hab =>
    Subtype.ext (Fin.ext (congrArg (fun y => (y.1 : Fin _).1) hab))

/-- **The sample**: at every date all but the part `1/η` of the layers have a pivot that gives the raw score. -/
theorem cover_good (hG : Given q Z act s₀ last) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) (hk : e.term.kind = .high) (h : HighIs K V q c Z act s₀ now k κ date ver) (hc : c.t = e.term) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ last) {x j : ℤ} (hx : e.term.Has x j) :
    q.η * Nat.card {γ : Fin c.lays.length // ¬ ∃ p, (0 ≤ p ∧ p ≤ (c.lays.get γ).last) ∧ (c.lays.get γ).one q c.t (Z s) x p + (c.lays.get γ).two q c.t (Z s) p j = Story.T q Z s x j} ≤ c.lays.length := by
  have T := term_in hG he
  have hY := hG.story.holds le_rfl hG.story.span
  have D := hG.dense e he hk s h1 h2 x j hx
  dsimp only at D
  rw [T.pts] at D
  have dr := h.draws
  rw [hc] at dr
  set Ls := (layersS q.M q.ws (band (Z s₀) e.term.l e.term.w)).val.2 with hLs
  have len : Ls.length = c.lays.length := by
    rw [hLs, (layersS_spec (sorted_band hY.sorted _ _) q.ws).2, List.length_map, h.count]
  refine (Nat.mul_le_mul_left _ (card_move c.lays Ls len.symm (fun l => ∃ p, (0 ≤ p ∧ p ≤ l.last) ∧ l.one q c.t (Z s) x p + l.two q c.t (Z s) p j = Story.T q Z s x j) (fun P => Contact q (Z s) P x j) fun i hi hi' hC => ?_)).trans (D.trans len.le)
  · obtain ⟨v, v1, ⟨v2, v3⟩, v4⟩ := hC
    have e1 : (c.lays.map fun l => l.ps.toList)[i]? = some (c.lays[i]).ps.toList := by rw [List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    have ef : (fullT Ls).val = Ls.map fun P => if P.isEmpty then (Ls.filter fun P => !P.isEmpty).headD [] else P := rfl
    have ne : Ls[i].isEmpty = false := by
      cases hP : Ls[i] with
      | nil => rw [hP] at v1; exact absurd v1 List.not_mem_nil
      | cons => rfl
    have e2 : (fullT Ls).val[i]? = some Ls[i] := by rw [ef, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, ne]; rfl
    rw [dr, e2, Option.some_inj] at e1
    rw [e1] at v1
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 v1
    obtain ⟨m1, m2⟩ := mark_of hm
    refine ⟨m, ⟨Int.natCast_nonneg _, by change (m : ℤ) ≤ (c.lays[i].ps.size : ℤ) - 1; omega⟩, ?_⟩
    have m2' : (c.lays[i]).pt m = v := m2
    have L := h.lays _ (List.getElem_mem hi)
    have ip := (L.points v v1).2
    rw [hc] at ip ⊢
    unfold Lay.one Lay.two
    rw [legs_hit (Z := band (Z s) e.term.l e.term.w) (by rw [m2']; exact ⟨v2, v3⟩) (by
      rw [m2', score_band (p := (q.a, x)) (r := v) hx.1 ip.2, score_band (p := v) (r := (q.b, j)) ip.1.le hx.2.2.2.1, score_band (p := (q.a, x)) (r := (q.b, j)) hx.1 hx.2.2.2.1, v4]
      exact if_pos hx.2.2.2.2)]
    rw [score_band (p := (q.a, x)) (r := (q.b, j)) hx.1 hx.2.2.2.1]
    exact (if_pos hx.2.2.2.2).symm

set_option maxHeartbeats 1000000 in
/-- **A high cell in the state `HighIs` is good.** -/
theorem high_good (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) {B : Price} {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) (hk : e.term.kind = .high) (hc : c.t = e.term) (h' : HighIs K V q c Z act s₀ now k (B.unit q.n 0) date ver) (hl : now ≤ last) :
    c.Good K q Z act s₀ now (q.unit (standPrice PL B).1 1) := by
  obtain ⟨date, h, far⟩ := h'.far
  have hq := hG.site
  have hs := hG.story
  have T := term_in hG he
  have ht : q.spot.Takes c.t := hc ▸ T.takes hq
  have cr : c.t.h < c.t.v := by rw [hc]; exact T.cross (by rw [hk]; decide)
  have q1 := ht.low; have q2 : c.t.w ≤ q.n := ht.top; have q3 := ht.right; have q4 := ht.left; have q5 := ht.mark; have q6 := ht.site
  have lb : q.d ≤ c.t.l ∧ c.t.w ≤ q.e := by rw [hc]; exact T.labels
  obtain ⟨-, -, p3, p4⟩ := (standPrice PL B).2 q.n
  have p2 := q.reads_le hq PL B
  have M1 := hq.bins.1
  have cu : q.unit (standPrice PL B).1 1 = (standPrice PL B).1.unit q.n 0 * (q.M * (q.ws.length + 1)) := by unfold Site.unit; rw [pow_one]
  have up : ∀ x, x ≤ (standPrice PL B).1.unit q.n 0 → x ≤ q.unit (standPrice PL B).1 1 := fun x hx => by rw [cu]; exact hx.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have sz : ∀ l ∈ c.lays, l.last ≤ (q.e - q.d).toNat ∧ 0 ≤ l.last := fun l hl => by
    have := lay_short (h.lays l hl) (q6.trans q3); have := (h.lays l hl).some; unfold Lay.last; omega
  have mem : ∀ L ∈ c.stands K q, ∃ γ l, c.lays[γ]? = some l ∧ L = c.stand K q γ l := fun L hL => by
    obtain ⟨i, hi, e⟩ := List.mem_mapIdx.1 hL
    exact ⟨i, c.lays[i], List.getElem?_eq_getElem hi, e.symm⟩
  have len : (c.stands K q).length = q.ws.length := by unfold High.stands; rw [List.length_mapIdx, h.count]
  have l₀ : 0 < c.lays.length := by rw [h.count]; exact hq.words.1
  have pick : ∀ L : StandLayer, ∃ y : ℕ × Lay, L ∈ c.stands K q → c.lays[y.1]? = some y.2 ∧ L = c.stand K q y.1 y.2 := fun L => by
    by_cases hL : L ∈ c.stands K q
    · obtain ⟨γ, l, a, b⟩ := mem L hL; exact ⟨(γ, l), fun _ => ⟨a, b⟩⟩
    · exact ⟨(0, c.lays[0]), fun g => absurd g hL⟩
  choose f hf using pick
  have inl : ∀ L ∈ c.stands K q, (f L).2 ∈ c.lays := fun L hL => List.mem_of_getElem? (hf L hL).1
  refine ⟨⟨fun L s => (f L).2.one q c.t (Z s), fun L s => (f L).2.two q c.t (Z s), fun L => (f L).2.ht, fun _ => date, fun Λ hΛ => ?_, fun L hL => ⟨(f L).1, (f L).2, (hf L hL).1, (hf L hL).2, fun s => ⟨rfl, rfl⟩, rfl⟩⟩,
    fun l hl => ⟨fun e0 => ?_, (h.lays l hl).points, (h.lays l hl).strict⟩, h.count, fun l hl => ?_, fun l hl => ⟨(h.lays l hl).fix.1.1, (h.lays l hl).fix.1.2, Fixed.Good.mono' (h.lays l hl).fix.2 (up _ p3)⟩⟩
  rotate_left
  · have := (h.lays l hl).some
    rw [← Array.length_toList, e0] at this; exact absurd this (lt_irrefl _)
  · have w := (h.lays l hl).wide
    have m := List.length_filter_le (fun z : Point => decide (c.t.l < z.2 ∧ z.2 ≤ c.t.w)) (Z s₀)
    change (band (Z s₀) c.t.l c.t.w).length ≤ _ at m
    calc l.ps.size * q.S ≤ (l.ps.size + 1) * (1 + 2 ^ k) * q.S := Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity)))
      _ ≤ 4 * (q.M + 1) * (band (Z s₀) c.t.l c.t.w).length := w
      _ ≤ 8 * (q.M * (q.ws.length + 1)) * (Z s₀).length := Nat.mul_le_mul (by nlinarith [Nat.zero_le (q.M * q.ws.length)]) m
      _ ≤ _ := by rw [cu]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ p4)
  -- the word of T2
  have own : ∀ L ∈ c.stands K q, LayIs q c.t (Z s₀) k (f L).2 (B.unit q.n 0) ∧ L.p₀ = 0 ∧ L.p₁ = (f L).2.last ∧ L.d = lg (q.e - q.d).toNat ∧ L.end_ = (f L).2.end_ := fun L hL => by
    refine ⟨h.lays _ (inl L hL), ?_⟩
    have e := (hf L hL).2
    generalize f L = y at e ⊢
    subst e; exact ⟨rfl, rfl, hq.logs.2, rfl⟩
  have rds : ∀ L ∈ c.stands K q, ∀ s, s₀ ≤ s → s ≤ now → (L.rA s).Reads (full c.t.l c.t.h 0 (f L).2.last) ((f L).2.one q c.t (Z s)) (q.reads PL) ∧ (L.rC s).Reads (full 0 (f L).2.last c.t.v c.t.w) ((f L).2.two q c.t (Z s)) (q.reads PL) := fun L hL s a b => by
    have := stand_reads hK hq h hs hl (hf L hL).1 a b
    rwa [← (hf L hL).2] at this
  have d0 : ∀ i, s₀ ≤ date i := fun i => h.track.zero ▸ h.track.is.mono.monotone (Nat.zero_le i)
  have big : ∀ r : ℤ, r ≤ (q.e - q.d).toNat → r < 2 ^ lg (q.e - q.d).toNat := fun r hr => lt_of_le_of_lt hr (by exact_mod_cast lt_scale (q.e - q.d).toNat)
  refine ⟨⟨by rw [len]; exact hq.words.1, q6, q5, by change c.t.h - c.t.l ≤ _; omega, by change c.t.w - c.t.v ≤ _; omega⟩, fun L hL => ?_, fun L hL => ⟨h.track.zero, ?_⟩, fun L hL i hi => ?_, fun L hL s p a b => ?_, fun L hL s => ?_, fun L hL s i hi => ?_,
    fun L hL s x j p a b hx hp hp' => ?_, ⟨by have := hq.slope; have := hq.labels; omega, fun L hL s x p a b _ _ _ _ => ?_⟩, hq.sample, fun s x j a b hx => ?_, fun u t a b d => score_masks hs hq c.t ⟨q4, q3⟩ a b (d.trans hl)⟩
  · obtain ⟨-, e1, e2, e3, -⟩ := own L hL
    have := sz _ (inl L hL)
    rw [e1, e2, e3]
    exact ⟨⟨by omega, by omega, big _ (by omega)⟩, big _ (by change c.t.h - c.t.l ≤ _; omega), big _ (by change c.t.w - c.t.v ≤ _; omega), Nat.le_succ _⟩
  · obtain ⟨-, e1, e2, -⟩ := own L hL
    have g := legs_good hK hG ht h hl far (hf L hL).1
    have eA : L.A = c.leg K q (f L).1 (f L).2 false := congrArg StandLayer.A (hf L hL).2
    have eC : L.C = c.leg K q (f L).1 (f L).2 true := congrArg StandLayer.C (hf L hL).2
    rw [e1, e2, eA, eC]
    exact g
  · obtain ⟨-, e1, e2, -⟩ := own L hL
    have r := rds L hL (date i) (d0 i) hi
    rw [e1, e2]
    exact ⟨fun x p g => ⟨(r.1 x p g).1, (r.1 x p g).2.trans p2⟩, fun x p g => ⟨(r.2 x p g).1, (r.2 x p g).2.trans p2⟩⟩
  · obtain ⟨g, e1, e2, -, e4⟩ := own L hL
    rw [e4]; rw [e1] at a; rw [e2] at b
    exact g.first s p a b
  · obtain ⟨g, e1, e2, -, e4⟩ := own L hL
    rw [e4, e1, e2]; exact g.bounds s
  · obtain ⟨v, v1, v2⟩ := h.ver_at hs hl (hf L hL).1 (d0 i) hi
    intro d e hE
    have eL := (hf L hL).2
    generalize f L = y at v1 v2 eL
    subst eL
    have v1' : c.ver d y.1 = some v := v1
    obtain ⟨sa, sc⟩ := stand_vals K q c y.2 v1'
    have tr : ∀ a s, ((c.stand K q y.1 y.2).tree a s d).val = v.tree a s := fun a s => by simp only [High.stand, val_bind, val_pure, High.seek_val, v1']
    have tc : ∀ a s, ((c.stand K q y.1 y.2).tree a s d).cost ≤ q.unit (standPrice PL B).1 1 := fun a s => by
      have sk := h.seek_cost (d0 i) y.1
      have e : ((c.stand K q y.1 y.2).tree a s d).cost = (c.seekT d y.1).cost := by simp only [High.stand, cost_bind, cost_pure, Nat.add_zero]
      unfold Site.reads at p2
      rw [e]; exact sk.trans (by omega)
    rcases hE with rfl | rfl
    · exact ⟨(tr false s).trans ((v2.trees false s).trans (edgeTree_same _ _ _ _ (fun p => (sa _ p).1.symm) fun p j => (sc p j).1.symm)), tc false s⟩
    · exact ⟨(tr true s).trans ((v2.trees true s).trans (edgeTree_same _ _ _ _ (fun p => (sc (-p) _).1.symm) fun p x => (sa (-x) (-p)).1.symm)), tc true s⟩
  · obtain ⟨g, e1, e2, -, -⟩ := own L hL
    rw [e1] at hp; rw [e2] at hp'
    obtain ⟨⟨x1, x2⟩, j1, j2⟩ := hx
    change c.t.l ≤ x at x1; change x ≤ c.t.h at x2; change c.t.v ≤ j at j1; change j ≤ c.t.w at j2
    exact lay_offer hq hs g a (b.trans hl) ⟨x1, by omega, j2⟩ ⟨hp, hp'⟩
  · obtain ⟨g1, g2, -⟩ := span_good hs a (b.trans hl) c.t
    exact leg_slope g1 g2 (by have := hq.slope; have := hq.labels; omega) hΛ x p
  · obtain ⟨⟨x1, x2⟩, j1, j2⟩ := hx
    change c.t.l ≤ x at x1; change x ≤ c.t.h at x2; change c.t.v ≤ j at j1; change j ≤ c.t.w at j2
    have C := cover_good hG he hk h hc a (b.trans hl) (x := x) (j := j) (by rw [← hc]; exact ⟨x1, x2, j1, j2, by omega⟩)
    have len' : (c.stands K q).length = c.lays.length := by rw [len, h.count]
    refine (Nat.mul_le_mul_left _ (card_move (c.stands K q) c.lays len' (fun L => ∃ p, (L.p₀ ≤ p ∧ p ≤ L.p₁) ∧ (x ≤ (f L).2.ht p ∧ (f L).2.ht p ≤ j) ∧ (f L).2.one q c.t (Z s) x p + (f L).2.two q c.t (Z s) p j = Story.T q Z s x j)
      (fun l => ∃ p, (0 ≤ p ∧ p ≤ l.last) ∧ l.one q c.t (Z s) x p + l.two q c.t (Z s) p j = Story.T q Z s x j) fun i hi hi' hC => ?_)).trans (C.trans len'.ge)
    · obtain ⟨p, ⟨p5, p6⟩, p7⟩ := hC
      have eL : (c.stands K q)[i] = c.stand K q i c.lays[i] := List.getElem_mapIdx ..
      have hL := List.getElem_mem hi
      obtain ⟨g, e1, e2, -, -⟩ := own _ hL
      have r1 := rds _ hL s a b
      have r2 := stand_reads hK hq h hs hl (List.getElem?_eq_getElem hi') a b
      rw [← eL] at r2
      have e5 : (f (c.stands K q)[i]).2.last = (c.lays[i]).last := by rw [← e2, eL]; rfl
      rw [e5] at r1
      have f1 : (full c.t.l c.t.h 0 (c.lays[i]).last).Feas x p := feas_full.2 ⟨⟨x1, x2⟩, p5, p6⟩
      have f2 : (full 0 (c.lays[i]).last c.t.v c.t.w).Feas p j := feas_full.2 ⟨⟨p5, p6⟩, j1, j2⟩
      have k1 := (r1.1 x p f1).1.symm.trans (r2.1 x p f1).1
      have k2 := (r1.2 p j f2).1.symm.trans (r2.2 p j f2).1
      have k3 : (f (c.stands K q)[i]).2.one q c.t (Z s) x p + (f (c.stands K q)[i]).2.two q c.t (Z s) p j = Story.T q Z s x j := by rw [k1, k2]; exact p7
      refine ⟨p, ⟨by rw [e1]; exact p5, by rw [e2, e5]; exact p6⟩, ?_, k3⟩
      by_contra hn
      have := (lay_offer hq hs g a (b.trans hl) ⟨x1, by omega, j2⟩ ⟨p5, by rw [e5]; exact p6⟩).2 hn
      omega

end RangeLIS.Curve.Little
