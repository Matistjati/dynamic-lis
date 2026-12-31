import RangeLIS.Curve.OInv

/-!
# What an opening keeps, and how it tells the groups

**Paper:** `lem:low-step`.

`keep_spec`: the page of a private opening, with the comparison with the opening before.  `tellT_spec`: one command for each group of a row.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Table)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

/-- The price of `keepT`. -/
theorem keep_price {g g' V P τ p : ℕ} (h : p ≤ P * (V + 1)) : g' + 1 + (g' + 1 + (g' + 1 + 1 + (g + 1 + (g + 1 + (g + 1 + 1 + (τ + (p + 0))))))) ≤ 10 * (P + τ + 1) * ((1 + g + g') * (V + 1)) := by
  set T := (1 + g + g') * (V + 1) with eT
  have t0 : 1 + g + g' ≤ T := Nat.le_mul_of_pos_right _ (Nat.succ_pos V)
  have t1 : V + 1 ≤ T := Nat.le_mul_of_pos_left _ (by omega)
  have a := h.trans (Nat.mul_le_mul_left P t1)
  have b : τ ≤ τ * T := Nat.le_mul_of_pos_right _ (by omega)
  calc _ ≤ 8 * T + τ * T + P * T := by omega
    _ = (8 + τ + P) * T := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- **The page of the opening at the date `D`.** -/
theorem keep_spec (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hD : u ≤ D ∧ D ≤ now) {nn : ℕ} (hn : W.n ≤ nn ∧ c ≤ nn) {o : Opening Ver} (ho : Seen Y W I C g g' cut cut' V κ D kl o) :
    let r := x.keepT D o
    r.val.date = D ∧ Page W I C g g' cut cut' V κ r.val ∧ (∀ q, O.getLast? = some q → Exact r.val.diff.testT (full C.r₁ C.c₁ C.c₁ C.c₂) (fun i j => I.score W D i j - I.score W q.date i j) (periodGood.1.unit nn 0)) ∧
      r.cost ≤ 10 * (periodGood.1.unit nn 0 + tp nn + 1) * ((1 + g + g') * (V + 1)) := by
  intro r
  obtain ⟨x1, x2, x3⟩ := h.ends
  have la := E.labels
  have od := E.order
  have sm := E.small
  -- the last opening
  have get := h.book.rep.get hn.2 (k := x.m - 1) (by have := h.book.rep.len; have := h.book.num; omega)
  have last : (x.opens.get ((x.m - 1 : ℕ) : ℤ)).val = O.getLast? := by rw [get.1, h.book.num, List.getLast?_eq_getElem?]
  -- the comparison
  set X := (match O.getLast? with | none => o.rects | some q => q.rects) with eX
  have er : r.val = ⟨D, ((o.back.map Kept.store) ++ [o.turn]).toArray, ((o.front.map Kept.store) ++ [o.exit]).toArray, o.exit, o.rects, (periodT C.r₁ C.c₁ C.c₂ X o.rects).val⟩ := by
    show Begin.mk D _ _ _ _ (periodT x.a x.μ x.b (match (x.opens.get ((x.m - 1 : ℕ) : ℤ)).val with | none => o.rects | some q => q.rects) o.rects).val = _
    rw [last, x1, x2, x3]; rfl
  have ec : r.cost = o.back.length + 1 + ((o.back.map Kept.store).length + 1 + (((o.back.map Kept.store) ++ [o.turn]).length + 1 + (o.front.length + 1 + ((o.front.map Kept.store).length + 1 + (((o.front.map Kept.store) ++ [o.exit]).length + 1 + ((x.opens.get ((x.m - 1 : ℕ) : ℤ)).cost + ((periodT C.r₁ C.c₁ C.c₂ X o.rects).cost + 0))))))) := by
    show _ + (_ + (_ + (_ + (_ + (_ + (_ + ((periodT x.a x.μ x.b (match (x.opens.get ((x.m - 1 : ℕ) : ℤ)).val with | none => o.rects | some q => q.rects) o.rects).cost + 0))))))) = _
    rw [last, x1, x2, x3]; rfl
  have per : ∀ v, u ≤ v → v ≤ D → X.length ≤ 2 * V + 1 → (∀ y ∈ X, y.1.r₁ ≤ y.1.r₂ ∧ y.1.c₁ ≤ y.1.c₂) → (∀ i j, (full C.r₁ C.c₁ C.c₁ C.c₂).Feas i j → rectSum X i j = I.score W v i j) →
      Exact (periodT C.r₁ C.c₁ C.c₂ X o.rects).val.testT (full C.r₁ C.c₁ C.c₁ C.c₂) (fun i j => I.score W D i j - I.score W v i j) (periodGood.1.unit nn 0) ∧ (periodT C.r₁ C.c₁ C.c₂ X o.rects).cost ≤ periodGood.1.unit nn 0 * (V + 1) := fun v v1 v2 hl hb hs => by
    have T0 : (at_ W I C g cut v D).T false = I.score W v := at_T (d := false) E.one E.run v2 E.cuts
    have T1 : (at_ W I C g cut v D).T true = I.score W D := at_T (d := true) E.one E.run v2 E.cuts
    have := periodGood.2 nn V (at_ W I C g cut v D) X o.rects (E.ok v2) (show C.c₂ - C.r₁ ≤ nn by omega) (by omega) hl ho.boxes.2 (fun y hy => (List.mem_append.1 hy).elim (hb y) (ho.boxes.1 y)) fun i j f => ⟨by rw [T0]; exact hs i j f, by rw [T1]; exact ho.rects i j f⟩
    rw [T0, T1] at this; exact this
  have pr : (periodT C.r₁ C.c₁ C.c₂ X o.rects).cost ≤ periodGood.1.unit nn 0 * (V + 1) ∧ ∀ q, O.getLast? = some q → Exact (periodT C.r₁ C.c₁ C.c₂ X o.rects).val.testT (full C.r₁ C.c₁ C.c₁ C.c₂) (fun i j => I.score W D i j - I.score W q.date i j) (periodGood.1.unit nn 0) := by
    cases hq : O.getLast? with
    | none =>
      have e : X = o.rects := by rw [eX, hq]
      refine ⟨(per D hD.1 le_rfl (by rw [e]; exact ho.boxes.2) (by rw [e]; exact ho.boxes.1) (by rw [e]; exact ho.rects)).2, fun q a => by cases a⟩
    | some q =>
      have e : X = q.rects := by rw [eX, hq]
      have hm := List.mem_of_getLast? hq
      have pg := h.pages q hm
      have pt := h.past q hm
      have := per q.date pt.1 pt.2 (by rw [e]; exact pg.boxes.2) (by rw [e]; exact pg.boxes.1) (by rw [e]; exact pg.rects)
      refine ⟨this.2, fun q' a => ?_⟩
      obtain rfl := Option.some.inj a
      exact this.1
  obtain ⟨l1, l2⟩ := ho.len
  have arr : ∀ {L : List (Kept Ver)} {t : Sweep} {k : ℕ}, (((L.map Kept.store) ++ [t]).toArray)[k]? = if k < L.length then (L[k]?).map Kept.store else if k = L.length then some t else none := fun {L t k} => by
    rw [List.getElem?_toArray]
    split_ifs with a b
    · rw [List.getElem?_append_left (by simpa using a), List.getElem?_map]
    · subst b; simp
    · exact List.getElem?_eq_none (by simp; omega)
  refine ⟨by rw [er], ⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_, ?_⟩, by rw [er]; exact pr.2, ?_⟩
  · rw [er]
    show ∃ B, (((o.back.map Kept.store) ++ [o.turn]).toArray)[k]? = some B ∧ _
    rw [arr, l1]
    rcases Nat.lt_or_ge k g' with q | q
    · obtain ⟨p, d, a1, -, a3, -⟩ := ho.back k q
      exact ⟨p.store, by rw [ite_eq_left q, a1]; rfl, a3⟩
    · obtain rfl : k = g' := by omega
      exact ⟨o.turn, by simp, ho.turn⟩
  · rw [er]
    show ∃ B, (((o.front.map Kept.store) ++ [o.exit]).toArray)[k]? = some B ∧ _
    rw [arr, l2]
    rcases Nat.lt_or_ge k g with q | q
    · obtain ⟨p, d, a1, -, a3, -⟩ := ho.front k q
      exact ⟨p.store, by rw [ite_eq_left q, a1]; rfl, a3⟩
    · obtain rfl : k = g := by omega
      exact ⟨o.exit, by simp, ho.exit⟩
  · rw [er]; exact ho.exit
  · rw [er]; exact ho.boxes
  · rw [er]; exact ho.rects
  · rw [ec]
    simp only [List.length_append, List.length_map, List.length_singleton, l1, l2]
    refine le_trans ?_ (keep_price (g := g) (g' := g') (τ := tp nn) pr.1)
    have := get.2
    omega

/-! ### One command for each group -/

/-- The group after its command. -/
def told (x : Cross A) (back : Bool) (D k : ℕ) (d : Kid A) (Cp : A.Cap) (p : Kept Ver) : Kid A := ⟨d.I, (A.act (x.lent back k) d.st D (.open_ Cp p.vers)).val⟩

theorem tellT_spec {back : Bool} {c n : ℕ} (hc : c ≤ n) {q : ℕ → ℕ} : ∀ (Fs : List (Kid A)) (Cs : List A.Cap) (Vs : List (Kept Ver)) (k : ℕ) (T : Table (Kid A)) (R : List (Kid A)), Rep T c R → (∀ i, R[k + i]? = Fs[i]?) → Fs.length = Cs.length → Fs.length = Vs.length →
    (∀ i d Cp p, Fs[i]? = some d → Cs[i]? = some Cp → Vs[i]? = some p → (A.act (x.lent back (k + i)) d.st D (.open_ Cp p.vers)).cost ≤ q (k + i)) → let r := x.tellT back D k Fs Cs Vs T
    ∃ R', Rep r.val c R' ∧ R'.length = R.length ∧ (∀ i < k, R'[i]? = R[i]?) ∧ (∀ i d Cp p, Fs[i]? = some d → Cs[i]? = some Cp → Vs[i]? = some p → R'[k + i]? = some (told x back D (k + i) d Cp p)) ∧
      r.cost ≤ ∑ i ∈ Finset.range Fs.length, q (k + i) + (tp n + 1) * (Fs.length + 1)
  | [], Cs, Vs, k, T, R, hT, hR, h1, h2, hq => ⟨R, by simpa [Cross.tellT] using hT, rfl, fun _ _ => rfl, fun i d Cp p a => by simp at a, by simp [Cross.tellT]⟩
  | d :: Fs, [], _, k, T, R, hT, hR, h1, h2, hq => by simp at h1
  | d :: Fs, Cp :: Cs, [], k, T, R, hT, hR, h1, h2, hq => by simp at h2
  | d :: Fs, Cp :: Cs, p :: Vs, k, T, R, hT, hR, h1, h2, hq => by
    have h0 := hR 0
    rw [Nat.add_zero] at h0
    have hk : k < R.length := (List.getElem?_eq_some_iff.1 h0).1
    obtain ⟨a, b⟩ := hT.set hc hk (told x back D k d Cp p)
    obtain ⟨R', r1, r2, r3, r4, r5⟩ := tellT_spec hc Fs Cs Vs (k + 1) _ (R.set k (told x back D k d Cp p)) a (fun i => by rw [List.getElem?_set_ne (by omega), show k + 1 + i = k + (i + 1) by ring, hR]; rfl) (by simpa using h1) (by simpa using h2)
      fun i d' Cp' p' e1 e2 e3 => by rw [show k + 1 + i = k + (i + 1) by ring]; exact hq (i + 1) d' Cp' p' e1 e2 e3
    refine ⟨R', r1, by rw [r2, List.length_set], fun i hi => by rw [r3 i (by omega), List.getElem?_set_ne (by omega)], fun i d' Cp' p' e1 e2 e3 => ?_, ?_⟩
    · cases i with
      | zero =>
        obtain rfl := Option.some.inj e1; obtain rfl := Option.some.inj e2; obtain rfl := Option.some.inj e3
        rw [Nat.add_zero, r3 k (by omega), List.getElem?_set_self hk]
      | succ i => rw [show k + (i + 1) = k + 1 + i by ring]; exact r4 i d' Cp' p' e1 e2 e3
    · have e : (x.tellT back D k (d :: Fs) (Cp :: Cs) (p :: Vs) T).cost = 1 + ((A.act (x.lent back k) d.st D (.open_ Cp p.vers)).cost + ((T.put k (told x back D k d Cp p)).cost + (x.tellT back D (k + 1) Fs Cs Vs (T.put k (told x back D k d Cp p)).val).cost)) := rfl
      have q0 := hq 0 d Cp p rfl rfl rfl
      rw [Nat.add_zero] at q0
      rw [e, List.length_cons, Finset.sum_range_succ', Nat.add_zero]
      have s : ∑ i ∈ Finset.range Fs.length, q (k + 1 + i) = ∑ i ∈ Finset.range Fs.length, q (k + (i + 1)) := Finset.sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by ring]
      rw [s] at r5
      have z : q (k + 0) = q k := rfl
      have m : (tp n + 1) * (Fs.length + 1 + 1) = (tp n + 1) * (Fs.length + 1) + (tp n + 1) := by ring
      omega

end RangeLIS.Curve.Low
