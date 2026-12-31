import RangeLIS.Short.AdvanceMarks
import RangeLIS.Short.AdvanceFlat

/-!
# Short proof: the jumps of the weights

**Paper:** `lem:advance`: "something changes for name `i` only if the term is marked or if `ΔF^{f-1}_i` jumps inside of `Ξ`."

`swept g m w`: the weights of the name after the jumps up to the site `m`: at the site `x` the change `g (min x m)` is there, minus the change at the first site of the term (weights are normalised).  `jumps_spec`: one jump after the other; only terms with `m` as a site, and not as the last one, are touched.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.Ind (Truth Place)
open DynLIS.CubeOuter (Price lg)

/-- The weights when the jumps up to `m` are done. -/
def swept (g : ℤ → ℤ) (m : ℤ) (a : Pass.Term → ℤ → ℤ) (t : Pass.Term) (x : ℤ) : ℤ := a t x + (g (min x m) - g (min t.X₀ m))

theorem total_replicate (N : ℕ) (b : Bool) (u v p : ℤ) : total (List.replicate N (b, u, v)) p = if u ≤ p ∧ p ≤ v then (if b then (N : ℤ) else -N) else 0 := by
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [List.replicate_succ]
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases b <;> simp only [BelowHalf.Dual.sign] <;> split_ifs <;> simp_all <;> omega

/-- The next jump, by `c`, is behind `m`; the piece behind it ends with `m'`. -/
theorem swept_next {g : ℤ → ℤ} {m m' c : ℤ} (hm : m < m') (hg : ∀ x, m + 1 ≤ x → x ≤ m' → g x = g m + c) (a : Pass.Term → ℤ → ℤ) (t : Pass.Term) (x : ℤ) (h0 : t.X₀ ≤ x) (h1 : x ≤ t.X₁) :
    swept g m' a t x = swept g m a t x + if t.X₀ ≤ m ∧ m < t.X₁ then (if m + 1 ≤ x ∧ x ≤ t.X₁ then c else 0) else 0 := by
  unfold swept
  have key : ∀ y, g (min y m') = g (min y m) + if m + 1 ≤ y then c else 0 := fun y => by
    split_ifs with q
    · rw [min_eq_right (a := y) (b := m) (by omega), hg _ (le_min q (by omega)) (min_le_right _ _)]
    · rw [min_eq_left (a := y) (b := m') (by omega), min_eq_left (a := y) (b := m) (by omega), add_zero]
  rw [key x, key t.X₀]
  split_ifs <;> omega

/-- The weights of the name `i` are replaced. -/
def setW (w : Pass.Term → ℤ → ℤ → ℤ) (i : ℤ) (v : Pass.Term → ℤ → ℤ) : Pass.Term → ℤ → ℤ → ℤ := fun t j => if j = i then v t else w t j

theorem recOk_values {n κ cl : ℕ} {W : Truth} {J : Place} {i₀ i₁ : ℤ} {dc : ℕ} {dt : ℤ → ℕ} {w w' : Pass.Term → ℤ → ℤ → ℤ} {τ : TermView} {r : TRec} (hX : τ.box.X₀ ≤ τ.box.X₁)
    (h : RecOk n κ cl W J i₀ i₁ dc dt w τ r) (e : ∀ i, i₀ ≤ i → i ≤ i₁ → ∀ x, τ.box.X₀ ≤ x → x ≤ τ.box.X₁ → w' τ.box i x = w τ.box i x) : RecOk n κ cl W J i₀ i₁ dc dt w' τ r :=
  ⟨h.fits, fun j a b => (h.now j a b).weights hX (e j a b), h.cols⟩

theorem recOk_weights {n κ cl : ℕ} {W : Truth} {J : Place} {i₀ i₁ i : ℤ} {dc : ℕ} {dt : ℤ → ℕ} {w : Pass.Term → ℤ → ℤ → ℤ} {v v' : Pass.Term → ℤ → ℤ} {τ : TermView} {r : TRec} (hX : τ.box.X₀ ≤ τ.box.X₁)
    (h : RecOk n κ cl W J i₀ i₁ dc dt (setW w i v) τ r) (e : ∀ x, τ.box.X₀ ≤ x → x ≤ τ.box.X₁ → v' τ.box x = v τ.box x) : RecOk n κ cl W J i₀ i₁ dc dt (setW w i v') τ r :=
  recOk_values hX h fun j _ _ x x0 x1 => by unfold setW; split_ifs <;> [exact e x x0 x1; rfl]

/-- One jump in one term. -/
theorem jump_spec : ∃ P : Price, ∀ (n κ cl ω : ℕ) (W : Truth) (J : Place) (u D : ℕ) (τ : TermView) (r : TRec) (i i₀ i₁ m m' c : ℤ) (dc : ℕ) (dt : ℤ → ℕ) (w : Pass.Term → ℤ → ℤ → ℤ) (a : Pass.Term → ℤ → ℤ) (g : ℤ → ℤ),
    τ.Good W J u D ω ω ω ω True → ω ≤ κ → 1 ≤ κ → i₀ ≤ i → i ≤ i₁ → dt i = D → m < m' → (∀ x, m + 1 ≤ x → x ≤ m' → g x = g m + c) → RecOk n κ cl W J i₀ i₁ dc dt (setW w i (swept g m a)) τ r →
    let r' := ASt.jumpT i m c τ r
    RecOk n κ (cl + 4 * (c.natAbs + 1)) W J i₀ i₁ dc dt (setW w i (swept g m' a)) τ r'.val ∧ r'.cost ≤ (κ + 1) * (P.unit n κ + 1) * (c.natAbs + 1) := by
  obtain ⟨P, h⟩ := rec_move
  refine ⟨P, fun n κ cl ω W J u D τ r i i₀ i₁ m m' c dc dt w a g ht l l1 i1 i2 hd hm hg hr => ?_⟩
  have hX := ht.box.1.x
  have nx := fun x h0 h1 => swept_next hm hg a τ.box x h0 h1
  dsimp only
  unfold ASt.jumpT
  split_ifs with q
  · have w0 : setW w i (swept g m a) τ.box i = swept g m a τ.box := by unfold setW; rw [if_pos rfl]
    have k := h n κ cl _ _ _ true r τ W J D D i i₀ i₁ (swept g m a τ.box) (List.replicate c.natAbs (decide (0 < c), m + 1, τ.box.X₁)) (term_after ht l l1) hr.fits i1 i2 (by have := hr.now i i1 i2; rwa [hd, w0] at this)
    simp only [val_bind, cost_bind, val_replicateL, cost_replicateL]
    dsimp only at k
    generalize recT true i (List.replicate c.natAbs (decide (0 < c), m + 1, τ.box.X₁)) τ r = R at k
    obtain ⟨a1, a2, a3, a4, a5⟩ := k
    have ll : cl + 4 * (0 + (List.replicate c.natAbs (decide (0 < c), m + 1, τ.box.X₁)).length + 1) ≤ cl + 4 * (c.natAbs + 1) := by rw [List.length_replicate]; omega
    replace a1 := a1.later ll
    replace a2 := a2.later ll
    refine ⟨⟨a1, fun j j1 j2 => ?_, a4 _ _ hr.cols⟩, ?_⟩
    · by_cases e : j = i
      · subst e
        rw [hd]
        refine a2.weights hX fun x h0 h1 => ?_
        unfold setW
        rw [if_pos rfl, nx x h0 h1, if_pos q, total_replicate]
        congr 1
        split_ifs with p1 p2 <;> simp only [decide_eq_true_eq] at * <;> omega
      · have := (a3 cl j _ _ j1 j2 e (hr.now j j1 j2)).later (Nat.le_add_right cl (4 * (c.natAbs + 1)))
        unfold setW at this ⊢
        rwa [if_neg e] at this ⊢
    · rw [List.length_replicate] at a5
      have e : (κ + 1) * (P.unit n κ + 1) * (c.natAbs + 1) = (κ + 1) * P.unit n κ * (c.natAbs + 1) + κ * (c.natAbs + 1) + (c.natAbs + 1) := by ring
      have e' : (κ + 1) * P.unit n κ * (0 + c.natAbs + 0 + 0 + 1) = (κ + 1) * P.unit n κ * (c.natAbs + 1) := by ring
      omega
  · exact ⟨(recOk_weights hX hr fun x h0 h1 => by rw [nx x h0 h1, if_neg q, add_zero]).later (Nat.le_add_right _ _), Nat.zero_le _⟩

/-- **All jumps** of the change `g` of the weights of the name `i`. -/
theorem jumps_spec : ∃ P : Price, ∀ (n κ ω : ℕ) (s : ASt) (G : GView) (W : Truth) (J : Place) (u D f : ℕ) (Dom : ℤ → ℤ → Prop) (src : List PaperText.Below.Pt) (i' i i₀ i₁ : ℤ) (dc : ℕ) (dt : ℤ → ℕ) (w : Pass.Term → ℤ → ℤ → ℤ) (a : Pass.Term → ℤ → ℤ) (g : ℤ → ℤ),
    G.Good W J u D ω ω ω ω True Dom src i' → s.Keys G f → 1 ≤ ω → ω ≤ κ → 6 * s.d + 3 ≤ κ → i₀ ≤ i → i ≤ i₁ → dt i = D →
    ∀ (L : List Piece) (cl : ℕ) (r : Piece) (lo : ℤ) (T : Dic TRec), J.d ≤ lo → Splits g J.e lo (r :: L) → Held s T G f (RecOk n κ cl W J i₀ i₁ dc dt (setW w i (swept g r.2.1 a))) → T.All (TRec.Sz cl i₁) →
    let R := s.jumpsT G f i (r :: L) T
    Held s R.val G f (RecOk n κ (cl + 8 * vary g r.2.1 J.e) W J i₀ i₁ dc dt (setW w i (swept g J.e a))) ∧
      (∀ k < 2 ^ (3 * s.d), (∀ j τ, (G.term j).val = some τ → k ≠ s.termKey f τ.box) → (R.val.getT (3 * s.d) k).val = (T.getT (3 * s.d) k).val) ∧
      R.val.All (TRec.Sz (cl + 8 * vary g r.2.1 J.e) i₁) ∧ R.cost ≤ 8 * (κ + 1) ^ 3 * (P.unit n κ + 1) * (L.length + vary g r.2.1 J.e + 1) := by
  obtain ⟨P, h⟩ := jump_spec
  refine ⟨P, fun n κ ω s G W J u D f Dom src i' i i₀ i₁ dc dt w a g hG K o1 l ld i1 i2 hd L => ?_⟩
  set Λ := 8 * (κ + 1) ^ 3 * (P.unit n κ + 1) with eΛ
  have p3 : κ + 1 ≤ (κ + 1) ^ 3 := Nat.le_self_pow (by omega) _
  have Λ1 : κ + 1 ≤ Λ := by
    calc κ + 1 ≤ (κ + 1) ^ 3 := p3
      _ ≤ (κ + 1) ^ 3 * (8 * (P.unit n κ + 1)) := Nat.le_mul_of_pos_right _ (by omega)
      _ = Λ := by rw [eΛ]; ring
  induction L with
  | nil =>
    intro cl r lo T hlo hS hT hz
    obtain ⟨⟨-, r1, r2⟩, -, r3⟩ := hS
    have e : r.2.1 = J.e := by simp only [Splits] at r3; omega
    rw [e] at hT
    simp only [ASt.jumpsT, val_bind, cost_bind, val_tick, cost_tick, val_pure, cost_pure]
    exact ⟨hT.imp fun _ _ q => q.later (Nat.le_add_right _ _), fun _ _ _ => trivial, hz.imp fun _ q => q.later (Nat.le_add_right _ _), le_trans (by omega : 1 + 0 ≤ Λ) (Nat.le_mul_of_pos_right _ (by omega))⟩
  | cons r' L ih =>
    intro cl r lo T hlo hS hT hz
    obtain ⟨⟨r0, r1, r2⟩, r4, hS'⟩ := hS
    have hS'' := hS'
    obtain ⟨⟨q0, q1, q2⟩, q4, -⟩ := hS'
    have gm : g r.2.1 = r.2.2 := r4 _ r1 le_rfl
    have hg : ∀ x, r.2.1 + 1 ≤ x → x ≤ r'.2.1 → g x = g r.2.1 + (r'.2.2 - r.2.2) := fun x x1 x2 => by rw [q4 x x1 x2, gm]; omega
    have lt : r.2.1 < r'.2.1 := by omega
    obtain ⟨s1, s2, s3⟩ := hG.sites r.2.1 (by omega) r2
    have va := vary_add (g := g) lt.le q2
    have vj := jump_le_vary (g := g) lt.le
    rw [q4 _ q1 le_rfl, gm] at vj
    set c := r'.2.2 - r.2.2 with ec
    by_cases z : r'.2.2 = r.2.2
    · have qv : (s.jumpsT G f i (r :: r' :: L) T).val = (s.jumpsT G f i (r' :: L) T).val := by simp only [ASt.jumpsT, val_bind, if_pos z, val_pure]
      have qc : (s.jumpsT G f i (r :: r' :: L) T).cost = 1 + ((G.sites r.2.1).cost + (0 + (s.jumpsT G f i (r' :: L) T).cost)) := by simp only [ASt.jumpsT, val_bind, cost_bind, cost_tick, if_pos z, val_pure, cost_pure]
      dsimp only
      rw [qv, qc, List.length_cons]
      have k := ih cl r' _ T (by omega) hS'' (fun j τ e => by
        obtain ⟨x, x1, x2⟩ := hT j τ e
        have hX := ((hG.term j).2.2 τ e).box.1.x
        exact ⟨x, x1, recOk_weights hX x2 fun y y0 y1 => by
          rw [swept_next lt hg a τ.box y y0 y1]
          have : c = 0 := by omega
          simp [this]⟩) hz
      dsimp only at k
      generalize s.jumpsT G f i (r' :: L) T = R at k
      obtain ⟨k1, k2, kz, k3⟩ := k
      refine ⟨k1.imp fun _ _ q => q.later (by omega), k2, kz.imp fun _ q => q.later (by omega), ?_⟩
      have := Nat.mul_le_mul_left Λ (show L.length + vary g r'.2.1 J.e + 1 + 1 ≤ L.length + 1 + vary g r.2.1 J.e + 1 by omega)
      rw [Nat.mul_add Λ _ 1] at this
      omega
    · have qv : (s.jumpsT G f i (r :: r' :: L) T).val = (s.jumpsT G f i (r' :: L) (s.eachT G f (ASt.jumpT i r.2.1 c) (G.sites r.2.1).val T).val).val := by simp only [ASt.jumpsT, val_bind, if_neg z, ← ec]
      have qc : (s.jumpsT G f i (r :: r' :: L) T).cost = 1 + ((G.sites r.2.1).cost + ((s.eachT G f (ASt.jumpT i r.2.1 c) (G.sites r.2.1).val T).cost + (s.jumpsT G f i (r' :: L) (s.eachT G f (ASt.jumpT i r.2.1 c) (G.sites r.2.1).val T).val).cost)) := by simp only [ASt.jumpsT, val_bind, cost_bind, cost_tick, if_neg z, ← ec]
      dsimp only
      rw [qv, qc, List.length_cons]
      have hh : ∀ j τ, (G.term j).val = some τ → _ := fun j τ e x hx => h n κ cl ω W J u D τ x i i₀ i₁ r.2.1 r'.2.1 c dc dt w a g ((hG.term j).2.2 τ e) l (by omega) i1 i2 hd lt hg hx
      have E := each_spec K (fun j => (hG.term j).1) (Z := TRec.Sz (cl + 4 * (c.natAbs + 1)) i₁) (hZ := fun _ _ q => q.fits.sz) (m := ASt.jumpT i r.2.1 c) (c := fun _ => (κ + 1) * (P.unit n κ + 1) * (c.natAbs + 1)) (Q := RecOk n κ cl W J i₀ i₁ dc dt (setW w i (swept g r.2.1 a))) (Q' := RecOk n κ (cl + 4 * (c.natAbs + 1)) W J i₀ i₁ dc dt (setW w i (swept g r'.2.1 a)))
        (G.sites r.2.1).val T s2 (fun j _ τ e x hx => hh j τ e x hx) (fun j τ e => by
          obtain ⟨x, x1, x2⟩ := hT j τ e
          refine ⟨x, x1, ?_⟩
          split_ifs with mem
          · exact x2
          · have hX := ((hG.term j).2.2 τ e).box.1.x
            refine (recOk_weights hX x2 fun y y0 y1 => ?_).later (Nat.le_add_right _ _)
            rw [swept_next lt hg a τ.box y y0 y1, if_neg fun q => mem ((s3 j).2 ⟨τ, e, q.1, q.2.le⟩), add_zero]) (hz.imp fun _ q => q.later (Nat.le_add_right _ _))
      have len := height_few hG r.2.1 s2 fun j hj => by
        obtain ⟨τ, a1, a2, a3⟩ := (s3 j).1 hj
        have g := (hG.term j).2.2 τ a1
        have b := g.box.2
        have k := g.kind
        exact ⟨τ, a1, a2, a3.trans (by split_ifs at k <;> omega)⟩
      dsimp only at E
      generalize s.eachT G f (ASt.jumpT i r.2.1 c) (G.sites r.2.1).val T = T' at E
      obtain ⟨e1, e2, ez, e3⟩ := E
      have k := ih (cl + 4 * (c.natAbs + 1)) r' _ T'.val (by omega) hS'' e1 ez
      dsimp only at k
      generalize s.jumpsT G f i (r' :: L) T'.val = R at k
      obtain ⟨k1, k2, kz, k3⟩ := k
      refine ⟨k1.imp fun _ _ q => q.later (by omega), fun k hk q => (k2 k hk q).trans (e2 k hk fun j _ τ e => q j τ e), kz.imp fun _ q => q.later (by omega), ?_⟩
      have c1 : 1 ≤ c.natAbs := by omega
      have sum : ((G.sites r.2.1).val.map (costOf G fun _ => (κ + 1) * (P.unit n κ + 1) * (c.natAbs + 1))).sum ≤ (G.sites r.2.1).val.length * ((κ + 1) * (P.unit n κ + 1) * (c.natAbs + 1)) := by
        have := List.sum_le_card_nsmul ((G.sites r.2.1).val.map (costOf G fun _ => (κ + 1) * (P.unit n κ + 1) * (c.natAbs + 1))) ((κ + 1) * (P.unit n κ + 1) * (c.natAbs + 1)) fun x hx => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
          unfold costOf; split <;> [exact le_rfl; exact Nat.zero_le _]
        simpa using this
      have w1 : ω * ω ≤ (κ + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      set N := (G.sites r.2.1).val.length
      set p := P.unit n κ
      have t1 : N * ((κ + 1) * (p + 1) * (c.natAbs + 1)) ≤ 2 * (κ + 1) ^ 3 * (p + 1) * c.natAbs := by
        calc _ ≤ (κ + 1) ^ 2 * ((κ + 1) * (p + 1) * (2 * c.natAbs)) := Nat.mul_le_mul (len.trans w1) (Nat.mul_le_mul_left _ (by omega))
          _ = _ := by ring
      have t2 : N * (ω + 6 * s.d + 3) ≤ 2 * (κ + 1) ^ 3 * (p + 1) * c.natAbs := by
        calc _ ≤ (κ + 1) ^ 2 * (2 * (κ + 1)) := Nat.mul_le_mul (len.trans w1) (by omega)
          _ = 2 * (κ + 1) ^ 3 := by ring
          _ ≤ 2 * (κ + 1) ^ 3 * ((p + 1) * c.natAbs) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) c1)
          _ = _ := by ring
      have t3 : ω + 3 ≤ 4 * (κ + 1) ^ 3 * (p + 1) * c.natAbs := by
        calc ω + 3 ≤ 4 * (κ + 1) ^ 3 := by omega
          _ ≤ 4 * (κ + 1) ^ 3 * ((p + 1) * c.natAbs) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) c1)
          _ = _ := by ring
      have t4 : 2 * (κ + 1) ^ 3 * (p + 1) * c.natAbs + 2 * (κ + 1) ^ 3 * (p + 1) * c.natAbs + 4 * (κ + 1) ^ 3 * (p + 1) * c.natAbs = Λ * c.natAbs := by rw [eΛ]; ring
      have t5 := Nat.mul_le_mul_left Λ (show L.length + vary g r'.2.1 J.e + 1 + c.natAbs ≤ L.length + 1 + vary g r.2.1 J.e + 1 by omega)
      rw [Nat.mul_add Λ _ c.natAbs] at t5
      omega

end RangeLIS.Short
