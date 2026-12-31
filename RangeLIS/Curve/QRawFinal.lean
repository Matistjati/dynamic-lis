import RangeLIS.Curve.QRawGood

/-!
# The raw test of a group: flags and price

**Paper:** `lem:dates`.

`groupTestGood`: the two tests of the retired regions and the test of the touched terms add up (`TestAt.add`); the flags and the allowances are sums over the terms.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)
open Steps

variable {ι : Type} {G : History} {w κ φ q n u t : ℕ} {PC : Term → ℕ} {Q : Services} {serve : Term → Steps (TermS ι)} {f : Factor} {lay : ι → Layer}

/-- A sum over the listed services is a sum over the terms. -/
theorem all_sum {R : RawS ι} {Cs : List Term} (hR : R.all.Perm (Cs.map fun C => (serve C).val)) (a : UsualS → ℕ) (b : HighS ι → ℕ) :
    (R.usual.map a).sum + (R.high.map b).sum = (Cs.map fun C => match (serve C).val with | .usual z => a z | .high h => b h).sum := by
  let g : TermS ι → ℕ := fun z => match z with | .usual z => a z | .high h => b h
  have e : (R.all.map g).sum = (R.usual.map a).sum + (R.high.map b).sum := by
    rw [RawS.all, List.map_append, List.sum_append, List.map_map, List.map_map]; rfl
  rw [← e, (hR.map g).sum_eq, List.map_map]; rfl

theorem sum_affine (a b : ℕ) (c : Term → ℕ) : ∀ Cs : List Term, (Cs.map fun C => a + b * c C).sum = a * Cs.length + b * (Cs.map c).sum
  | [] => by simp
  | C :: Cs => by rw [List.map_cons, List.sum_cons, sum_affine a b c Cs, List.map_cons, List.sum_cons, List.length_cons]; ring

variable {R : RawS ι} {Cs : List Term}

theorem raws_fails (hC : ∀ C, C ∈ Cs ↔ Lasting G u t C) (hs : ∀ C, Lasting G u t C → TermOk f lay κ φ q C (PC C) (G.count C.dom u t) (serve C).val) (hR : R.all.Perm (Cs.map fun C => (serve C).val)) :
    R.fails (fun z => φ * G.count z.box u t) (fun h => φ * G.count h.box u t) (fun h => G.count h.box u t) ≤ 8 * Cs.length + (4 * q * φ + 2 * φ + 16) * (Cs.map fun C => G.count C.dom u t).sum := by
  unfold RawS.fails
  rw [all_sum hR, ← sum_affine]
  refine List.sum_le_sum fun C hC' => ?_
  have h := hs C ((hC C).1 hC')
  generalize (serve C).val = z at h
  cases z with
  | usual z =>
    have h1 : z.box = C.dom := h.1
    simp only [h1]
    have : 2 * (φ * G.count C.dom u t) ≤ (4 * q * φ + 2 * φ + 16) * G.count C.dom u t := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  | high z =>
    have h1 : z.box = C.dom := h.1
    have h2 : z.layers.length ≤ q := h.2.1.2
    simp only [h1]
    have a1 : 4 * z.layers.length * (φ * G.count C.dom u t) ≤ 4 * q * (φ * G.count C.dom u t) := Nat.mul_le_mul_right _ (by omega)
    have a2 : (4 * q * φ + 2 * φ + 16) * G.count C.dom u t = 4 * q * (φ * G.count C.dom u t) + 2 * φ * G.count C.dom u t + 16 * G.count C.dom u t := by ring
    omega

theorem raws_allow (h : G.Good w) (hn : (Cs.map Term.name).Nodup) (hC : ∀ C, C ∈ Cs ↔ Lasting G u t C) (hs : ∀ C, Lasting G u t C → TermOk f lay κ φ q C (PC C) (G.count C.dom u t) (serve C).val)
    (hR : R.all.Perm (Cs.map fun C => (serve C).val)) :
    R.allow (fun z => duesOf G u t κ PC z.box) (fun h => duesOf G u t κ PC h.box) ≤ κ * (G.used PC u t u + (Cs.map fun C => G.count C.dom u t).sum + Cs.length) := by
  unfold RawS.allow
  rw [all_sum hR]
  have e : ∀ C ∈ Cs, (match (serve C).val with | .usual z => duesOf G u t κ PC z.box | .high h => duesOf G u t κ PC h.box) = κ * (PC C + G.count C.dom u t + 1) := fun C hC' => by
    have hl := (hC C).1 hC'
    have hb := termOk_box (hs C hl)
    generalize (serve C).val = z at hb
    cases z with
    | usual z => have h1 : z.box = C.dom := hb; simp only [h1, duesOf, onBox_eq h PC hl, dues]
    | high z => have h1 : z.box = C.dom := hb; simp only [h1, duesOf, onBox_eq h PC hl, dues]
  rw [List.map_congr_left e, List.sum_map_mul_left]
  refine Nat.mul_le_mul_left _ ?_
  have a1 : (Cs.map PC).sum ≤ G.used PC u t u := used_le PC (List.Nodup.of_map _ hn) fun C hC' => by obtain ⟨g, b1, -, b3, b4⟩ := (hC C).1 hC'; exact ⟨g, b1, b3, b4⟩
  have a2 : (Cs.map fun C => PC C + G.count C.dom u t + 1).sum = (Cs.map PC).sum + (Cs.map fun C => G.count C.dom u t).sum + Cs.length := by
    clear hn hC hs hR e a1
    induction Cs with
    | nil => simp
    | cons C Cs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  omega

variable [DecidableEq ι]

theorem lg_two_pow (n : ℕ) : n ≤ 2 ^ lg n := by
  unfold lg
  have := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 2)).le
  rw [Nat.succ_eq_add_one] at this
  omega

theorem both_forall {α : Type} {p₁ p₂ p₃ : α → Prop} : ∀ {L : List α} {a b c : List Bool}, List.Forall₂ (fun x s => s = true → p₁ x) L a → List.Forall₂ (fun x s => s = true → p₂ x) L b → List.Forall₂ (fun x s => s = true → p₃ x) L c →
    List.Forall₂ (fun x s => s = true → p₁ x ∧ p₂ x ∧ p₃ x) L (List.zipWith (fun a b => a && b) (List.zipWith (fun a b => a && b) a b) c) ∧
      (List.zipWith (fun a b => a && b) (List.zipWith (fun a b => a && b) a b) c).countP (fun s => !s) ≤ a.countP (fun s => !s) + b.countP (fun s => !s) + c.countP (fun s => !s)
  | [], _, _, _, .nil, .nil, .nil => ⟨.nil, by simp⟩
  | x :: L, _, _, _, .cons (b := a) h1 r1, .cons (b := b) h2 r2, .cons (b := c) h3 r3 => by
    obtain ⟨g1, g2⟩ := both_forall r1 r2 r3
    simp only [List.zipWith_cons_cons, List.countP_cons]
    refine ⟨.cons (fun h => ?_) g1, ?_⟩
    · simp only [Bool.and_eq_true] at h; exact ⟨h1 h.1.1, h2 h.1.2, h3 h.2⟩
    · cases a <;> cases b <;> cases c <;> simp <;> omega

theorem flags_le {X Y c z : ℕ} (hc : c ≤ X + Y) (hz : z = X + Y) (hX : X = Y * w) : (6 + (4 + φ) * w) * Y + (6 + (4 + φ) * w) * Y + (8 * c + (4 * q * φ + 2 * φ + 16) * X) ≤ 40 * (q + 1) * (φ + 1) * z := by
  subst hz
  have e1 : (6 + (4 + φ) * w) * Y = 6 * Y + 4 * X + φ * X := by rw [hX]; ring
  have e2 : (4 * q * φ + 2 * φ + 16) * X = 4 * (q * φ * X) + 2 * (φ * X) + 16 * X := by ring
  have e3 : 40 * (q + 1) * (φ + 1) * (X + Y) = 40 * (q * φ * X) + 40 * (φ * X) + 40 * (q * X) + 40 * X + 40 * ((q + 1) * (φ + 1) * Y) := by ring
  have e4 : Y ≤ (q + 1) * (φ + 1) * Y := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos φ))
  rw [e1, e2, e3]
  omega

theorem price_le {m l c X z uu ut lc A B T Z x al : ℕ} (hl : 1 ≤ l) (hc : c ≤ z) (hX : X ≤ z) (h1 : lc ≤ 102 * ((κ + 1) * l * (z + 1)))
    (h2 : A ≤ 9 * (m + 1) + 200 * ((κ + 1) * l) * (m + z + uu + ut + 1)) (h3 : B ≤ 9 * (m + 1) + 200 * ((κ + 1) * l) * (m + z + uu + ut + 1))
    (h4 : T ≤ rawκ q κ * (m + 1 + c) + 60 * c * (x + 1) + 20 * (q + 1) * al) (h5 : c * x ≤ c * l + (m + 1)) (h6 : al ≤ κ * (uu + X + c)) (h7 : Z ≤ 2 * (m + 1)) :
    lc + (A + (B + (T + Z))) ≤ 2000 * ((κ + 1) * l) * (q + 1) ^ 2 * (m + 1) + 2000 * ((κ + 1) * l) * (q + 1) ^ 2 * (z + uu + ut + 1) := by
  obtain ⟨U, hU⟩ : ∃ U, U = (κ + 1) * l := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = U * (q + 1) ^ 2 := ⟨_, rfl⟩
  have hκ : κ + 1 ≤ U := hU ▸ Nat.le_mul_of_pos_right _ hl
  have hlU : l ≤ U := hU ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos κ)
  have hq : q + 1 ≤ (q + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
  have hUs : U ≤ s := hs ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have hqs : (q + 1) * U ≤ s := by rw [hs, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hq
  have hr : rawκ q κ ≤ 164 * s := by
    have a1 : 4 * κ + 4 * q + 160 ≤ 164 * ((κ + 1) * (q + 1)) := by
      have : (κ + 1) * (q + 1) = κ * q + κ + q + 1 := by ring
      omega
    calc rawκ q κ ≤ (q + 1) * (164 * ((κ + 1) * (q + 1))) := Nat.mul_le_mul_left _ a1
      _ = 164 * ((κ + 1) * (q + 1) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hs ▸ Nat.mul_le_mul_right _ hκ)
  obtain ⟨E, hE⟩ : ∃ E, E = z + uu + ut + 1 := ⟨_, rfl⟩
  have b1 : U * (z + 1) ≤ s * E := Nat.mul_le_mul hUs (by omega)
  have b2 : 200 * U * (m + z + uu + ut + 1) ≤ 200 * (s * (m + 1)) + 200 * (s * E) := by
    calc _ = 200 * (U * (m + z + uu + ut + 1)) := by ring
      _ ≤ 200 * (s * (m + 1 + E)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hUs (by omega))
      _ = _ := by ring
  have b3 : rawκ q κ * (m + 1 + c) ≤ 164 * (s * (m + 1)) + 164 * (s * E) := by
    calc _ ≤ 164 * s * (m + 1 + E) := Nat.mul_le_mul hr (by omega)
      _ = _ := by ring
  have b4 : c * l ≤ s * E := by rw [Nat.mul_comm]; exact Nat.mul_le_mul (hlU.trans hUs) (by omega)
  have b5 : m + 1 ≤ s * (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have b6 : c ≤ s * E := (show c ≤ E by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have b7 : 20 * (q + 1) * al ≤ 60 * (s * E) := by
    calc _ ≤ 20 * (q + 1) * (κ * (uu + X + c)) := Nat.mul_le_mul_left _ h6
      _ = 20 * ((q + 1) * κ * (uu + X + c)) := by ring
      _ ≤ 20 * ((q + 1) * U * (3 * E)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
      _ ≤ 20 * (s * (3 * E)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hqs)
      _ = _ := by ring
  have b8 : 60 * c * (x + 1) = 60 * (c * x) + 60 * c := by ring
  have b9 : 2000 * ((κ + 1) * l) * (q + 1) ^ 2 * (m + 1) + 2000 * ((κ + 1) * l) * (q + 1) ^ 2 * (z + uu + ut + 1) = 2000 * (s * (m + 1)) + 2000 * (s * E) := by rw [hs, hE, hU]; ring
  rw [← hU] at h1 h2 h3
  rw [b9]
  rw [b8] at h4
  omega

theorem group_test_good : GroupTestGood ⟨2000, 1⟩ := by
  intro ι _ f k G w κ φ q n u t PC Q serve lay h hQ hut hB hserve hn hs L ok ord
  obtain ⟨Cs, ⟨n1, n2⟩, p1, p2, p3, p4⟩ := listedT_spec h hQ hut hs fun C hC => (hserve C hC).1
  have hT := fun C hC => (hserve C hC).2
  have g1 := raws_good h hut hB n1 n2 hT p1 p3
  have tl : (listedT Q serve G.y u t).val.terms = Cs.length := by
    have := p1.length_eq
    rw [List.length_map, RawS.all, List.length_append, List.length_map, List.length_map] at this
    exact this
  have hF := hB.dom
  obtain ⟨a1, a2, a3⟩ := quietT_spec h hQ hut hF hn hs false (fun x hx => (ok x hx).ends false) ord
  obtain ⟨b1, b2, b3⟩ := quietT_spec h hQ hut hF hn hs true (fun x hx => (ok x hx).ends true) ord
  let f' : ℕ → Factor := fun i => if i = k then (f k).less (G.lost u t) else f i
  have fk : f' k = (f k).less (G.lost u t) := if_pos rfl
  have z0 : ∀ z, (listedT Q serve G.y u t).val.Lists z → ∀ x j, z.Has x j → G.lost u t x j = 0 := fun z ⟨hh, hz, e⟩ x j hx => by
    obtain ⟨C, hC, hv⟩ := List.mem_map.1 (p1.mem_iff.1 ((mem_all.2 hh).1 hz))
    have hl := (n2 C).1 hC
    have ht := hv ▸ hT C hl
    have hb : hh.box = C.dom := ht.1
    subst e
    have hf := ht.2.1.1.full x j hx
    exact lasting_lost h hl ⟨hb ▸ hx, ((hF x j).1 hf).2.1⟩
  have ok' : ∀ x ∈ L, x.Ok f' (fun _ => NoteOk (listedT Q serve G.y u t).val (f' k) lay q) k := fun x hx => by
    have tr : ∀ d x' j con, NoteOk (listedT Q serve G.y u t).val (f k) lay q d x' j con → NoteOk (listedT Q serve G.y u t).val (f' k) lay q d x' j con := fun d x' j con ⟨h1, h2⟩ => by
      refine ⟨h1, fun hh hz hx' => ⟨fun l hl s hs' => ?_, (h2 hh hz hx').2⟩⟩
      have := (h2 hh hz hx').1 l hl s hs'
      rw [fk]
      simpa only [hits_agree (less_at (z0 _ ⟨hh, hz, rfl⟩ x' j hx') d)] using this
    exact ⟨fun d => by rw [fk]; exact (ok x hx).ends d, fun d => tr _ _ _ _ ((ok x hx).low d), fun d => tr _ _ _ _ ((ok x hx).high d)⟩
  obtain ⟨c1, c2, c3⟩ := rawT_at (f := f') (k := k) (by rw [fk]; exact g1) ok' ord
  set R := (listedT Q serve G.y u t).val with hR
  generalize hqa : quietT Q G.y u t false L = A at *
  generalize hqb : quietT Q G.y u t true L = B at *
  generalize hrt : rawT R L = T at *
  obtain ⟨d1, d2⟩ := zipT_spec (fun a b : Bool => a && b) A.val B.val
  obtain ⟨e1, e2⟩ := zipT_spec (fun a b : Bool => a && b) (zipT (fun a b : Bool => a && b) A.val B.val).val T.val
  have ev : (gapT Q serve G.y u t L).val = List.zipWith (fun a b => a && b) (List.zipWith (fun a b => a && b) A.val B.val) T.val := by
    rw [← d1, ← e1]; simp only [gapT, val_bind, hqa, hqb, ← hR, hrt]
  have ec : (gapT Q serve G.y u t L).cost = (listedT Q serve G.y u t).cost + (A.cost + (B.cost + (T.cost + ((zipT (fun a b : Bool => a && b) A.val B.val).cost + (zipT (fun a b : Bool => a && b) (zipT (fun a b : Bool => a && b) A.val B.val).val T.val).cost)))) := by
    simp only [gapT, cost_bind, val_bind, hqa, hqb, ← hR, hrt]
  obtain ⟨m1, m2⟩ := both_forall a1 b1 c1
  have cs := count_sum h n1 n2
  have rf := (raws_fails (φ := φ) n2 hT p1).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cs) _)
  have ra := raws_allow h n1 n2 hT p1
  have hsn : seen G w u t = (t - u) * G.levels * w + (t - u) * G.levels := by unfold seen; ring
  rw [ev, ec]
  refine ⟨?_, m2.trans ?_, ?_⟩
  · refine (List.forall₂_iff_get.2 ⟨m1.length_eq, fun i hi hi' ht => ?_⟩)
    have hx := ok _ (List.get_mem L ⟨i, hi⟩)
    obtain ⟨h1, h2, h3⟩ := (List.forall₂_iff_get.1 m1).2 i hi hi' ht
    rw [fk] at h3
    refine h3.add z0 hx.ends fun d => ?_
    cases d
    · exact h1
    · exact h2
  · refine (Nat.add_le_add (Nat.add_le_add a2 b2) (c2.trans rf)).trans ?_
    exact flags_le (by rw [← hsn]; exact p2) hsn rfl
  · have lA : A.val.length = L.length := a1.length_eq.symm
    have lZ : (zipT (fun a b : Bool => a && b) A.val B.val).val.length ≤ L.length := by rw [d1, List.length_zipWith, lA]; exact Nat.min_le_left _ _
    have ml := mul_log_le (k := R.terms) (b := L.length + 1) (g := lg n) (by rw [tl]; exact (p2.trans hs).trans (lg_two_pow n)) (Nat.succ_ne_zero _)
    rw [tl] at ml c3
    have u1 : (⟨1, 1⟩ : Price).unit n κ = (κ + 1) * lg n := by unfold Price.unit; ring
    have u2 : (⟨200, 1⟩ : Price).unit n κ = 200 * ((κ + 1) * lg n) := by unfold Price.unit; ring
    have u3 : (⟨2000, 1⟩ : Price).unit n κ = 2000 * ((κ + 1) * lg n) := by unfold Price.unit; ring
    rw [u1] at p4; rw [u2] at a3 b3; rw [u3]
    rw [lA] at d2
    exact price_le (lg_one_le n) p2 (cs.trans (by omega)) p4 a3 b3 c3 ml ra (by omega)

def groupTestGood : {P // GroupTestGood P} := ⟨_, group_test_good⟩

end RangeLIS.Curve
