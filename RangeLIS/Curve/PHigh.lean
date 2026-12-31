import RangeLIS.Curve.TQuota

/-!
# D4, the high step: from the table of D1 at level `i+1` to the high column at level `i`

**Paper:** `lem:high-step`, `sec:numbers`, `def:contract`.

A large high layer of a cell with `p > S²` records at its birth; the ratio of the text is `y = p / S²`, and every claim is multiplied out: "`P_C ≲ J_i y`" is `P_C · S² ≤ K J p`, "`A_C ≲ S y`" is `A_C · S ≤ K p`.  `J = J_i`, `J' = J_{i+1}`, `H = ⌈y⌉`.

| text | here |
|---|---|
| (25) "`P'_G ≲ F³ J_i z_G`", for the children at level `i+1`; "Empty large sums give zero" | `load`, `load_le`; **not assumed**: from the rule of D2 (`Ruled`) and the prices of the single terms |
| D2, "At most one new record arises at an incident event" | `records_le` |
| D3, "partition its slots at birth into consecutive ranges with at most `⌊S² max(1, y/A)/4⌋` initial points"; "Each sees at most the whole quota" | `Division` |
| (26), (27) | `division_max`, `division_sum` |
| (28) `r (1 + J_i + F) ≲ S` | in `Scale.pivots`, `Scale.incident` |
| (29) `max_G P'_G ≲ y` | `load_max` |
| (30) `A_high ≲ (1+S+r) H + r (1+J_i+F)(H + max P'_G) ≲ S y` | `high_save` |
| (31) `P_high ≲ (1+J_i+F²) H + F Σ_G P'_G ≲ J_i y` | `high_price` |
| D6, "`A_high / H` … is `≲ S`" | `high_rate`: the number `ρ` of `Inner` in `TQuota.lean` |

**The constant.**  If the single terms of the children have the constant `K`, then the high layer has `K' = α + β K`, where `α`, `β` are made of `κ`, `φ`, the prices of P3–P6 (`U`), and numbers of levels, terms and layers, which are all powers of the logarithm.  `K` is not multiplied by `S`, `J`, `F`, `r`, `y` or a number of groups.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High4

/-! ### (25): the allowance of one group -/

/-- `P'_G` at the date `s` without its logarithms: "an upper bound on the sum of `P_C` for the **large** terms at any one date".  All layers of a term are in `PC C`. -/
def load (G : History) (PC : Term → ℕ) (s : ℕ) : ℕ := (((G.V s).filter fun g => ¬ g.dom.Small).map fun g => (g.terms.map PC).sum).sum

variable {G : History} {w S Qs : ℕ} {rec : ℕ → Finset ℤ} {PC : Term → ℕ}

/-- **The table of D1 for the terms of one group**: a generation with `p` records at its birth has at most `w₁` terms, and each has the additive price `P_C ≤ K E y`, `y = p / S²`; `E = F³ J_{i+1}` serves the high layers and the low crossing. -/
structure Priced (G : History) (S : ℕ) (rec : ℕ → Finset ℤ) (PC : Term → ℕ) (w₁ K E : ℕ) : Prop where
  few : ∀ s, ∀ g ∈ G.V s, ¬ g.dom.Small → g.terms.length ≤ w₁
  price : ∀ s, ∀ g ∈ G.V s, ¬ g.dom.Small → ∀ C ∈ g.terms, PC C * S ^ 2 ≤ K * E * held (rec g.birth) g.dom

/-- **(25).**  "At any date the sum of ratios over active large crossings … is `≲ z_G`"; without a large record count there is nothing to pay. -/
theorem load_le (h : G.Good w) (hr : Ruled G S Qs rec) {w₁ K E : ℕ} (hP : Priced G S rec PC w₁ K E) (s : ℕ) :
    load G PC s * S ^ 2 ≤ w₁ * K * E * (G.levels * (rec s).card) ∧ ((rec s).card ≤ S ^ 2 → load G PC s = 0) := by
  classical
  have hb : ∀ g ∈ G.V s, g.birth ≤ s := fun g hg => h.birth_le hg
  have hu : ∀ g ∈ G.V s, held (rec g.birth) g.dom ≤ held (rec s) g.dom := fun g hg => (held_grow hr g.dom (hb g hg)).1
  constructor
  · have h1 : ∀ g ∈ G.V s, ¬ g.dom.Small → (g.terms.map PC).sum * S ^ 2 ≤ w₁ * K * E * held (rec s) g.dom := by
      intro g hg hl
      have h2 : ∀ L : List Term, (∀ C ∈ L, PC C * S ^ 2 ≤ K * E * held (rec g.birth) g.dom) → (L.map PC).sum * S ^ 2 ≤ L.length * (K * E * held (rec g.birth) g.dom) := by
        intro L; induction L with
        | nil => intro _; simp
        | cons C L ih =>
          intro hL
          have a1 := hL C List.mem_cons_self
          have a2 := ih fun C' h' => hL C' (List.mem_cons_of_mem _ h')
          rw [List.map_cons, List.sum_cons, List.length_cons, add_mul, add_mul, one_mul]; omega
      calc _ ≤ g.terms.length * (K * E * held (rec g.birth) g.dom) := h2 _ (hP.price s g hg hl)
        _ ≤ w₁ * (K * E * held (rec s) g.dom) := Nat.mul_le_mul (hP.few s g hg hl) (Nat.mul_le_mul_left _ (hu g hg))
        _ = _ := by ring
    have h3 : ∀ L : List Gen, (∀ g ∈ L, g ∈ G.V s) → (((L.filter fun g => ¬ g.dom.Small).map fun g => (g.terms.map PC).sum).sum) * S ^ 2 ≤ w₁ * K * E * ((L.map Gen.dom).map (held (rec s))).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons g L ih =>
        intro hL
        have a2 := ih fun g' h' => hL g' (List.mem_cons_of_mem _ h')
        rw [List.map_cons, List.map_cons, List.sum_cons, mul_add]
        by_cases hl : g.dom.Small
        · rw [List.filter_cons_of_neg (by simpa using hl)]; omega
        · have a1 := h1 g (hL g List.mem_cons_self) hl
          rw [List.filter_cons_of_pos (by simpa using hl), List.map_cons, List.sum_cons, add_mul]; omega
    refine (h3 _ fun g hg => hg).trans (Nat.mul_le_mul_left _ ?_)
    exact (held_sum_le (h.parts s) (rec s)).trans (Nat.mul_le_mul_left _ (held_le_card _ _))
  · intro hc
    have : (G.V s).filter (fun g => ¬ g.dom.Small) = [] := by
      rw [List.filter_eq_nil_iff]
      intro g hg hl
      have a1 := hr.large s g hg (of_decide_eq_true hl)
      have a2 := hu g hg
      have a3 := held_le_card (rec s) g.dom
      omega
    unfold load; rw [this]; rfl

/-- "At most one new record arises at an incident event." -/
theorem records_le (hr : Ruled G S Qs rec) (s : ℕ) : (rec s).card ≤ (rec 0).card + s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    have := (Finset.card_le_card (hr.add s)).trans (Finset.card_insert_le _ _)
    omega

/-! ### (26) and (27): the division of a cell -/

/-- **D3**, for the parameter `A = J`: the groups `G` of the two orientations and all depths, with `m G` records at the birth of the cell and `e G` events during its life. -/
structure Division {N : ℕ} (S J p c₀ : ℕ) (m e : Fin N → ℕ) : Prop where
  /-- "at most `⌊S² max(1, y/A)/4⌋` initial points apiece" -/
  start : ∀ G, 4 * J * m G ≤ max (J * S ^ 2) p
  /-- "Each sees at most the whole quota", `⌊S y⌋` -/
  seen : ∀ G, e G * S ≤ p
  /-- "Each initial point and event is counted a bounded number of times" -/
  mass : ∑ G, m G ≤ c₀ * p
  events : (∑ G, e G) * S ≤ c₀ * p

variable {N J p c₀ : ℕ} {m e : Fin N → ℕ}

/-- **(26)**: "a large child ratio is at most `y/A`, with no such child if `y ≤ A`". -/
theorem division_max (h : Division S J p c₀ m e) (hS : 1 ≤ S) (hJ : 4 * J ≤ S) (G : Fin N) : m G + e G ≤ S ^ 2 ∨ (m G + e G) * J ≤ p := by
  have h1 := h.start G
  have h2 := h.seen G
  have h3 : 4 * J * e G ≤ p := (by nlinarith : 4 * J * e G ≤ e G * S).trans h2
  by_cases hp : p ≤ J * S ^ 2
  · left
    rw [max_eq_left hp] at h1
    rcases Nat.eq_zero_or_pos J with rfl | hJ0
    · have hp0 : p = 0 := by simpa using hp
      have he : e G = 0 := by
        rcases Nat.eq_zero_or_pos (e G) with h | h
        · exact h
        · have := Nat.mul_pos h hS; omega
      have hm : m G ≤ c₀ * p := (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ G)).trans h.mass
      rw [hp0, Nat.mul_zero] at hm
      omega
    · have a : J * (4 * m G) ≤ J * S ^ 2 := by linarith [h1, (by ring : 4 * J * m G = J * (4 * m G))]
      have b : J * (4 * e G) ≤ J * S ^ 2 := by linarith [h3, (by ring : 4 * J * e G = J * (4 * e G))]
      have a' := Nat.le_of_mul_le_mul_left a hJ0
      have b' := Nat.le_of_mul_le_mul_left b hJ0
      omega
  · right
    rw [max_eq_right (not_le.1 hp).le] at h1
    nlinarith

/-- **(27)**. -/
theorem division_sum (h : Division S J p c₀ m e) (hS : 1 ≤ S) : ∑ G, (m G + e G) ≤ 2 * c₀ * p := by
  have h2 : ∑ G, e G ≤ c₀ * p := (Nat.le_mul_of_pos_right _ hS).trans h.events
  rw [Finset.sum_add_distrib]
  have h1 := h.mass
  nlinarith

/-! ### The step -/

/-- **(23a) and the other numbers of D4.**  `r`: pivots of the layer; `g`: whole groups; `I`: incidences of sources and groups. -/
structure Scale (S J J' F p r H g I c₀ c₁ : ℕ) : Prop where
  one : 1 ≤ F ∧ 1 ≤ J ∧ 1 ≤ J'
  /-- `F² ≪ J_d ≤ J_i`, `F⁴ J_{i+1} ≪ J_i`, `F J_0 ≪ S` -/
  gaps : F ^ 2 ≤ J ∧ F ^ 4 * J' ≤ J ∧ 4 * J ≤ S
  large : S ^ 2 < p
  /-- `H = ⌈y⌉` -/
  period : p ≤ H * S ^ 2 ∧ H * S ^ 2 < p + S ^ 2
  /-- `r ≲ S / J_i`, from (23) -/
  pivots : r * J ≤ c₁ * S
  /-- "`g = O(1 + J_i)`" -/
  groups : g ≤ c₀ * (1 + J)
  /-- (28) -/
  incident : I ≤ c₀ * (r * (1 + J + F))

/-- The children of the layer: histories at level `i+1`, each used until the date `e G`. -/
structure Children {N : ℕ} (S E w₁ K lev : ℕ) (Gr : Fin N → History) (rec : Fin N → ℕ → Finset ℤ) (PC : Fin N → Term → ℕ) : Prop where
  good : ∀ G, ∃ w, (Gr G).Good w
  ruled : ∀ G, ∃ Qs, Ruled (Gr G) S Qs (rec G)
  priced : ∀ G, Priced (Gr G) S (rec G) (PC G) w₁ K E
  levels : ∀ G, (Gr G).levels ≤ lev

variable {J' F r H g I c₁ w₁ K lev : ℕ} {Gr : Fin N → History} {recs : Fin N → ℕ → Finset ℤ} {PCs : Fin N → Term → ℕ}

/-- `H S² ≤ 2 p` and `(H+1) S² ≤ 3 p`. -/
theorem Scale.small_H (hs : Scale S J J' F p r H g I c₀ c₁) : H * S ^ 2 ≤ 2 * p ∧ (H + 1) * S ^ 2 ≤ 3 * p := by
  have h1 := hs.period.2
  have h2 := hs.large
  constructor
  · omega
  · rw [add_mul, one_mul]; omega

theorem Scale.small_r (hs : Scale S J J' F p r H g I c₀ c₁) : r ≤ c₁ * S := (Nat.le_mul_of_pos_right _ hs.one.2.1).trans hs.pivots

/-- (28), `≲ S`. -/
theorem Scale.small_I (hs : Scale S J J' F p r H g I c₀ c₁) : I ≤ 3 * c₀ * c₁ * S := by
  have h1 : 1 + J + F ≤ 3 * J := by
    have a := hs.one.2.1
    have b : F ≤ F ^ 2 := Nat.le_self_pow (by norm_num) _
    have c := hs.gaps.1
    omega
  calc I ≤ c₀ * (r * (1 + J + F)) := hs.incident
    _ ≤ c₀ * (r * (3 * J)) := by gcongr
    _ = 3 * c₀ * (r * J) := by ring
    _ ≤ 3 * c₀ * (c₁ * S) := Nat.mul_le_mul_left _ hs.pivots
    _ = _ := by ring

/-- **(29)**: at every date every child group has `P'_G ≲ y`. -/
theorem load_max (hs : Scale S J J' F p r H g I c₀ c₁) (hc : Children S (F ^ 3 * J') w₁ K lev Gr recs PCs) (hd : Division S J p c₀ (fun G => (recs G 0).card) e) (G : Fin N) {s : ℕ} (h : s ≤ e G) :
    load (Gr G) (PCs G) s * S ^ 2 ≤ w₁ * K * lev * p := by
  have := hd.start G
  obtain ⟨w, hw⟩ := hc.good G
  obtain ⟨Qs, hr⟩ := hc.ruled G
  obtain ⟨h1, h2⟩ := load_le hw hr (hc.priced G) s
  have h3 := (records_le hr s).trans (Nat.add_le_add_left h _)
  have hS : 1 ≤ S := by have := hs.gaps.2.2; have := hs.one.2.1; omega
  rcases division_max hd hS hs.gaps.2.2 G with h4 | h4
  · rw [h2 (h3.trans h4), zero_mul]; exact Nat.zero_le _
  · have h5 : F ^ 3 * J' ≤ J := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs.one.1 (by norm_num))).trans hs.gaps.2.1
    calc _ ≤ w₁ * K * (F ^ 3 * J') * ((Gr G).levels * (recs G s).card) := h1
      _ ≤ w₁ * K * J * (lev * ((recs G 0).card + e G)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) (Nat.mul_le_mul (hc.levels G) h3)
      _ = w₁ * K * lev * (((recs G 0).card + e G) * J) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h4

/-- The sum in (31), at any dates: `F Σ_G P'_G ≲ F⁴ J_{i+1} y ≤ J_i y`. -/
theorem load_sum (hs : Scale S J J' F p r H g I c₀ c₁) (hc : Children S (F ^ 3 * J') w₁ K lev Gr recs PCs) (hd : Division S J p c₀ (fun G => (recs G 0).card) e) {σ : Fin N → ℕ} (h : ∀ G, σ G ≤ e G) :
    F * (∑ G, load (Gr G) (PCs G) (σ G)) * S ^ 2 ≤ 2 * c₀ * w₁ * K * lev * (J * p) := by
  have hS : 1 ≤ S := by have := hs.gaps.2.2; have := hs.one.2.1; omega
  have h1 : ∀ G, load (Gr G) (PCs G) (σ G) * S ^ 2 ≤ w₁ * K * lev * (F ^ 3 * J') * ((recs G 0).card + e G) := by
    intro G
    obtain ⟨w, hw⟩ := hc.good G
    obtain ⟨Qs, hr⟩ := hc.ruled G
    calc _ ≤ w₁ * K * (F ^ 3 * J') * ((Gr G).levels * (recs G (σ G)).card) := (load_le hw hr (hc.priced G) (σ G)).1
      _ ≤ w₁ * K * (F ^ 3 * J') * (lev * ((recs G 0).card + e G)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (hc.levels G) ((records_le hr _).trans (Nat.add_le_add_left (h G) _)))
      _ = _ := by ring
  calc F * (∑ G, load (Gr G) (PCs G) (σ G)) * S ^ 2 = F * ∑ G, load (Gr G) (PCs G) (σ G) * S ^ 2 := by rw [mul_assoc, Finset.sum_mul]
    _ ≤ F * ∑ G, w₁ * K * lev * (F ^ 3 * J') * ((recs G 0).card + e G) := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun G _ => h1 G)
    _ = w₁ * K * lev * (F ^ 4 * J') * ∑ G, ((recs G 0).card + e G) := by rw [← Finset.mul_sum]; ring
    _ ≤ w₁ * K * lev * J * (2 * c₀ * p) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hs.gaps.2.1) (division_sum hd hS)
    _ = _ := by ring

/-- **(30): an adoption or a private capture of a high layer costs `≲ S y`.**
`A` is its price.  `hA`: the passages, one for each incidence `x` of a source and a group, at a date of that group, each for `U (X (H+1) + Kg P'_G)`, `X = (κ+1)(φ+1)`: this is `AdoptGood`; and the local work `U₁ (1+S+r) H` for installing indices, edge solvers and input references. -/
theorem high_save (hs : Scale S J J' F p r H g I c₀ c₁) (hc : Children S (F ^ 3 * J') w₁ K lev Gr recs PCs) (hd : Division S J p c₀ (fun G => (recs G 0).card) e)
    {U U₁ X Kg A : ℕ} {at_ : Fin I → Fin N} {σ : Fin I → ℕ} (hσ : ∀ x, σ x ≤ e (at_ x))
    (hA : A ≤ U * ∑ x, (X * (H + 1) + Kg * load (Gr (at_ x)) (PCs (at_ x)) (σ x)) + U₁ * ((1 + S + r) * H)) :
    A * S ≤ (12 * U * c₀ * c₁ * (X + Kg * w₁ * lev * K) + 2 * U₁ * (2 + c₁)) * p := by
  have hS : 1 ≤ S := by have := hs.gaps.2.2; have := hs.one.2.1; omega
  have hr := hs.small_r
  have hI := hs.small_I
  obtain ⟨hH, hH'⟩ := hs.small_H
  set B := w₁ * K * lev * p with hB
  have h1 : ∀ x, load (Gr (at_ x)) (PCs (at_ x)) (σ x) * S ^ 2 ≤ B := fun x => load_max hs hc hd (at_ x) (hσ x)
  have h2 : (∑ x, (X * (H + 1) + Kg * load (Gr (at_ x)) (PCs (at_ x)) (σ x))) * S ^ 2 ≤ I * (X * (3 * p) + Kg * B) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ (X * (3 * p) + Kg * B) fun x _ => ?_).trans (by simp)
    calc _ = X * ((H + 1) * S ^ 2) + Kg * (load (Gr (at_ x)) (PCs (at_ x)) (σ x) * S ^ 2) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hH') (Nat.mul_le_mul_left _ (h1 x))
  refine Nat.le_of_mul_le_mul_right ?_ hS
  calc A * S * S = A * S ^ 2 := by ring
    _ ≤ (U * ∑ x, (X * (H + 1) + Kg * load (Gr (at_ x)) (PCs (at_ x)) (σ x)) + U₁ * ((1 + S + r) * H)) * S ^ 2 := Nat.mul_le_mul_right _ hA
    _ = U * ((∑ x, (X * (H + 1) + Kg * load (Gr (at_ x)) (PCs (at_ x)) (σ x))) * S ^ 2) + U₁ * ((1 + S + r) * (H * S ^ 2)) := by ring
    _ ≤ U * (3 * c₀ * c₁ * S * (X * (3 * p) + Kg * B)) + U₁ * ((2 + c₁) * S * (2 * p)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_right _ hI))) (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by nlinarith) hH))
    _ = (9 * (U * c₀ * c₁ * X) + 3 * (U * c₀ * c₁ * (Kg * w₁ * lev * K)) + 2 * U₁ * (2 + c₁)) * p * S := by rw [hB]; ring
    _ ≤ (12 * (U * c₀ * c₁ * X) + 12 * (U * c₀ * c₁ * (Kg * w₁ * lev * K)) + 2 * U₁ * (2 + c₁)) * p * S := by gcongr <;> norm_num
    _ = _ := by ring

/-- **(31): the additive ordered price of a high layer is `≲ J_i y`.**
**The price `hP` is a hypothesis here.**  It is (17), of P5 and P6, for physical sources with `D = H`, where `P'_G` is `Kg` times the loads at the two tested dates.  `W` are the whole groups, the others lie within starting trees. -/
theorem high_price (hs : Scale S J J' F p r H g I c₀ c₁) (hc : Children S (F ^ 3 * J') w₁ K lev Gr recs PCs) (hd : Division S J p c₀ (fun G => (recs G 0).card) e)
    {U X Kg P : ℕ} {W : Finset (Fin N)} {σ τ : Fin N → ℕ} (hσ : ∀ G, σ G ≤ e G ∧ τ G ≤ e G)
    (hP : P ≤ U * (X * ((1 + g + F ^ 2) * (H + 1)) + ∑ G ∈ W, Kg * (load (Gr G) (PCs G) (σ G) + load (Gr G) (PCs G) (τ G)) +
      F * ∑ G ∈ Wᶜ, Kg * (load (Gr G) (PCs G) (σ G) + load (Gr G) (PCs G) (τ G)))) :
    P * S ^ 2 ≤ U * (8 * (1 + c₀) * X + 4 * c₀ * Kg * w₁ * lev * K) * (J * p) := by
  obtain ⟨hF, hJ, -⟩ := hs.one
  obtain ⟨-, hH'⟩ := hs.small_H
  set f : Fin N → ℕ := fun G => load (Gr G) (PCs G) (σ G) with hf
  set f' : Fin N → ℕ := fun G => load (Gr G) (PCs G) (τ G) with hf'
  have h1 : F * (∑ G, f G) * S ^ 2 ≤ 2 * c₀ * w₁ * K * lev * (J * p) := load_sum hs hc hd fun G => (hσ G).1
  have h2 : F * (∑ G, f' G) * S ^ 2 ≤ 2 * c₀ * w₁ * K * lev * (J * p) := load_sum hs hc hd fun G => (hσ G).2
  have h3 : ∑ G ∈ W, Kg * (f G + f' G) + F * ∑ G ∈ Wᶜ, Kg * (f G + f' G) ≤ Kg * (F * (∑ G, f G) + F * ∑ G, f' G) := by
    calc _ ≤ F * ∑ G ∈ W, Kg * (f G + f' G) + F * ∑ G ∈ Wᶜ, Kg * (f G + f' G) := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hF) _
      _ = F * ∑ G, Kg * (f G + f' G) := by rw [← Nat.mul_add, Finset.sum_add_sum_compl]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have h4 : 1 + g + F ^ 2 ≤ 2 * (1 + c₀) * J := by
    have a := hs.groups
    have b := hs.gaps.1
    nlinarith
  calc P * S ^ 2 ≤ U * (X * ((1 + g + F ^ 2) * (H + 1)) + Kg * (F * (∑ G, f G) + F * ∑ G, f' G)) * S ^ 2 := by
        refine Nat.mul_le_mul_right _ (hP.trans (Nat.mul_le_mul_left _ ?_))
        rw [add_assoc]; exact Nat.add_le_add_left h3 _
    _ = U * (X * ((1 + g + F ^ 2) * ((H + 1) * S ^ 2)) + Kg * (F * (∑ G, f G) * S ^ 2 + F * (∑ G, f' G) * S ^ 2)) := by ring
    _ ≤ U * (X * (2 * (1 + c₀) * J * (3 * p)) + Kg * (2 * c₀ * w₁ * K * lev * (J * p) + 2 * c₀ * w₁ * K * lev * (J * p))) := by gcongr
    _ = U * (6 * ((1 + c₀) * X) + 4 * c₀ * Kg * w₁ * lev * K) * (J * p) := by ring
    _ ≤ U * (8 * ((1 + c₀) * X) + 4 * c₀ * Kg * w₁ * lev * K) * (J * p) := by gcongr; norm_num
    _ = _ := by ring

/-- D6: "the completed period pays": the price of an adoption is at most `K' S` for each of its `H` events. -/
theorem high_rate (hs : Scale S J J' F p r H g I c₀ c₁) {A K' : ℕ} (hA : A * S ≤ K' * p) : A ≤ K' * S * H := by
  have hS : 1 ≤ S := by have := hs.gaps.2.2; have := hs.one.2.1; omega
  refine Nat.le_of_mul_le_mul_right ?_ hS
  calc A * S ≤ K' * p := hA
    _ ≤ K' * (H * S ^ 2) := Nat.mul_le_mul_left _ hs.period.1
    _ = _ := by ring

end RangeLIS.Curve.High4
