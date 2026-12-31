import RangeLIS.Curve.TKitCell

/-!
# T5 for a group of the induction: its services from the logs and the terms, `kit_services`

**Paper:** `lem:dates`.

`kitServices`: "backwards from that retirement" is the solver at the closing date (`stay … true`) with the screens of the legs from there to the date; "forward from birth" the one at the birth.  An ordinary term and the low crossing use their screen between two dates.
T5 counts on the clock of the group, the terms use the dates of the file: `LogKit.date` translates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)

/-- The layers of a high cell from the end `side` of its life, numbered from `γ`. -/
def TermKit.endsT (T : TermKit) (C : Term) (side : Bool) (v s : ℕ) : ℕ → List StandLayer → Steps (List EndLayer)
  | _, [] => do tick; return []
  | γ, l :: E => do
    tick
    let R ← T.endsT C side v s (γ + 1) E
    return T.endOf C side v s (l, γ) :: R

theorem endsT_spec (T : TermKit) (C : Term) (side : Bool) (v s : ℕ) : ∀ (E : List StandLayer) (γ : ℕ), (T.endsT C side v s γ E).val = (E.zipIdx γ).map (T.endOf C side v s) ∧ (T.endsT C side v s γ E).cost = E.length + 1
  | [], γ => ⟨rfl, rfl⟩
  | l :: E, γ => by
    obtain ⟨a, b⟩ := endsT_spec T C side v s E (γ + 1)
    refine ⟨by simp only [TermKit.endsT, val_bind, val_pure, a, List.zipIdx_cons, List.map_cons], ?_⟩
    simp only [TermKit.endsT, cost_bind, cost_tick, cost_pure, b, List.length_cons]; omega

/-- T3: the raw screen of the high cell `C` from the end `side` of its life, at the date `v`, to the date `s`.  Without a box no layer is looked at. -/
def TermKit.sideT (T : TermKit) (C : Term) (side : Bool) (v s : ℕ) (L : List Box) : Steps (List (Option ℤ)) :=
  match L with
  | [] => do tick; return []
  | b :: L => do
    let E ← T.endsT C side v s 0 (T.stand C)
    RangeLIS.Curve.cellT E (b :: L)

/-- **What T5 asks of a group.** -/
def kitServices (L : LogKit) (T : TermKit) : Services where
  path := L.path
  stop := L.stop
  hit := L.hit
  index := L.index
  back g C s BS := do
    let o ← L.stop g L.now
    let v ← L.date (o.getD 0)
    let s' ← L.date s
    if T.high C then T.sideT C true v s' BS else (T.across C s' v).neg.test BS
  fwd g C s BS := do
    let b ← L.date g.birth
    let s' ← L.date (min s L.now)
    if T.high C then T.sideT C false b s' BS else (T.across C b s').test BS

/-! ### The stopped history -/

section stop
variable {G : History} {w N : ℕ}

theorem stop_mem {s : ℕ} {g : Gen} (h : g ∈ (G.stop N).V s) : min s N ≤ N ∧ g ∈ G.V (min s N) := ⟨min_le_right _ _, h⟩

theorem stop_ends (hG : G.Good w) {g : Gen} {v : ℕ} (h : (G.stop N).Ends g v) : v ≤ N ∧ G.Ends g v ∧ g ∉ G.V N ∧ G.last g N = v := by
  obtain ⟨s, rfl, h1, h2⟩ := h
  have hs : s + 1 ≤ N := by
    by_contra c
    have e1 : min s N = N := min_eq_right (by omega)
    have e2 : min (s + 1) N = N := min_eq_right (by omega)
    have h1' : g ∈ G.V (min s N) := h1
    have h2' : g ∉ G.V (min (s + 1) N) := h2
    rw [e1] at h1'; rw [e2] at h2'; exact h2' h1'
  have h1' : g ∈ G.V (min s N) := h1
  have h2' : g ∉ G.V (min (s + 1) N) := h2
  rw [min_eq_left (by omega)] at h1'; rw [min_eq_left hs] at h2'
  have he : G.Ends g (s + 1) := ⟨s, rfl, h1', h2'⟩
  exact ⟨hs, he, hG.ends_out he hs, hG.last_ends he hs⟩

theorem stop_count (b : Box) {s v : ℕ} (hv : v ≤ N) : (G.stop N).count b s v = G.count b s v := by
  unfold History.count
  refine List.countP_congr fun i hi => ?_
  rw [List.mem_range'_1] at hi
  have : (G.stop N).y i = G.y i := if_pos (by omega)
  rw [this]

theorem stop_score {s : ℕ} (hs : s ≤ N) : (G.stop N).T s = G.T s := by show G.T (min s N) = _; rw [min_eq_left hs]

end stop

/-- A term lies in the labels of the group. -/
theorem term_range {G : History} {w s : ℕ} (hG : G.Good w) {g : Gen} (hg : g ∈ G.V s) {C : Term} (hC : C ∈ g.terms) : C.dom.Proper ∧ G.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ G.e := by
  have p := (hG.cut s g hg).proper C hC
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := p
  have a := (hG.cut s g hg).sub C hC C.dom.r₁ C.dom.c₁ ⟨⟨⟨le_rfl, p1⟩, le_rfl, p2⟩, p3⟩
  have b := (hG.cut s g hg).sub C hC C.dom.r₂ C.dom.c₂ ⟨⟨⟨p1, le_rfl⟩, p2, le_rfl⟩, p4⟩
  exact ⟨⟨⟨p1, p2⟩, p3, p4⟩, (hG.range hg a.1).1, (hG.range hg b.1).2⟩

/-- A screen of an ordinary term in the form of S4 gives the tests of T5. -/
theorem flat_tests {Q : Screen} {R : Box} {D : Mat} {n κ φ κ' p k : ℕ} (h : Q.Good (boxS R) (onF (fun x j => x ≤ j) D) κ (φ * k) (κ' * (p + k))) {κ₂ : ℕ} (h1 : κ ≤ κ₂) (h2 : κ' ≤ κ₂) :
    ∀ L : List Box, L.length ≤ n → Ordered L → (∀ b ∈ L, b.Proper ∧ b.Within R) → List.Forall₂ (Sure D) L (Q.test L).val ∧ (Q.test L).val.countP Option.isNone ≤ φ * k ∧ (Q.test L).cost ≤ κ₂ * (L.length + 1 + p + k) := by
  intro L _ ho hL
  obtain ⟨a1, a2, a3⟩ := h.test L (fun b hb => by
    obtain ⟨p1, p2⟩ := hL b hb
    refine ⟨p1.1, fun x j hx => feas_full.2 ?_⟩
    unfold Box.Within at p2; unfold Box.Has at hx; omega) ho
  refine ⟨a1.imp fun b o hb c hc x j hx hj => ?_, a2, a3.trans ?_⟩
  · have := hb c hc x j hx
    rwa [onF, if_pos hj] at this
  · have e : κ₂ * (L.length + 1 + p + k) = κ₂ * (L.length + 1) + κ₂ * (p + k) := by ring
    rw [e]; exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)

variable {B : ℕ} {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {D : ℕ} {g : Gen} {C : Term} {P₁ : Price}

theorem sum_same {α : Type} (c : ℕ) (f : α → ℕ) : ∀ L : List α, (∀ a ∈ L, f a = c) → (L.map f).sum = L.length * c
  | [], _ => by simp
  | a :: L, h => by
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self, sum_same c f L fun b hb => h b (List.mem_cons_of_mem _ hb), List.length_cons]; ring

/-- One reading of T5 for the terms: with the price `P₁` of (10), for lists of at most `n` boxes. -/
def sideK (P₁ : Price) (nW n K : ℕ) : ℕ := 2800 * ((P₁.unit nW K + K + 1 + 1) * lg n * lg n) * (K + 1 + K * (K + 2 + P₁.unit nW K)) + 6 * K + 8

/-- Flags for one event. -/
def sideF (K : ℕ) : ℕ := 4 * (K * (K + 2)) + 2 + K

/-- **T3 for a high cell of the induction**: the screen of the raw change from an end of the life to the date `s`. -/
theorem HighTerm.side_tests (h₁ : AcrossGood P₁) (hW : W.Ok B) (hI : I.Ok W) (h : HighTerm N K W I M Y T D g C) (side : Bool) (hside : side = true → g ∉ M.G.V (I.loc W D)) (hlife : I.date W g.birth ≤ I.until_ W M.G g D) {s n : ℕ}
    (hs : I.Serving W M.G g D s) (hn : W.n ≤ n) : let v := I.endAt W M.G g D side; let k := evs (I.seen W C.dom) (min v s) (max v s)
    ∀ L : List Box, L.length ≤ n → Ordered L → (∀ b ∈ L, b.Proper ∧ b.Within C.dom) →
      List.Forall₂ (Sure fun x j => I.score W s x j - I.score W v x j) L (T.sideT C side v s L).val ∧ (T.sideT C side v s L).val.countP Option.isNone ≤ sideF K * k ∧ (T.sideT C side v s L).cost + 5 * K + 6 ≤ sideK P₁ W.n n K * (L.length + 1 + M.PC C + k) := by
  intro v k L hL ho hb
  rcases L with _ | ⟨b₀, L₀⟩
  · refine ⟨.nil, Nat.zero_le _, ?_⟩
    have : 6 * K + 8 ≤ sideK P₁ W.n n K * (([] : List Box).length + 1 + M.PC C + k) := (by unfold sideK; omega : 6 * K + 8 ≤ sideK P₁ W.n n K).trans (Nat.le_mul_of_pos_right _ (by omega))
    have e : (T.sideT C side v s []).cost = 1 := rfl
    omega
  generalize hL₀ : b₀ :: L₀ = L at *
  have hc := h.cell h₁ hW hI side hside hlife hs hn
  have hk : evs (I.seen W C.dom) (min (I.endAt W M.G g D side) s) (max (I.endAt W M.G g D side) s) = k := rfl
  have hv : I.endAt W M.G g D side = v := rfl
  dsimp only at hc
  rw [hk, hv] at hc
  have hin : ∀ b ∈ L, b.In (full C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂) := fun b hb' => by
    obtain ⟨p1, p2⟩ := hb b hb'
    refine ⟨p1.1, fun x j hx => feas_full.2 ?_⟩
    unfold Box.Within at p2; unfold Box.Has at hx; omega
  obtain ⟨a1, a2, a3⟩ := cell_good hc hin ho hL
  have fst : ((T.stand C).zipIdx.map (legOf Y T C side v s ((K + 2) * k) (P₁.unit W.n K * (M.PC C + 1 + k)))).map Prod.fst = (T.stand C).zipIdx.map (T.endOf C side v s) := by rw [List.map_map]; rfl
  rw [fst] at a1 a2 a3
  have len : (T.stand C).length ≤ K := h.few.1.1 ▸ h.few.1.2
  have reds : redsOf ((T.stand C).zipIdx.map (legOf Y T C side v s ((K + 2) * k) (P₁.unit W.n K * (M.PC C + 1 + k)))) = (T.stand C).length * ((K + 2) * k) := by
    unfold redsOf; rw [List.map_map]; exact (sum_same ((K + 2) * k) _ _ fun _ _ => rfl).trans (by rw [List.length_zipIdx])
  have lds : loads ((T.stand C).zipIdx.map (legOf Y T C side v s ((K + 2) * k) (P₁.unit W.n K * (M.PC C + 1 + k)))) = (T.stand C).length * ((K + 2) * k + P₁.unit W.n K * (M.PC C + 1 + k)) := by
    unfold loads; rw [List.map_map]; exact (sum_same ((K + 2) * k + P₁.unit W.n K * (M.PC C + 1 + k)) _ _ fun _ _ => rfl).trans (by rw [List.length_zipIdx])
  rw [reds] at a2; rw [lds, List.length_map, List.length_zipIdx] at a3
  have ev : (T.sideT C side v s L).val = (RangeLIS.Curve.cellT ((T.stand C).zipIdx.map (T.endOf C side v s)) L).val := by subst hL₀; simp only [TermKit.sideT, val_bind, (endsT_spec T C side v s (T.stand C) 0).1]
  have ec : (T.sideT C side v s L).cost = (T.stand C).length + 1 + (RangeLIS.Curve.cellT ((T.stand C).zipIdx.map (T.endOf C side v s)) L).cost := by subst hL₀; simp only [TermKit.sideT, cost_bind, (endsT_spec T C side v s (T.stand C) 0).1, (endsT_spec T C side v s (T.stand C) 0).2]
  rw [ev, ec]
  refine ⟨a1.imp fun b o hb c hc x j hx _ => hb c hc x j hx, a2.trans ?_, ?_⟩
  · have : (T.stand C).length * ((K + 2) * k) ≤ K * (K + 2) * k := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ len
    have e : sideF K * k = 4 * (K * (K + 2) * k) + 2 * k + K * k := by unfold sideF; ring
    omega
  · set u := P₁.unit W.n K
    set V := (u + K + 1 + 1) * lg n * lg n
    set q := L.length + 1 + M.PC C + k with hq
    have b1 : (L.length + 1) * ((T.stand C).length + 1) ≤ (K + 1) * q := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul (by omega) (by omega)
    have b2 : (T.stand C).length * ((K + 2) * k + u * (M.PC C + 1 + k)) ≤ K * (K + 2 + u) * q := by
      rw [mul_assoc]
      refine Nat.mul_le_mul len ?_
      rw [show (K + 2 + u) * q = (K + 2) * q + u * q by ring]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    have b3 : 2800 * (V * ((L.length + 1) * ((T.stand C).length + 1) + (T.stand C).length * ((K + 2) * k + u * (M.PC C + 1 + k)))) ≤ 2800 * V * (K + 1 + K * (K + 2 + u)) * q := by
      calc _ ≤ 2800 * (V * ((K + 1) * q + K * (K + 2 + u) * q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add b1 b2))
        _ = _ := by ring
    have b4 : sideK P₁ W.n n K * q = 2800 * V * (K + 1 + K * (K + 2 + u)) * q + (6 * K + 8) * q := by unfold sideK; ring
    have b5 : 6 * K + 8 ≤ (6 * K + 8) * q := Nat.le_mul_of_pos_right _ (by omega)
    rw [b4]
    omega

end RangeLIS.Curve.Ind
