import RangeLIS.Short.LeafWorld
import RangeLIS.Curve.BHighGood

/-!
# Leaf units, part 8: an event on a high term

**Paper (short proof):** `lem:small`, `lem:signed` ("the intervals of an event for each pivot").

`step_top`: after an event on the span the last version of the log is this event, for each layer.  `LaysAre`: the accumulators of all layers are right.  **`lays_push`**, **`lays_close`**: one event, and `finish`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeOuter (Price)
open RangeLIS.BelowHalf (Term)
open RangeLIS.BelowHalf.Piece (Keep)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PR : Price} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}

/-- **The last version is the last event.** -/
theorem step_top {Z : ℕ → List Point} {act : ℕ → Act} {c : High σl} {cur k κ : ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} (h : HighIs K V q c Z act s₀ (cur + 1) k κ date ver) (h0 : s₀ ≤ cur) {a : Bool × Point} (ha : act cur = some a)
    (hs : c.t.Sees a.2.2) : ∃ U, c.log.top.val = some U ∧ c.log.top.cost ≤ (Log.price₂.1).unit q.n 0 ∧ List.Forall₂ (fun l v => StepIs q c.t l (Z cur) (Z (cur + 1)) a.1 a.2 v κ) c.lays U := by
  obtain ⟨-, -, ⟨p2, p3⟩, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 c.log date ver h.track.is
  have e1 : Curve.evs (evT c.t act) s₀ (cur + 1) = Curve.evs (evT c.t act) s₀ cur + 1 := by rw [evs_succ _ h0, evT_eq_one.2 ⟨a, ha, hs⟩]
  have sz := h.track.size
  obtain ⟨cur', a', m⟩ := h.move (c.log.size - 1) (by omega)
  rw [show c.log.size - 1 + 1 = c.log.size by omega] at m
  have d1 := h.track.past c.log.size le_rfl
  have d2 := m.date
  have : cur' = cur := by
    by_contra n
    have := (h.track.when c.log.size le_rfl cur h0 (Nat.le_succ _)).1 (by omega)
    omega
  subst this
  have ea := m.act.1
  rw [ha] at ea
  cases ea
  exact ⟨_, p2, p3, m.step⟩

/-! ### The lists of an event -/

theorem told_length {r : ℕ} {U : List Shift} {m : ℤ → ℤ → Prop} (h : Little.Told r U m) : U.length ≤ r := by
  have n : (U.map Prod.fst).Nodup := List.pairwise_map.2 (h.sorted.imp fun a => ne_of_lt a)
  have s : (U.map Prod.fst).toFinset ⊆ Finset.Ico 0 (r : ℤ) := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact Finset.mem_Ico.2 (h.inside p hp)
  have e := Finset.card_le_card s
  rw [List.toFinset_card_of_nodup n, List.length_map, Int.card_Ico] at e
  omega

theorem cutsA_sum (U : List Shift) (x p : ℤ) : rectSum (legCutsA U).val x p = nameLine U (p - 1) x := by
  simp only [legCutsA, val_mapL, rectSum, nameLine, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp]
  exact if_congr (by omega) rfl rfl

theorem cutsC_sum (U : List Shift) (p j : ℤ) : rectSum (legCutsC U).val p j = nameLine U (p - 1) j := by
  simp only [legCutsC, val_mapL, rectSum, nameLine, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp]
  exact if_congr (by omega) rfl rfl

/-! ### All layers -/

/-- The accumulators of the layers `B`, between the dates `u` and `D`. -/
def LaysAre (W : Truth) (I : Place) (t : Term) (u D k κ N : ℕ) (B : List Lay) (G : List (Acc × Acc)) : Prop :=
  List.Forall₂ (fun l a => a.1.Is t.l t.h 1 l.ps.size (flAt W I l.ps u) (flAt W I l.ps D) k κ N ∧ a.2.Is 1 l.ps.size t.v t.w (slAt W I l.ps u) (slAt W I l.ps D) k κ N) B G

/-- What is fixed for a layer. -/
structure LayOk (I : Place) (q : Site) (t : Term) (N : ℕ) (l : Lay) : Prop where
  piv : Pivots I t l.ps
  pos : 1 ≤ l.ps.size
  few : l.ps.size ≤ N ∧ l.ps.size ≤ q.n

theorem LayOk.boxes {t : Term} {N : ℕ} {l : Lay} (h : LayOk I q t N l) (hb : Box4 q.n t.l t.h t.v t.w) : Box4 q.n t.l t.h 1 l.ps.size ∧ Box4 q.n 1 l.ps.size t.v t.w := by
  have := h.pos; have := h.few.2
  exact ⟨⟨hb.rows, by omega, by omega⟩, ⟨by omega, by omega⟩, hb.cols⟩

theorem lays_push (S : Sit b W I q s₀ now) (hR : RectGood PR) {t : Term} (ht : q.spot.Takes t) (hl : q.d ≤ t.l ∧ t.w ≤ q.e) {cur : ℕ} {v : Ev} (ho : I.own W cur (cur + 1) = [v]) (hs : t.Sees v.c.2) {u k κ κ' N : ℕ}
    (hκ : PR.unit (q.n + N) 0 ≤ κ') : ∀ (B : List Lay) (U : List (LayVer σl)) (G : List (Acc × Acc)), (∀ l ∈ B, LayOk I q t N l) → List.Forall₂ (fun l w => StepIs q t l (listOf W I cur) (listOf W I (cur + 1)) v.ins v.c w κ) B U →
      LaysAre W I t u cur k κ' N B G → LaysAre W I t u (cur + 1) (k + 1) κ' N B (laysPushT t B U G).val ∧ (laysPushT t B U G).cost ≤ B.length * (2 * (N + 1) + 2 * ((κ' + 1) * (N + 1)) + 1) + 1
  | _, _, _, _, .nil, .nil => ⟨.nil, by simp [laysPushT]⟩
  | l :: B, w :: U, a :: G, hB, .cons s1 s2, .cons g1 g2 => by
    obtain ⟨r1, r2⟩ := lays_push S hR ht hl ho hs hκ B U G (fun l hl => hB l (List.mem_cons_of_mem _ hl)) s2 g2
    have L := hB l List.mem_cons_self
    obtain ⟨b1, b2⟩ := L.boxes (box_of ht)
    have hl' : I.d ≤ t.l ∧ t.w ≤ I.e := by rw [← S.site.labels.1, ← S.site.labels.2]; exact hl
    have la : l.last = (l.ps.size : ℤ) - 1 := rfl
    have mA := (first_near (l := t.l) (w := t.w) (x₀ := t.l) (x₁ := t.h) S.hW S.slab (Nat.le_succ cur) hl'.1 hl'.2 L.piv.marks le_rfl fun p h1 h2 => (L.piv.inside p h1 h2).2).masks
    have mC := (second_near (l := t.l) (w := t.w) (z₀ := t.v) (z₁ := t.w) S.hW S.slab (Nat.le_succ cur) hl'.1 hl'.2 L.piv.marks le_rfl fun p h1 h2 => (L.piv.inside p h1 h2).1.le).masks
    rw [seen_one ho, if_pos (show t.l < v.c.2 ∧ v.c.2 ≤ t.w from hs)] at mA mC
    have lA : (legCutsA w.VA).val.length ≤ N := by simp only [legCutsA, val_mapL, List.length_map]; exact (told_length s1.one).trans L.few.1
    have lC : (legCutsC w.VC).val.length ≤ N := by simp only [legCutsC, val_mapL, List.length_map]; exact (told_length s1.two).trans L.few.1
    have cA : (legCutsA w.VA).cost ≤ N + 1 := by simp only [legCutsA, cost_mapL]; have := (told_length s1.one).trans L.few.1; omega
    have cC : (legCutsC w.VC).cost ≤ N + 1 := by simp only [legCutsC, cost_mapL]; have := (told_length s1.two).trans L.few.1; omega
    have nA : Nice (legCutsA w.VA).val := fun x hx => by
      simp only [legCutsA, val_mapL] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨(s1.signs y (List.mem_append_left _ hy)).1, le_rfl⟩
    have nC : Nice (legCutsC w.VC).val := fun x hx => by
      simp only [legCutsC, val_mapL] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨le_rfl, (s1.signs y (List.mem_append_right _ hy)).1⟩
    obtain ⟨x1, x2⟩ := push_is hR b1 g1.1 nA lA hκ (C := flAt W I l.ps (cur + 1)) (fun x p f => by
      have f' := feas_full.1 f
      rw [cutsA_sum, fl_lay S L.piv _ f'.1.1 f'.2.1 f'.2.2, fl_lay S L.piv _ f'.1.1 f'.2.1 f'.2.2, s1.sums.1 x (p - 1) (feas_full.2 ⟨f'.1, by omega, by omega⟩)]; ring) mA
    obtain ⟨y1, y2⟩ := push_is hR b2 g1.2 nC lC hκ (C := slAt W I l.ps (cur + 1)) (fun p z f => by
      have f' := feas_full.1 f
      rw [cutsC_sum, sl_lay S L.piv _ f'.2.2 f'.1.1 f'.1.2, sl_lay S L.piv _ f'.2.2 f'.1.1 f'.1.2, s1.sums.2 (p - 1) z (feas_full.2 ⟨⟨by omega, by omega⟩, f'.2⟩)]; ring) mC
    simp only [laysPushT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨.cons ⟨x1, y1⟩ r1, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- All layers are finished: every accumulator with an event has its exact test. -/
def Closed (B : List Lay) (t : Term) (W : Truth) (I : Place) (u D κ : ℕ) (G : List (Acc × Acc)) : Prop :=
  List.Forall₂ (fun l a => (∃ T, a.1.flat = some T ∧ Exact T (full t.l t.h 1 l.ps.size) (fun i z => flAt W I l.ps D i z - flAt W I l.ps u i z) κ) ∧
    ∃ T, a.2.flat = some T ∧ Exact T (full 1 l.ps.size t.v t.w) (fun i z => slAt W I l.ps D i z - slAt W I l.ps u i z) κ) B G

theorem lays_close (hR : RectGood PR) {t : Term} (ht : q.spot.Takes t) {u D k κ' N : ℕ} (hκ : PR.unit (q.n + k * N) 0 ≤ κ') : ∀ (B : List Lay) (G : List (Acc × Acc)), (∀ l ∈ B, LayOk I q t N l) →
    LaysAre W I t u D k κ' N B G → LaysAre W I t u D k κ' N B (laysCloseT t B G).val ∧ Closed B t W I u D κ' (laysCloseT t B G).val ∧ (laysCloseT t B G).cost ≤ B.length * (2 * (κ' * (k * N + 1)) + 1) + 1
  | _, _, _, .nil => ⟨.nil, .nil, by simp [laysCloseT]⟩
  | l :: B, a :: G, hB, .cons g1 g2 => by
    obtain ⟨r1, r2, r3⟩ := lays_close hR ht hκ B G (fun l hl => hB l (List.mem_cons_of_mem _ hl)) g2
    have L := hB l List.mem_cons_self
    obtain ⟨b1, b2⟩ := L.boxes (box_of ht)
    obtain ⟨x1, x2, x3⟩ := close_is hR b1 g1.1 hκ
    obtain ⟨y1, y2, y3⟩ := close_is hR b2 g1.2 hκ
    simp only [laysCloseT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨.cons ⟨x1, y1⟩ r1, .cons ⟨x2, y2⟩ r2, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

end RangeLIS.Short.Leaf
