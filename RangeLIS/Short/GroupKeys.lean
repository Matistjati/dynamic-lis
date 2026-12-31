import RangeLIS.Short.GroupSum
import RangeLIS.Short.GroupRep

/-!
# Short proof: lem:group-points, lists of the terms and lists of the pairs

* `key_eq`: the numbers of the lower corners are different for different terms.
* `same_len`: a list of one term has at most one member for each pair.
* `items_before`: the list of all pairs is ordered in each term.
* `depth_ok`: the depth `depthOf` is enough.
* `rows_back`: from the answers of the terms to the answers of the pairs.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L lt_L six_le)
open RangeLIS.Short.Pass

theorem pair_inj {s a b a' b' : ℤ} (h1 : 0 ≤ b) (h2 : b < s) (h3 : 0 ≤ b') (h4 : b' < s) (e : a * s + b = a' * s + b') : a = a' ∧ b = b' := by
  have : a = a' := by
    rcases lt_trichotomy a a' with c | c | c
    · nlinarith
    · exact c
    · nlinarith
  subst this; exact ⟨rfl, by omega⟩

theorem same_len {key : Item → ℕ} : ∀ {I : List (List Item)}, (∀ l ∈ I, l.Pairwise fun x y => key x ≠ key y) → ∀ {Q : List Item} {k : ℕ}, Q.Sublist I.flatten → (∀ x ∈ Q, key x = k) → Q.length ≤ I.length := by
  intro I h Q k hs hk
  have one : ∀ l ∈ I, l.countP (fun x => decide (key x = k)) ≤ 1 := fun l hl => by
    rw [List.countP_eq_length_filter]
    by_contra c
    have p := (h l hl).filter fun x => decide (key x = k)
    obtain ⟨x, y, T, e⟩ : ∃ x y T, l.filter (fun x => decide (key x = k)) = x :: y :: T := by
      match hh : l.filter (fun x => decide (key x = k)) with
      | [] => rw [hh] at c; simp at c
      | [x] => rw [hh] at c; simp at c
      | x :: y :: T => exact ⟨x, y, T, rfl⟩
    rw [e] at p
    have mx : x ∈ l.filter (fun x => decide (key x = k)) := by rw [e]; simp
    have my : y ∈ l.filter (fun x => decide (key x = k)) := by rw [e]; simp
    have ex := of_decide_eq_true (List.mem_filter.1 mx).2
    have ey := of_decide_eq_true (List.mem_filter.1 my).2
    exact (List.pairwise_cons.1 p).1 y List.mem_cons_self (ex.trans ey.symm)
  have a : Q.length = Q.countP fun x => decide (key x = k) := (List.countP_eq_length.2 fun x hx => decide_eq_true (hk x hx)).symm
  rw [a]
  refine (hs.countP_le (p := fun x => decide (key x = k))).trans ?_
  rw [List.countP_flatten]
  calc _ ≤ (I.map fun _ => 1).sum := List.sum_le_sum one
    _ = I.length := by simp

theorem depth_ok (n k : ℕ) : 2 ≤ 2 * (L n + L k) ∧ (n + 1) ^ 2 < 2 ^ (2 * (L n + L k)) ∧ Deep (2 * (L n + L k)) ((n + 1) ^ 2) (5 * k + 2) := by
  have a := lt_L n; have b := lt_L k
  have c := six_le n; have d := six_le k
  set v := L n + L k with hv
  have e : 64 * (n + 2) * (64 * (k + 2)) ≤ 2 ^ v := by rw [hv, pow_add]; exact Nat.mul_le_mul a b
  have ev : 2 ^ (2 * v) = 2 ^ v * 2 ^ v := by rw [two_mul, pow_add]
  have lv : v < 2 ^ v := Nat.lt_two_pow_self
  have e1 : 64 * (n + 2) ≤ 2 ^ v := le_trans (by nlinarith) e
  have e2 : 8192 * (k + 2) ≤ 2 ^ v := le_trans (by nlinarith) e
  have s : (64 * (n + 2)) * (64 * (n + 2)) ≤ 2 ^ v * 2 ^ v := Nat.mul_le_mul e1 e1
  refine ⟨by omega, by rw [ev]; nlinarith, ⟨by rw [ev]; nlinarith, ?_⟩⟩
  rw [ev]
  calc 18 * (2 * v) * (2 * (5 * k + 2)) + 1 = v * (360 * k + 144) + 1 := by ring
    _ < (v + 1) * (8192 * (k + 2)) := by nlinarith
    _ ≤ 2 ^ v * 2 ^ v := Nat.mul_le_mul lv e2

theorem says_same {C : Calc} {W : Truth} {D f : ℕ} {q : Quest} {x : Item} {r : TAns} (h : x.v.i = q.i ∧ x.v.z = q.z₁ ∧ x.v.lo = q.lo ∧ x.v.up = q.up) (s : Says C W D f (qOf x) x r) : Says C W D f q x r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨a, b⟩ := s
  unfold UsedHit at b
  unfold qOf at a b
  dsimp only at a b
  rw [h1, h2] at a b
  rw [h3, h4] at b
  exact ⟨a, b⟩

theorem rows_back {R : Item → TAns → Prop} {I : List Item} {G : List (Item × TAns)} (h : List.Forall₂ (fun x p => p.1 = x ∧ R x p.2) I G) : G = List.zip I (G.map Prod.snd) ∧ List.Forall₂ R I (G.map Prod.snd) := by
  induction h with
  | nil => simp
  | @cons x p I G hp _ ih =>
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨by rw [List.map_cons, List.zip_cons_cons, ← ih.1], List.Forall₂.cons hp ih.2⟩

theorem forall_imp_mem {α β : Type} {R S : α → β → Prop} {I : List α} {G : List β} (h : List.Forall₂ R I G) : (∀ x ∈ I, ∀ r, R x r → S x r) → List.Forall₂ S I G := by
  induction h with
  | nil => intro _; exact .nil
  | @cons x r I G h _ ih => intro H; exact .cons (H x List.mem_cons_self r h) (ih fun y hy => H y (List.mem_cons_of_mem _ hy))

theorem zip_pairs {R : Item → TAns → Prop} {J : List Item} {A : List TAns} (h : List.Forall₂ R J A) : List.Forall₂ (fun x p => p.1 = x ∧ R x p.2) J (List.zipWith Prod.mk J A) := by
  induction h with
  | nil => simp
  | cons hp _ ih => rw [List.zipWith_cons_cons]; exact List.Forall₂.cons ⟨rfl, hp⟩ ih

theorem reps_all {T : Quest → Rep → Prop} {P : Quest → List (Item × TAns) → Prop} {qs : List Quest} {G : List (List (Item × TAns))} (h : List.Forall₂ P qs G) : (∀ q ∈ qs, ∀ g, P q g → T q (repOf q (pickT g).val)) →
    List.Forall₂ T qs (List.zipWith repOf qs (G.map fun g => (pickT g).val)) := by
  induction h with
  | nil => simp
  | @cons q g qs G hp _ ih =>
    intro hT
    rw [List.map_cons, List.zipWith_cons_cons]
    exact List.Forall₂.cons (hT q List.mem_cons_self g hp) (ih fun q hq => hT q (List.mem_cons_of_mem _ hq))

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

theorem key_eq (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {x y : Item} (hx : ((X.group f).term x.j).val = some x.t) (hy : ((X.group f).term y.j).val = some y.t)
    (e : keyOf (stationOf n C W K X u D f) x = keyOf (stationOf n C W K X u D f) y) : x.j = y.j ∧ x.t = y.t := by
  have bx := box_in A hf hx; have by' := box_in A hf hy
  have gx := (term_good A hf hx).box.2; have gy := (term_good A hf hy).box.2
  have r := range_ok A
  have := bx.x₀; have := bx.x; have := bx.x₁; have := bx.c₀; have := bx.c₁
  have := by'.x₀; have := by'.x; have := by'.x₁; have := by'.c₀; have := by'.c₁
  unfold keyOf at e
  have ed : (stationOf n C W K X u D f).d = C.I.d ∧ (stationOf n C W K X u D f).e = C.I.e := ⟨rfl, rfl⟩
  rw [ed.1, ed.2] at e
  have p1 : 0 ≤ (x.t.box.X₀ - C.I.d) * (C.I.e - C.I.d + 1) := mul_nonneg (by omega) (by omega)
  have p2 : 0 ≤ (y.t.box.X₀ - C.I.d) * (C.I.e - C.I.d + 1) := mul_nonneg (by omega) (by omega)
  have e : (x.t.box.X₀ - C.I.d) * (C.I.e - C.I.d + 1) + (x.t.box.C₀ - C.I.d) = (y.t.box.X₀ - C.I.d) * (C.I.e - C.I.d + 1) + (y.t.box.C₀ - C.I.d) := by omega
  obtain ⟨e1, e2⟩ := pair_inj (by omega) (by omega) (by omega) (by omega) e
  have j := key_inj A hf hx hy ⟨by omega, by omega⟩
  exact ⟨j, by rw [j] at hx; exact Option.some.inj (hx.symm.trans hy)⟩

theorem key_le (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {x : Item} (hx : ((X.group f).term x.j).val = some x.t) :
    keyOf (stationOf n C W K X u D f) x ≤ keyMax (stationOf n C W K X u D f) ∧ keyMax (stationOf n C W K X u D f) ≤ (n + 1) ^ 2 := by
  have bx := box_in A hf hx
  have r := range_ok A
  have := bx.x₀; have := bx.x; have := bx.x₁; have := bx.c₀; have := bx.c₁; have := (term_good A hf hx).box.2
  have ed : (stationOf n C W K X u D f).d = C.I.d ∧ (stationOf n C W K X u D f).e = C.I.e := ⟨rfl, rfl⟩
  unfold keyOf keyMax
  rw [ed.1, ed.2]
  constructor
  · refine Int.toNat_le_toNat ?_
    have : (x.t.box.X₀ - C.I.d) * (C.I.e - C.I.d + 1) ≤ (C.I.e - C.I.d) * (C.I.e - C.I.d + 1) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    linarith
  · rw [Int.toNat_le]
    push_cast
    nlinarith

end

end RangeLIS.Short.Grp
