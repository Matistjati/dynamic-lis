import RangeLIS.Short.ShortSizeUnits

/-!
# Short proof, sizes 15: the parts of a unit

**Paper:** `sec:limits`.  A unit keeps each of its groups as a `Seat` (what was given, the state, the number of events since the last save, the names of the newest terms), and each part with one matrix as a `Chair`.

`GSize`: the statement about a group program: its numbers (`GNum`) and the names that it returns (`GNew`).  **`seat_in`**, **`chair_in`**: a part that lives inside a right life has small numbers, with the bound of the parent.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Ind (Truth Place)

/-- The names of the terms that are there, and those that a command returns. -/
def GNew (A : GMaker) (E : Env) (P : Truth → Life → Prop) (e : ℕ) : Prop :=
  ∀ W r, r.Ok W E → Drawn W → P W r → Tame W r.G → ∀ M, base W E r ^ e ≤ M →
    (∀ k ≤ r.cs.length, ∀ j ∈ (A.view (r.gplay A k)).all.val, j ≤ M) ∧ ∀ k c, r.cs[k]? = some c → ∀ j ∈ (A.act (r.gplay A k) c.1 c.2).val.2, j ≤ M

structure GSize (A : GMaker) (E : Env) (P : Truth → Life → Prop) (e : ℕ) (Num : ℕ → A.State → Prop) : Prop where
  num : GNum A E P e Num
  new : GNew A E P e

theorem GSize.up {A : GMaker} {E : Env} {P P' : Truth → Life → Prop} {e e' : ℕ} {Num : ℕ → A.State → Prop} (h : GSize A E P e Num) (he : e ≤ e') (hP : ∀ W r, r.Ok W E → P' W r → P W r) : GSize A E P' e' Num :=
  ⟨h.num.up he hP, fun W r ok d p t M hM => h.new W r ok d (hP W r ok p) t M (base_up he hM)⟩

theorem GNew.up {A : GMaker} {E : Env} {P P' : Truth → Life → Prop} {e e' : ℕ} (h : GNew A E P e) (he : e ≤ e') (hP : ∀ W r, r.Ok W E → P' W r → P W r) : GNew A E P' e' :=
  fun W r ok d p t M hM => h W r ok d (hP W r ok p) t M (base_up he hM)

/-- The names of a leaf unit are the numbers of its entries. -/
theorem leaf_new (b : ℕ) : ∃ e, ∀ n H, GNew Leaf.leaf ⟨b, n, H⟩ (fun _ _ => True) e := by
  obtain ⟨e, h⟩ := leaf_num b
  refine ⟨e, fun n H W r ok d p t M hM => ⟨fun k hk j hj => ?_, fun k c hc j hj => ?_⟩⟩
  · obtain ⟨t', m, -, -, -, ids, -⟩ := h n H W r ok d p t M hM k hk
    exact_mod_cast ids j hj
  · have : (Leaf.leaf.act (r.gplay Leaf.leaf k) c.1 c.2).val.2 = [] := rfl
    rw [this] at hj; exact absurd hj List.not_mem_nil

/-- The lives of a group of the capacity `h`. -/
def InCap (h : ℕ) (W : Truth) (r : Life) : Prop := ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → Cap r.G.N.g r.G.N.S h (r.G.I.pop W D).card

variable {W : Truth} {E : Env} {r : Life} {G : Given} {k h e M : ℕ}

def seatIn {A : GMaker} (Num : ℕ → A.State → Prop) (M : ℕ) (x : Seat A) : Prop := givenIn M x.G ∧ Num M x.s ∧ x.k ≤ M ∧ ∀ j ∈ x.new, j ≤ M
def chairIn {A : SMaker} (Num : ℕ → A.State → Prop) (M : ℕ) (x : Chair A) : Prop := givenIn M x.G ∧ Num M x.s ∧ x.k ≤ M

theorem cnt_le (F : PaperText.Below.Ev → Option PaperText.Below.Ev) (l : List (ℕ × Cmd)) : cnt F l ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l c ih =>
    rw [cnt_snoc, List.length_append, List.length_singleton]
    unfold cntStep
    split
    · split_ifs <;> omega
    · omega
    · omega

theorem partCnt_small (h : r.Right W) (hk : k ≤ r.cs.length) : partCnt W r G k ≤ 3 * r.now := by
  have a := cnt_le (toward W.X W.n r.G.I.g G.I) (r.cs.take k)
  rw [List.length_take] at a
  have b := (cs_few h hk).1
  show cnt _ _ ≤ _
  omega

theorem three_base {e : ℕ} (he : 3 ≤ e) (hM : base W E r ^ e ≤ M) : 3 * r.now ≤ M := by
  have y2 := two_base (W := W) (E := E) (r := r)
  refine le_trans ?_ (base_up he hM)
  have : r.now ≤ base W E r := by unfold base; omega
  calc 3 * r.now ≤ (base W E r) ^ 2 * base W E r := Nat.mul_le_mul ((by norm_num : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left y2 2)) this
    _ = _ := (pow_succ _ 2).symm

section
variable {b c : ℕ} (hc : ∀ (E : Env) W r, E.b = b → r.Ok W E → Drawn W → Tame W r.G → ∀ C, base W E r ^ c ≤ C →
    (givenIn C r.G ∧ 12 * W.n + 5 ≤ C ∧ r.now ≤ C) ∧ (Curve.Size.siteIn (C : ℤ) (Leaf.siteOf r.G) ∧ r.G.sd.χ.size ≤ C))
include hc

/-- **A group of a unit.** -/
theorem seat_in (eb : E.b = b) {A : GMaker} {Num : ℕ → A.State → Prop} (hA : GSize A E (InCap h) e Num) (ce : c ≤ e) (c4 : 4 ≤ c) (I : Inside W E h r G) (dr : Drawn W) (T : Tame W G) (hM : base W E r ^ e ≤ M) (hk : k ≤ r.cs.length) :
    seatIn Num M (seatAt A W r G (A.view (A.birth G).val).all.val k) := by
  obtain ⟨p1, p2⟩ := seatAt_play (A := A) (W := W) (r := r) (G := G) (js := (A.view (A.birth G).val).all.val) (k := k)
  obtain ⟨ok, cap⟩ := I.life hk
  have dn : (partLife W r G k).now ≤ r.now := (Clock.date_now I.ok.right hk).2
  have hM' := base_child (E := E) (W := W) dn hM
  refine ⟨by rw [p1]; exact (hc E W _ eb ok dr T M (base_up ce hM')).1.1, by rw [p2]; exact hA.num W _ ok dr cap T M hM' _ le_rfl, ?_, ?_⟩
  · rw [seatAt_k]; exact (partCnt_small I.ok.right hk).trans (three_base (by omega) hM)
  · clear p1 p2 ok cap dn hM'
    induction k with
    | zero =>
      obtain ⟨ok, cap⟩ := I.life (Nat.zero_le _)
      exact (hA.new W _ ok dr cap T M (base_child (E := E) (W := W) (Clock.date_now I.ok.right (Nat.zero_le _)).2 hM)).1 0 (Nat.zero_le _)
    | succ k _ =>
      have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
      rcases seat_step (A := A) (W := W) (G := G) (js := (A.view (A.birth G).val).all.val) e with ⟨-, q, -⟩ | ⟨c', q1, -, q2, -⟩
      · rw [q]; exact fun j hj => absurd hj List.not_mem_nil
      · rw [q2]
        obtain ⟨ok, cap⟩ := I.life hk
        have g : (partLife W r G (k + 1)).cs[(partCs W r G k).length]? = some (r.cs[k].1, c') := by
          show (partCs W r G (k + 1))[_]? = _
          rw [q1]; simp
        have n := (hA.new W _ ok dr cap T M (base_child (E := E) (W := W) (Clock.date_now I.ok.right hk).2 hM)).2 _ _ g
        have s : (partLife W r G (k + 1)).gplay A (partCs W r G k).length = (seatAt A W r G (A.view (A.birth G).val).all.val k).s := by
          rw [seatAt_play.2]
          unfold partLife
          rw [q1]
          exact gplay_append A G _ _ _ _ _ le_rfl
        rw [s] at n
        exact n

/-- **A part with one matrix.** -/
theorem chair_in (eb : E.b = b) {A : SMaker} {P : Truth → Life → Prop} {Num : ℕ → A.State → Prop} (hA : SNum A E P e Num) (ce : c ≤ e) (c4 : 4 ≤ c) (I : Sits W E P r G) (dr : Drawn W) (T : Tame W G) (hM : base W E r ^ e ≤ M) (hk : k ≤ r.cs.length) :
    chairIn Num M (chairAt A W r G k) := by
  obtain ⟨p1, p2⟩ := chairAt_play (A := A) (W := W) (r := r) (G := G) (k := k)
  have ok := I.life k
  have hM' := base_child (r' := partLife W r G k) (E := E) (W := W) (Clock.date_now I.ok.right hk).2 hM
  refine ⟨by rw [p1]; exact (hc E W _ eb ok dr T M (base_up ce hM')).1.1, by rw [p2]; exact hA W _ ok dr (I.cond k hk) T M hM' _ le_rfl, ?_⟩
  rw [chairAt_k]; exact (partCnt_small I.ok.right hk).trans (three_base (by omega) hM)
end

end RangeLIS.Short
