import RangeLIS.Curve.QHCallReady
import RangeLIS.Curve.USLife

/-!
# At every command the three calls find what they need

**Paper:** `lem:row-screen`, `cor:row-long`.

`ready_start`, `ready_move`, `ready_set`: `StartReady`, `MoveReady`, `SetReady` for the call at the command `m` of the date `d`, told by a late state `k` at the date `D`.  The searches before the command are right by `Searched` (the induction over the commands uses these three theorems and gives `Searched` for all commands).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake deskAt meaning)
open DynLIS.CubeOuter (Price)

/-! ### Dates -/

section
variable {A : Maker} {Z : Spec A} {W : Ind.Truth} {r : Script A} {S κ₀ m d : ℕ}

theorem start_ge (hr : r.Right Z W S κ₀) {π : ℕ} (h : π ∈ r.starts m) : r.I.D₀ ≤ π := by
  obtain ⟨i, -, c, e, -⟩ := mem_starts.1 h; exact (hr.inside _ (List.mem_of_getElem? e)).1

/-- A family before a change is of an earlier date. -/
theorem start_lt (hr : r.Right Z W S κ₀) {c : Cmd A.Cap} (hm : r.cs[m]? = some (d, c)) {π : ℕ} (h : π ∈ r.starts m) : π < d := by
  obtain ⟨i, hi, c', e, ch⟩ := mem_starts.1 h; exact (order_at hr hi e hm).2 ch

/-- `lab_sees`, for any script. -/
theorem sees_at (hr : r.Right Z W S κ₀) {v : ℕ} {e : Ev} (hm : r.cs[m]? = some (v + 1, .event e)) (b : Box) : (b.Sees e.c.2 → 1 ≤ r.I.seen W b v) ∧ (¬ b.Sees e.c.2 → r.I.seen W b v = 0) := by
  obtain ⟨v', e1, -, -, h⟩ := event_file hr hm
  obtain rfl : v' = v := by omega
  rw [seen_event h]
  exact ⟨fun c => by rw [if_pos c], fun c => if_neg c⟩

/-- `fam_ok`, for any script. -/
theorem fam_at (hr : r.Right Z W S κ₀) {π : ℕ} (h : π ∈ r.starts m) : r.φ.Ok r.I W.n S π := by
  obtain ⟨i, -, c, e, ch⟩ := mem_starts.1 h; exact hr.fam _ (List.mem_of_getElem? e) ch

theorem last_some (h : r.starts m ≠ []) : ∃ π, (r.starts m).getLast? = some π := ⟨_, List.getLast?_eq_getLast_of_ne_nil h⟩

end

/-- The changes that cut a term cut its generation. -/
theorem cutting_twice {b : Box} {g : Gen} (h : g.dom.r₁ ≤ b.r₁ ∧ b.r₂ ≤ g.dom.r₂) (L : List Shift) : cutting b.r₁ b.r₂ (Comp.cutting L g) = cutting b.r₁ b.r₂ L := by
  unfold cutting Comp.cutting
  rw [List.filter_filter]
  refine List.filter_congr fun u _ => ?_
  by_cases c : Cuts b.r₁ b.r₂ u
  · have : (Comp.cuts u.2.1 g || Comp.cuts (u.2.2.1 + 1) g) = true := by
      unfold Comp.cuts; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; unfold Cuts at c; omega
    rw [this, decide_eq_true c]; rfl
  · rw [decide_eq_false c]; rfl

/-! ### The three calls -/

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K k D m d : ℕ} {P : Price} {g : Gen}

/-! The desk after the command `m` shows the state `m + 1`; only the searches (`σ`, `τ`, `view`) are not in its kit, and no statement here reads them. -/

/-- The same kit with other searches. -/
def dress (T : TermKit) (σ τ : Type) [Inhabited σ] (v : Lent → ℕ → ℕ → One.View σ τ) : TermKit := { T with σ := σ, inhσ := inferInstance, τ := τ, view := v }

section
variable {T : TermKit} {σ τ : Type} [Inhabited σ] {v : Lent → ℕ → ℕ → One.View σ τ} {C : Term} {n K' E : ℕ}

theorem Tells.bare {J : Tale} (h : Tells (dress T σ τ v) C J n K' E) : Tells T C J n K' E := ⟨h.dom, h.high, h.ext, h.size, h.axes, h.mark, h.reads, h.pts⟩

theorem FlatTells.bare {J : FlatTale} (h : FlatTells (dress T σ τ v) C J K' E) : FlatTells T C J K' E := ⟨h.dom, h.high, h.pts, h.last⟩

theorem Turns.bare {J : Tale} {ev : ℕ → ℕ} (h : Turns (dress T σ τ v) C J ev K' E) : Turns T C J ev K' E := ⟨h.turned, h.quiet⟩

theorem Lab.Desk.bare {L : Lab} {x : Desk₀} (h : L.Desk g { x with kit := dress x.kit σ τ v } E) : L.Desk g x E := ⟨h.ext, h.bits, fun C a b => (h.high C a b).bare, fun C a b => (h.flat C a b).bare⟩

theorem LentOk.bare {x : Desk₀} {φ : Fam} {I : Ind.Place} {S κ π : ℕ} {Λ : ℤ} (h : LentOk { x with kit := dress x.kit σ τ v } φ W I n S κ Λ π) : LentOk x φ W I n S κ Λ π := ⟨h.right, h.ok, h.steep⟩

end

/-- The searches of the state after the command `m`. -/
noncomputable abbrev viewAt (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (m : ℕ) : Lent → ℕ → ℕ → One.View (names B).σ (names B).τ :=
  fun q π t => (names B).view ((r.play W.seed (m + 1)).ask q) (r.play W.seed (m + 1)).searches (r.play W.seed (m + 1)).opened π t

theorem kit_dress (m : ℕ) : Script.kit (Φ := compose (withNames T₀ B) B) (N := N) (A := A) (A' := A') r W (m + 1) = dress (deskAt W r m).kit (names B).σ (names B).τ (viewAt W r m) := rfl

theorem desk_log (m : ℕ) : (deskAt W r m).log = (compose (withNames T₀ B) B).log (N := N) (A := A) (A' := A') (r.play W.seed (m + 1)) := rfl

/-- The desk with the whole kit of the state `m + 1`. -/
noncomputable abbrev fullDesk (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (m : ℕ) : Desk₀ :=
  ⟨(deskAt W r m).fx, (deskAt W r m).log, Script.kit (Φ := compose (withNames T₀ B) B) (N := N) (A := A) (A' := A') r W (m + 1), (deskAt W r m).q⟩

theorem full_eq (m : ℕ) : fullDesk W r m = { deskAt W r m with kit := dress (deskAt W r m).kit (names B).σ (names B).τ (viewAt W r m) } := rfl

section
variable (h : Body (sense (withNames T₀ B) B) N K Z Z' W r) (hr : r.Right ((sense (withNames T₀ B) B).of N Z Z') W N.S κ₀) (hW : W.Ok B)
include h hr

theorem call_lends (h' : r.Upto (m + 1) d) {π : ℕ} (hπ : π ∈ r.starts (m + 1)) : (labN Z Z' W r κ₀ K P k D g).Lends (deskAt W r m) π := by
  have a : (labN Z Z' W r κ₀ K P k D g).Lends (fullDesk W r m) π := lab_lends h hr h' hπ rfl rfl
  rw [full_eq] at a
  exact LentOk.bare a

include hW

theorem call_desk (hk : m + 1 ≤ k) (hd : d ≤ D) (h' : r.Upto (m + 1) d) (h₀ : r.Upto k D) (hg : g ∈ (meaning W r).G.V (r.I.loc W d)) : (labN Z Z' W r κ₀ K P k D g).Desk g (deskAt W r m) d := by
  have a : (labN Z Z' W r κ₀ K P k D g).Desk g (fullDesk W r m) d := lab_desk h hr hW hk hd h' h₀ hg rfl
  rw [full_eq] at a
  exact Lab.Desk.bare a

theorem call_turns (hk : m + 1 ≤ k) (hd : d ≤ D) (h' : r.Upto (m + 1) d) (h₀ : r.Upto k D) (hg : g ∈ (meaning W r).G.V (r.I.loc W d)) {C : Term} (hC : C ∈ g.terms) (hh : (labN Z Z' W r κ₀ K P k D g).hi C = true) (hs : ∃ s, s + 1 = d ∧ 1 ≤ r.I.seen W C.dom s) :
    Turns (deskAt W r m).kit C ((labN Z Z' W r κ₀ K P k D g).tale C) ((labN Z Z' W r κ₀ K P k D g).ev C) K d := by
  have a : Turns (fullDesk W r m).kit C ((labN Z Z' W r κ₀ K P k D g).tale C) ((labN Z Z' W r κ₀ K P k D g).ev C) K d := lab_turns h hr hW hk hd h' h₀ hg rfl hC hh hs
  rw [full_eq] at a
  exact Turns.bare a

end

theorem ready_start (h : Body (sense (withNames T₀ B) B) N K Z Z' W r) (hr : r.Right ((sense (withNames T₀ B) B).of N Z Z') W N.S κ₀) (hW : W.Ok B) (hc : Calls W r) (hk : m + 1 ≤ k) (hd : d ≤ D) (h₀ : r.Upto k D) {c : Cmd (composeMake (withNames T₀ B) B N A A').Cap} (hm : r.cs[m]? = some (d, c))
    {π : ℕ} (hπ : (r.starts (m + 1)).getLast? = some π) (hg : g ∈ (meaning W r).G.V (r.I.loc W d)) (hb : r.I.date W g.birth = d) :
    StartReady (labN Z Z' W r κ₀ K P k D g) P g (deskAt W r m) π d B := by
  have h' := upto_at hr hm
  refine ⟨lab_ok h hr hW h₀ (Ind.Place.loc_mono h'.le.2.1 hd) hg, hb, call_desk h hr hW hk hd h' h₀ hg, call_lends h hr h' (List.mem_of_getLast? hπ), ?_, ?_⟩
  · show perOf (r.starts k) (keyOf π d) = π
    rw [← keyAt_last hπ]
    exact per_key hr hk h' hπ (last_key h' hπ) le_rfl
  · show 2 * W.n ^ B + 2 = 2 * (r.play W.seed (m + 1)).fx.sd.n ^ B + 2
    rw [hc.fx]; rfl

theorem ready_move (h : Body (sense (withNames T₀ B) B) N K Z Z' W r) (hr : r.Right ((sense (withNames T₀ B) B).of N Z Z') W N.S κ₀) (hW : W.Ok B) (hk : m + 1 ≤ k) {v : ℕ} (hd : v + 1 ≤ D) (h₀ : r.Upto k D) {e : Ev} (hm : r.cs[m]? = some (v + 1, .event e))
    (real : r.φ.real = true) (ne : r.starts m ≠ []) (hg : g ∈ (meaning W r).G.V (r.I.loc W (v + 1))) (hb : r.I.date W g.birth ≤ v) (hS : Searched Z Z' W r κ₀ K P k D m v) {s : St} (hs : (r.play W.seed m).searches g.name = some s) :
    MoveReady (labN Z Z' W r κ₀ K P k D g) P g (deskAt W r m) (v + 1) e s (keyBorn r W g) (min (keyAt r m v) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1)) := by
  have G := h.frame.good
  have h' := upto_at hr hm
  have hp := pre_event hr hm
  have h0 : r.I.D₀ ≤ v := hp.le.2.1
  have use : v + 1 ≤ (labN Z Z' W r κ₀ K P k D g).L := le_useOf G h'.le.2.1 hd hg
  have gv : g ∈ (meaning W r).G.V (r.I.loc W v) := alive G h'.le.2.1 le_rfl hg hb (by rw [useOf_in hg]; omega) (by omega)
  obtain ⟨n, n1, n2, n3⟩ := hS _ le_rfl g gv (by unfold Has; rw [if_pos real]; exact ne)
  obtain rfl : s = n := Option.some.inj (hs.symm.trans n1)
  rw [if_pos real] at n3
  replace n2 : (labN Z Z' W r κ₀ K P k D g).StIs g r.φ.real (keyBorn r W g) (min (keyAt r m v) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1)) s := n2
  rw [real] at n2
  obtain ⟨π, hπ⟩ := last_some ne
  have mπ := List.mem_of_getLast? hπ
  have e' := starts_event hm
  have n4 : s.π ∈ r.starts (m + 1) := by rw [e']; exact n3
  have lk := last_key hp hπ
  have kv : 2 * v ≤ keyAt r m v ∧ keyAt r m v ≤ 2 * v + 1 := by unfold keyAt; split_ifs <;> omega
  have eb : min (keyAt r m v) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1) = keyAt r m v := min_eq_left (by omega)
  rw [eb] at n2 ⊢
  have p0 : (labN Z Z' W r κ₀ K P k D g).per (keyAt r m v) = π := per_key hr (by omega) hp hπ lk le_rfl
  have born : keyBorn r W g ≤ keyAt r m v := by
    unfold keyBorn
    split_ifs with c
    · rcases hb.eq_or_lt with q | q
      · have := start_ge hr mπ
        have : π ≤ v := by
          obtain ⟨i, hi, c', ec, -⟩ := mem_starts.1 mπ; exact past_at hp hi ec
        obtain rfl : π = v := by omega
        unfold keyAt; rw [if_pos hπ]; omega
      · omega
    · omega
  have sees : ∀ C ∈ g.terms, (C.dom.Sees e.c.2 → 1 ≤ (labN Z Z' W r κ₀ K P k D g).ev C (v + 1 - 1)) ∧ (¬ C.dom.Sees e.c.2 → (labN Z Z' W r κ₀ K P k D g).ev C (v + 1 - 1) = 0) := fun C _ => by
    rw [Nat.add_sub_cancel]; exact sees_at hr hm C.dom
  exact {
    ok := lab_ok h hr hW h₀ (Ind.Place.loc_mono h'.le.2.1 hd) hg
    desk := call_desk h hr hW hk hd h' h₀ hg
    use := ⟨show r.I.date W g.birth ≤ v + 1 by omega, use⟩
    row := lab_row h h' hg
    lends := call_lends h hr h' n4
    turns := fun C hC hh c => call_turns h hr hW hk hd h' h₀ hg hC hh ⟨v, rfl, (sees_at hr hm C.dom).1 c⟩
    finds := lab_finds h h' le_rfl hg (desk_log m)
    seen := sees
    old := n2
    fam := by rw [p0]; exact fam_at hr mπ
    keys := ⟨by omega, show r.I.date W g.birth ≤ keyBorn r W g / 2 by unfold keyBorn; split_ifs <;> omega, born⟩
    quiet := fun C _ w w1 w2 => by omega
    per := fun k' k1 k2 => by
      rw [p0]
      exact per_key hr hk h' (by rw [e']; exact hπ) (by omega) (k2.trans (by unfold keyAt; omega)) }

theorem ready_set (h : Body (sense (withNames T₀ B) B) N K Z Z' W r) (hr : r.Right ((sense (withNames T₀ B) B).of N Z Z') W N.S κ₀) (hW : W.Ok B) (hk : m + 1 ≤ k) (hd : d ≤ D) (h₀ : r.Upto k D) {V : List Shift} (hm : r.cs[m]? = some (d, .expose V))
    (ne : r.starts m ≠ []) (hg : g ∈ (meaning W r).G.V (r.I.loc W d)) (hS : Searched Z Z' W r κ₀ K P k D m d) {s : St} (hs : (r.play W.seed m).searches g.name = some s) :
    SetReady (labN Z Z' W r κ₀ K P k D g) P g (deskAt W r m) d (Comp.cutting V g) s (keyBorn r W g) := by
  have G := h.frame.good
  have h' := upto_at hr hm
  have hp := pre_change hr (show (Cmd.expose V).change = true from rfl) hm
  have h0 : r.I.D₀ ≤ d := hp.le.2.1
  obtain ⟨real, ex⟩ := hr.exposed m d V hm
  obtain ⟨n, n1, n2, n3⟩ := hS _ le_rfl g hg (by unfold Has; rw [if_pos real]; exact ne)
  obtain rfl : s = n := Option.some.inj (hs.symm.trans n1)
  rw [if_pos real] at n3
  replace n2 : (labN Z Z' W r κ₀ K P k D g).StIs g r.φ.real (keyBorn r W g) (min (keyAt r m d) (2 * (labN Z Z' W r κ₀ K P k D g).L + 1)) s := n2
  rw [real] at n2
  obtain ⟨π, hπ, hf⟩ : ∃ π, (r.starts m).getLast? = some π ∧ ∀ i x, (r.φ.shape r.I.e).Feas i x → r.φ.f d i x = r.φ.f π i x + nameLine V i x := ex.resolve_left fun q => ne q.1
  have mπ := List.mem_of_getLast? hπ
  have lt := start_lt hr hm mπ
  have use : d ≤ (labN Z Z' W r κ₀ K P k D g).L := le_useOf G h0 hd hg
  have e' := starts_change (show (Cmd.expose V).change = true from rfl) hm
  have kd : keyAt r m d = 2 * d := by
    unfold keyAt; rw [hπ, if_neg (fun q => lt.ne (Option.some.inj q)), add_zero]
  have last' : (r.starts (m + 1)).getLast? = some d := by rw [e', List.getLast?_concat]
  have kd' : keyAt r (m + 1) d = 2 * d + 1 := by unfold keyAt; rw [if_pos last']
  have hb := (life_ends (I := r.I) (W := W) G h0 le_rfl hg).2
  have p0 : perOf (r.starts k) (2 * d) = π := per_key hr (by omega) hp hπ (by omega) kd.ge
  have p1 : perOf (r.starts k) (2 * d + 1) = d := per_key hr hk h' last' le_rfl kd'.ge
  have n4 : s.π ∈ r.starts (m + 1) := by rw [e']; exact List.mem_append_left _ n3
  have dm : d ∈ r.starts (m + 1) := by rw [e']; simp
  rw [kd, min_eq_left (show 2 * d ≤ 2 * (labN Z Z' W r κ₀ K P k D g).L + 1 by omega)] at n2
  refine ⟨lab_ok h hr hW h₀ (Ind.Place.loc_mono h0 hd) hg, call_desk h hr hW hk hd h' h₀ hg, ⟨show r.I.date W g.birth ≤ d by omega, use⟩, lab_row h h' hg, ⟨call_lends h hr h' n4, call_lends h hr h' dm⟩,
    lab_finds h h' le_rfl hg (desk_log m), fun C hC => lab_low h hg hC, p1, n2, ⟨show r.I.date W g.birth ≤ keyBorn r W g / 2 by unfold keyBorn; split_ifs <;> omega, ?_⟩, fun C hC i y f => ?_⟩
  · have := start_ge hr mπ
    unfold keyBorn; split_ifs <;> omega
  · show wts r.φ _ C.dom.r₁ (perOf (r.starts k) (2 * d + 1)) i y = wts r.φ _ C.dom.r₁ (perOf (r.starts k) (2 * d)) i y + _
    obtain ⟨⟨-, -, c1⟩, -, -, c2⟩ := in_group G hg hC
    have ends := h.frame.shows.ends.2
    rw [p0, p1, cutting_twice (in_rows G hg hC)]
    have he : C.dom.r₂ ≤ r.I.e := by rw [← ends]; exact c1.trans c2
    exact wts_change (φ := r.φ) (z := C.dom) (fam_at hr mπ) hf he f

/-- **The values of the three programs at every command**, as the induction asks for them. -/
theorem stepped_of (h : Body (sense (withNames T₀ B) B) N K Z Z' W r) (hr : r.Right ((sense (withNames T₀ B) B).of N Z Z') W N.S κ₀) (hW : W.Ok B) (hc : Calls W r) (h₀ : r.Upto k D) {P₁ P₂ P₂' P₃ P₄ P₅ P₆ : Price} (h₁ : ClipBirthGood P₁) (h₂ : BirthGood P₂) (h₃ : FlatPickGood P₃) (h₄ : RefitGood P₄) (h₅ : ReweighGood P₅) (h₆ : JointGood P₆)
    (ht : RangeLIS.BelowHalf.Store.TableGood RangeLIS.BelowHalf.Store.Table.Is P₂') (hP : ∀ n κ, P₁.unit n κ + P₃.unit n κ ≤ P.unit n κ) : Stepped Z Z' W r κ₀ K P k D where
  start _ _ _ hm hk hd _ hπ _ hg hb := (ready_start h hr hW hc hk hd h₀ hm hπ hg hb).value h₁ h₂ h₃ hP _
  move _ _ _ hm hk hd real ne hS _ hg _ hb _ hs := (ready_move h hr hW hk hd h₀ hm real ne hg hb hS hs).value h₃ h₄ fun n κ => (Nat.le_add_left _ _).trans (hP n κ)
  set _ _ _ hm hk hd ne hS _ hg _ hs := (ready_set h hr hW hk hd h₀ hm ne hg hS hs).value h₅ h₆ ht

end RangeLIS.Curve.Quest
