import RangeLIS.Short.QueryInv
import RangeLIS.Short.QueryScan

/-!
# lem:query: the invariant holds always

**Paper:** `lem:query`, "Selectors on level 0".

`inv_birth`, `inv_event`, `inv_finish`, `inv_renew`; together **`inv_ok`**.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {E : Env} {b ω K ℓ : ℕ} {A : GMaker} {W : Truth} {r : Life} {k : ℕ}

theorem gather_succ {σ : Type} (view : σ → GView) (j k : ℕ) (s : σ) (hs : List σ) : (gatherT view j (k + 1) (s :: hs)).val = layersOf ((view s).term j).val :: (gatherT view j k hs).val := rfl
theorem gather_zero {σ : Type} (view : σ → GView) (j : ℕ) (hs : List σ) : (gatherT view j 0 hs).val = [] := by unfold gatherT; rfl

section
variable (H : Sight E b ω K ℓ A W r)
include H

/-- The record that a scan writes. -/
theorem Sight.made (hk : k ≤ r.cs.length) {j : ℕ} {τ : TermView} (e : ((A.view (r.gplay A k)).term j).val = some τ) {ls : List LayerView} (hb : τ.body = .high ls) {every : Bool} {V : GView} {born : ℕ} (T : Dic Rec)
    (m : every = true ∨ (V.term j).val = none) :
    ((scanT W.n ℓ born every V (A.view (r.gplay A k)) (A.view (r.gplay A k)).all.val T).val.getT (2 * L W.n) (corner W.n τ.box)).val = some (recOf ℓ born τ) ∧
      List.Forall₂ (LayOk W r.G.I τ.box ω ℓ (r.saved k)) ls (recOf ℓ born τ).lays := by
  obtain ⟨κ, cφ, cρ, V'⟩ := H.view hk
  constructor
  · rw [scan_ok (H.corners hk) _ T j τ e, if_pos ⟨(V'.term j).2.1.2 (by rw [e]; simp), ⟨ls, hb⟩, m⟩]
  · unfold recOf; rw [layers_high hb]
    exact (rec_new H.hW H.place H.hω H.hℓ ((V'.term j).2.2 τ e) hb).1

/-- The record that a scan leaves. -/
theorem Sight.left (hk : k ≤ r.cs.length) {j : ℕ} {τ τ₀ : TermView} (e : ((A.view (r.gplay A k)).term j).val = some τ) {V : GView} (h : (V.term j).val = some τ₀) {born : ℕ} (T : Dic Rec) :
    ((scanT W.n ℓ born false V (A.view (r.gplay A k)) (A.view (r.gplay A k)).all.val T).val.getT (2 * L W.n) (corner W.n τ.box)).val = (T.getT (2 * L W.n) (corner W.n τ.box)).val := by
  rw [scan_ok (H.corners hk) _ T j τ e, if_neg]
  rintro ⟨-, -, m | m⟩
  · cases m
  · rw [h] at m; cases m

theorem inv_birth (hr : (rootT W.n r.G.N.S).val = ℓ) : Inv ω ℓ A W r 0 (r.qplay (theAsker A) 0) := by
  have hn : r.G.sd.n = W.n := by rw [H.ok.right.seed]; rfl
  have e : r.qplay (theAsker A) 0 = ⟨W.n, ℓ, (scanT W.n ℓ 0 true (A.view (r.gplay A 0)) (A.view (r.gplay A 0)) (A.view (r.gplay A 0)).all.val .nil).val, [], 0, 0⟩ := by
    rw [← hr, ← hn]; rfl
  rw [e]
  refine ⟨rfl, rfl, rfl, by simp, r.G.I.D₀, mark_zero.ge, by rw [Life.date_zero]; exact Nat.zero_add _, fun _ => by rw [mark_zero]; have := H.hℓ; omega, ?_⟩
  intro j τ ls h1 h2
  obtain ⟨m1, m2⟩ := H.made (Nat.zero_le _) h1 h2 (every := true) (V := A.view (r.gplay A 0)) (born := 0) .nil (Or.inl rfl)
  refine ⟨_, m1, le_rfl, ?_⟩
  rw [show (0 : ℕ) - (recOf ℓ 0 τ).born = 0 from rfl, gather_zero, mark_zero]
  rw [Life.saved_zero] at m2
  exact RecOk.begin m2 le_rfl

theorem inv_event {D : ℕ} {v : PaperText.Below.Ev} (hc : r.cs[k]? = some (D, .event v)) {q : St A.State} (I : Inv ω ℓ A W r k q) :
    Inv ω ℓ A W r (k + 1) ((theAsker A).act q (r.gplay A k) (r.gplay A (k + 1)) D (.event v)).val := by
  obtain ⟨i1, i2, i3, i4, z, z1, z2, z3, R⟩ := I
  obtain ⟨m1, m2, m3⟩ := mark_event H.ok.right hc
  have d := H.date hc
  refine ⟨i1, i2, i3, i4, z, by rw [m3]; exact z1, ?_, fun _ => by rw [m3]; exact z3 m1, ?_⟩
  · rw [Life.date_succ hc, d]
    show q.cnt + 1 + z = r.date k + 1
    omega
  · intro j τ ls h1 h2
    obtain ⟨τ₀, h3, h4⟩ := H.next_event hc h1 h2
    obtain ⟨e, ls₀, h5, h6⟩ := stays_high h4 h2
    obtain ⟨c, c1, c2, c3⟩ := R j τ₀ ls₀ h3 h5
    rw [m3, e]
    exact ⟨c, c1, c2, c3.stays h6⟩

theorem inv_finish {D : ℕ} (hc : r.cs[k]? = some (D, .finish)) {q : St A.State} (I : Inv ω ℓ A W r k q) :
    Inv ω ℓ A W r (k + 1) ((theAsker A).act q (r.gplay A k) (r.gplay A (k + 1)) D .finish).val := by
  obtain ⟨i1, i2, i3, i4, z, z1, z2, z3, R⟩ := I
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mark_finish H.ok.right hc
  have hk : k + 1 ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  have d := H.date hc
  have dd : D = r.date k := d
  have e : ((theAsker A).act q (r.gplay A k) (r.gplay A (k + 1)) D .finish).val =
      { q with tab := (scanT W.n ℓ q.count false (A.view (r.gplay A k)) (A.view (r.gplay A (k + 1))) (A.view (r.gplay A (k + 1))).all.val q.tab).val, hist := r.gplay A (k + 1) :: q.hist, count := q.count + 1 } := by
    rw [← i1, ← i2]; rfl
  rw [e]
  refine ⟨i1, i2, by simp only [List.length_cons, i3], ?_, z, by rw [m5]; omega, by rw [Life.date_succ hc]; show q.cnt + z = D; omega, fun f => absurd m2 f, ?_⟩
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨_, hk, rfl⟩
    · exact i4 s hs
  · intro j τ ls h1 h2
    obtain ⟨κ, cφ, cρ, V⟩ := H.view hk
    have g := (V.term j).2.2 τ h1
    rw [m4, ← m3, Life.date_succ hc] at g
    simp only [i1]
    rcases H.next hc h1 with ⟨n, -⟩ | ⟨τ₀, h3, h4⟩
    · obtain ⟨a1, a2⟩ := H.made hk h1 h2 (every := false) (V := A.view (r.gplay A k)) (born := q.count) q.tab (Or.inr n)
      refine ⟨_, a1, Nat.le_succ _, ?_⟩
      rw [show q.count + 1 - (recOf ℓ q.count τ).born = 0 + 1 by show q.count + 1 - q.count = 1; omega, gather_succ, gather_zero, h1, layers_high h2, m5]
      rw [m4, ← m3] at a2
      rw [i2]
      exact (RecOk.begin a2 z1).push m6 m2 g h2
    · obtain ⟨e, ls₀, h5, h6⟩ := stays_high h4 h2
      obtain ⟨c, c1, c2, c3⟩ := R j τ₀ ls₀ h3 h5
      refine ⟨c, by rw [H.left hk h1 h3, e]; exact c1, Nat.le_succ_of_le c2, ?_⟩
      rw [show q.count + 1 - c.born = (q.count - c.born) + 1 by omega, gather_succ, h1, layers_high h2, m5]
      rw [← e] at c3
      exact (c3.stays h6).push m6 m2 g h2

theorem inv_renew {D : ℕ} (hc : r.cs[k]? = some (D, .renew)) {q : St A.State} (I : Inv ω ℓ A W r k q) :
    Inv ω ℓ A W r (k + 1) ((theAsker A).act q (r.gplay A k) (r.gplay A (k + 1)) D .renew).val := by
  obtain ⟨i1, i2, i3, i4, z, z1, z2, z3, R⟩ := I
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mark_renew H.ok.right hc
  have hk : k + 1 ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  by_cases s : q.ℓ ≤ q.cnt
  · have e : ((theAsker A).act q (r.gplay A k) (r.gplay A (k + 1)) D .renew).val =
        { q with tab := (scanT W.n ℓ 0 true (A.view (r.gplay A k)) (A.view (r.gplay A (k + 1))) (A.view (r.gplay A (k + 1))).all.val .nil).val, hist := [], count := 0, cnt := 0 } := by
      rw [← i1, ← i2]; simp only [theAsker, val_bind, if_pos s]; rfl
    rw [e]
    refine ⟨i1, i2, rfl, by simp, D, m6.ge, by rw [Life.date_succ hc]; exact Nat.zero_add _, fun _ => by rw [m6]; have := H.hℓ; omega, ?_⟩
    intro j τ ls h1 h2
    obtain ⟨a1, a2⟩ := H.made hk h1 h2 (every := true) (V := A.view (r.gplay A k)) (born := 0) .nil (Or.inl rfl)
    simp only [i1]
    refine ⟨_, a1, le_rfl, ?_⟩
    rw [show (0 : ℕ) - (recOf ℓ 0 τ).born = 0 from rfl, gather_zero, m6, i2]
    rw [m5] at a2
    exact RecOk.begin a2 le_rfl
  · have e : ((theAsker A).act q (r.gplay A k) (r.gplay A (k + 1)) D .renew).val =
        { q with tab := (scanT W.n ℓ q.count false (A.view (r.gplay A k)) (A.view (r.gplay A (k + 1))) (A.view (r.gplay A (k + 1))).all.val q.tab).val } := by
      rw [← i1, ← i2]; simp only [theAsker, val_bind, if_neg s]; rfl
    rw [e]
    refine ⟨i1, i2, i3, i4, z, by rw [m6]; omega, by rw [Life.date_succ hc, ← m3]; exact z2, fun _ => by rw [m6]; omega, ?_⟩
    intro j τ ls h1 h2
    simp only [i1]
    rcases H.next hc h1 with ⟨n, -⟩ | ⟨τ₀, h3, h4⟩
    · obtain ⟨a1, a2⟩ := H.made hk h1 h2 (every := false) (V := A.view (r.gplay A k)) (born := q.count) q.tab (Or.inr n)
      refine ⟨_, a1, le_rfl, ?_⟩
      rw [show q.count - (recOf ℓ q.count τ).born = 0 from Nat.sub_self _, gather_zero, m6, i2]
      rw [m5] at a2
      exact RecOk.begin a2 (by omega)
    · obtain ⟨e, ls₀, h5, h6⟩ := stays_high h4 h2
      obtain ⟨c, c1, c2, c3⟩ := R j τ₀ ls₀ h3 h5
      refine ⟨c, by rw [H.left hk h1 h3, e]; exact c1, c2, ?_⟩
      rw [m6, e]
      rw [m4] at c3
      exact c3.stays h6

/-- **The invariant holds always.** -/
theorem inv_ok (hr : (rootT W.n r.G.N.S).val = ℓ) : ∀ {k : ℕ}, k ≤ r.cs.length → Inv ω ℓ A W r k (r.qplay (theAsker A) k)
  | 0, _ => inv_birth H hr
  | k + 1, hk => by
    have ih := inv_ok hr (k := k) (by omega)
    obtain ⟨⟨D, c⟩, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have e : r.qplay (theAsker A) (k + 1) = ((theAsker A).act (r.qplay (theAsker A) k) (r.gplay A k) (r.gplay A (k + 1)) D c).val := by rw [Life.qplay, hc]
    rw [e]
    cases c with
    | event v => exact inv_event H hc ih
    | finish => exact inv_finish H hc ih
    | renew => exact inv_renew H hc ih
end

end RangeLIS.Short.Query
