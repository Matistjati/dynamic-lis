import RangeLIS.Short.QueryView

/-!
# lem:query: how records go on

**Paper:** `lem:query`, "Selectors on level 0".

* `rec_new`: the record of a new term, made of the old legs of the date `u`; its price.
* `RecOk.stays`: an event changes no pivots, so a record stays right.  `RecOk.push`: one more complete period.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open Pass (Term)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Rates (Selector)
open RangeLIS.Curve.Text (L)

variable {b : ℕ} {W : Truth} {I : Place} {t : Term} {u D ω κ cφ cρ ℓ v : ℕ} {fin : Prop} {τ : TermView}

/-- `size + points/ℓ`, times this number: the price of the selectors of a term. -/
def recC (n ω : ℕ) : ℕ := (selU n ω + 1) * (ω * (2 * ω + 2) + 1) + 2 * L n + 2

theorem Forall₂.map_self {α β : Type} {P : α → β → Prop} {Q : α → β → Prop} (h : ∀ a b, P a b → Q a b) : ∀ {l : List α} {m : List β}, List.Forall₂ P l m → List.Forall₂ Q l m
  | _, _, .nil => .nil
  | _, _, .cons a t => .cons (h _ _ a) (map_self h t)

/-- **A new record.** -/
theorem rec_new (hW : W.Ok b) (hI : I.Ok W) (hω : 1 ≤ ω) (hℓ : 1 ≤ ℓ) (g : τ.Good W I u D ω κ cφ cρ fin) {ls : List LayerView} (hb : τ.body = .high ls) :
    List.Forall₂ (LayOk W I τ.box ω ℓ u) ls (laysT ℓ τ.box ls).val ∧ (laysT ℓ τ.box ls).cost + (2 * L W.n + 1) ≤ recC W.n ω * (τ.size + τ.points / ℓ) := by
  obtain ⟨lf, l1, lω, lg, -, -⟩ := g.high ls hb
  have sep : τ.box.X₁ < τ.box.C₀ := by have := g.kind; rw [lf] at this; simpa using this
  obtain ⟨Λ, ⟨h1, -⟩, h2⟩ := g.thin ls hb
  obtain ⟨a, c⟩ := lays_ok hW hI g.box sep hω hℓ h1 ls fun l hl => ⟨LayerView.Good.piv (lg l hl), h2 l hl, (lg l hl).fst.old, (lg l hl).snd.old⟩
  constructor
  · have a' : List.Forall₂ (fun l b => l ∈ ls ∧ (b.1 = l ∧ (ℓ < l.ps.size → Curve.Rates.Built (geoOf τ.box l.W) (ht l) (l.at_ W I u).fl (l.at_ W I u).sl W.n b.2.m b.2.low b.2.up))) ls (laysT ℓ τ.box ls).val :=
      List.forall₂_and_left _ _ |>.2 ⟨fun _ h => h, a⟩
    refine Forall₂.map_self (fun l b h => ?_) a'
    obtain ⟨hl, e, s⟩ := h
    exact ⟨by rw [e], by rw [e]; exact (lg l hl).fst.old, by rw [e]; exact (lg l hl).snd.old, s⟩
  · have sz := g.size.1
    unfold TermView.count at sz
    rw [hb] at sz
    simp only at sz
    obtain ⟨q, hq⟩ : ∃ q, q = τ.points / ℓ := ⟨_, rfl⟩
    rw [← hq] at c ⊢
    obtain ⟨y, hy⟩ : ∃ y, y = (ls.map fun l => l.ps.size).sum := ⟨_, rfl⟩
    rw [← hy] at c sz
    have s1 : 1 ≤ τ.size + q := by omega
    have h3 : ls.length * (ω * q + ω + 2) + y ≤ (ω * (2 * ω + 2) + 1) * (τ.size + q) := by
      calc _ ≤ ω * (ω * q + ω + 2) + τ.size := Nat.add_le_add (Nat.mul_le_mul_right _ lω) (by omega)
        _ ≤ ω * (ω * (τ.size + q) + ω * (τ.size + q) + 2 * (τ.size + q)) + (τ.size + q) := by
          refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_right _ s1)) (by omega))) (by omega)
        _ = _ := by ring
    calc _ ≤ (selU W.n ω + 1) * ((ω * (2 * ω + 2) + 1) * (τ.size + q)) + 1 * (2 * L W.n + 2) := by have := Nat.mul_le_mul_left (selU W.n ω + 1) h3; omega
      _ ≤ (selU W.n ω + 1) * ((ω * (2 * ω + 2) + 1) * (τ.size + q)) + (τ.size + q) * (2 * L W.n + 2) := Nat.add_le_add_left (Nat.mul_le_mul_right _ s1) _
      _ = _ := by unfold recC; ring

theorem LayOk.other {l l' : LayerView} {u₀ : ℕ} {b' : LayerView × Selector} (h : LayOk W I t ω ℓ u₀ l b') (e : l'.ps = l.ps) : LayOk W I t ω ℓ u₀ l' b' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.trans e.symm, ?_, ?_, ?_⟩
  · rw [W_eq e, at_eq e]; exact h2
  · rw [W_eq e, at_eq e]; exact h3
  · rw [W_eq e, at_eq e, e]
    have : ht l' = ht l := by funext p; unfold ht; rw [mk_eq e]
    rw [this]; exact h4

theorem lays_other {u₀ : ℕ} : ∀ {ls ls' : List LayerView} {bs : List (LayerView × Selector)}, List.Forall₂ (LayOk W I t ω ℓ u₀) ls bs → ls'.map LayerView.ps = ls.map LayerView.ps → List.Forall₂ (LayOk W I t ω ℓ u₀) ls' bs
  | _, [], _, .nil, _ => .nil
  | _, l' :: ls', _, .cons a h, e => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    exact .cons (a.other e1) (lays_other h e2)

/-- **An event** changes no pivots. -/
theorem RecOk.stays {ls ls' : List LayerView} {bs : List (LayerView × Selector)} {Hs : List (List LayerView)} (h : RecOk W I t ω ℓ v u ls bs Hs) (e : ls'.map LayerView.ps = ls.map LayerView.ps) : RecOk W I t ω ℓ v u ls' bs Hs := by
  obtain ⟨u₀, h1, h2, h3⟩ := h
  exact ⟨u₀, h1, lays_other h2 e, by rw [e]; exact h3⟩

theorem seen_le (x y : ℤ) : seen W I u D x y ≤ D - u := by
  unfold seen Place.own PaperText.Below.evsAt
  refine (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans ?_)
  split_ifs <;> simp <;> omega

/-- The layers after `finish` are a complete period. -/
theorem dones (hf : fin) (g : τ.Good W I u D ω κ cφ cρ fin) {ls : List LayerView} (hb : τ.body = .high ls) : ∀ l ∈ ls, Done W I τ.box ω u D l := fun l hl => by
  have := (g.high ls hb).2.2.2.1 l hl
  rw [eq_true hf] at this
  exact done_of this (seen_le _ _)

/-- **One more complete period.** -/
theorem RecOk.push {ls : List LayerView} {bs : List (LayerView × Selector)} {Hs : List (List LayerView)} (h : RecOk W I τ.box ω ℓ v u ls bs Hs) (hD : u < D) (hf : fin) (g : τ.Good W I u D ω κ cφ cρ fin)
    (hb : τ.body = .high ls) : RecOk W I τ.box ω ℓ v D ls bs (ls :: Hs) := by
  obtain ⟨u₀, h1, h2, h3⟩ := h
  exact ⟨u₀, h1, h2, .cons h3 hD rfl (dones hf g hb)⟩

theorem RecOk.begin {ls : List LayerView} {bs : List (LayerView × Selector)} (h : List.Forall₂ (LayOk W I t ω ℓ u) ls bs) (hv : v ≤ u) : RecOk W I t ω ℓ v u ls bs [] := ⟨u, hv, h, .nil⟩

/-- A term that stays and is high was high. -/
theorem stays_high {τ₀ : TermView} (s : Stays τ₀ τ) {ls : List LayerView} (hb : τ.body = .high ls) : τ.box = τ₀.box ∧ ∃ ls₀, τ₀.body = .high ls₀ ∧ ls.map LayerView.ps = ls₀.map LayerView.ps := by
  obtain ⟨h1, -, -, -, h2⟩ := s
  refine ⟨h1, ?_⟩
  rw [hb] at h2
  rcases h : τ₀.body with s | ls₀
  · rw [h] at h2; exact h2.elim
  · rw [h] at h2; exact ⟨ls₀, rfl, h2⟩

end RangeLIS.Short.Query
