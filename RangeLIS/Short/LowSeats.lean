import RangeLIS.Short.LowDivider
import RangeLIS.Short.LegKeep

/-!
# Short proof, low calculations, 4: the groups and the desk between two sweeps

**Paper:** `lem:cold-desk`: "a unit that is suspended in the middle of a period leaves one new ordinary term, also in a low calculation".

* `raw_plain`: the terms that an event has made are ordinary;
* `LowLaws`: `LowKit.Ok` with names;
* **`cold_event`**: after an event the desk is right for the new views, and the old scores have not changed.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (full Rect rectSum)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {ω K h k b : ℕ} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {i₁ : ℤ} {leg : Bool}

/-- **The new terms of an event are ordinary.** -/
theorem raw_plain (X : Here W r E A ω K h C Zs i₁ leg) {D : ℕ} {v : Ev} (hc : r.cs[k]? = some (D, .event v)) {f j : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ C.t) {τ : TermView} (n : news A W r C leg (k + 1) f j)
    (q : ((raw A W r C leg (k + 1) f).term j).val = some τ) : ∃ s, τ.body = .ord s := by
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  have H := X.I (f - 1) (by omega)
  obtain ⟨G, hG⟩ : ∃ G, G = partG W r C leg (f - 1) := ⟨_, rfl⟩
  obtain ⟨js, hj⟩ : ∃ js, js = ids A W r C leg (f - 1) := ⟨_, rfl⟩
  rw [← hG] at H
  have n : j ∈ (seatAt A W r G js (k + 1)).new := by rw [hG, hj]; exact n
  have q : ((A.view (seatAt A W r G js (k + 1)).s).term j).val = some τ := by rw [hG, hj]; exact q
  rcases seat_step (A := A) (W := W) (G := G) (js := js) hc with ⟨-, h2, -⟩ | ⟨c', h1', h2', h3', -⟩
  · rw [h2] at n; cases n
  · obtain ⟨Lf, Cp⟩ := H.life (k := k + 1) hk
    -- the command for the part is an event, too
    have ev : ∃ w, c' = .event w := by
      have := h1'
      rw [partCs_succ hc] at this
      have this := List.append_cancel_left this
      unfold thin at this
      split at this
      · rename_i w _
        have e := (List.cons.inj this).1
        exact ⟨w, (Prod.mk.inj e).2.symm⟩
      · cases this
    obtain ⟨w, rfl⟩ := ev
    have get : (partLife W r G (k + 1)).cs[(partCs W r G k).length]? = some (D, .event w) := by
      show (partCs W r G (k + 1))[_]? = _
      rw [h1']; simp
    have pl := X.A.plain W _ Lf Cp _ _ _ get
    have xs : (partLife W r G (k + 1)).gplay A (partCs W r G k).length = (seatAt A W r G js k).s := by
      rw [show (seatAt A W r G js k).s = _ from seatAt_play.2]
      show (⟨G, partCs W r G (k + 1), r.date (k + 1)⟩ : Life).gplay A _ = (⟨G, partCs W r G k, r.date k⟩ : Life).gplay A _
      rw [h1']; exact gplay_append A G _ _ _ _ _ le_rfl
    have ys : (partLife W r G (k + 1)).gplay A ((partCs W r G k).length + 1) = (seatAt A W r G js (k + 1)).s := by
      rw [show (seatAt A W r G js (k + 1)).s = _ from seatAt_play.2, h1', List.length_append]; rfl
    rw [xs, ys] at pl
    exact pl j (by rw [h3'] at n; exact n) τ q

variable {kit : LowKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop} {a₀ a a' : ℕ}

/-- `LowKit.Ok` with names. -/
structure LowLaws (kit : LowKit) (b a₀ a a' : ℕ) (Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop) : Prop where
  desk : ∀ C W u G T s, Inv C W u G T s → ReadsAt C W G u W.n (L W.n ^ a) → (∀ f j, 1 ≤ f → f ≤ C.t → ((G f).term j).val ≠ none → T f j) → (kit.desk s G).Good C W u (L W.n ^ a') G
  weak : ∀ C W u G G' T T' s, Inv C W u G T s → Follows C G G' T' → (∀ f j, T' f j → T f j) → Inv C W u G' T' s
  cold : ∀ C W u G T s f j τ, Inv C W u G T s → W.Ok b → 2 ^ 64 ≤ W.n → ReadsAt C W G u W.n (L W.n ^ a) → C.t ≤ W.n → 1 ≤ f → f ≤ C.t → ((G f).term j).val = some τ → (∃ x, τ.body = .ord x) → Fresh W (C.slab C.I f) u τ →
    let r := kit.cold W.n s C.toCalcData C.I f j τ
    Inv C W u G (fun f' j' => T f' j' ∨ f' = f ∧ j' = j) r.val ∧ (kit.read r.val = kit.read s ∧ kit.rects r.val = kit.rects s) ∧ r.cost ≤ L W.n ^ a' * (1 + τ.size + τ.points)
  sweep : ∀ (W : Truth) (I : Place) (Cd : CalcData) (μ : ℤ) (u V : ℕ) (dv : ℤ → Steps ℤ) (G : ℕ → GView), let C := lowCalc W I Cd μ
    W.Ok b → 2 ^ 64 ≤ W.n → C.t ≤ W.n → C.Ok W u → I.d < μ → μ ≤ I.e → Cd.AllFirst I.d μ → I.D₀ ≤ u → ReadsAt C W G u W.n (L W.n ^ a) → (∀ x, I.d ≤ x → x ≤ μ → (dv x).val = dividerAt W I μ u x ∧ (dv x).cost ≤ L W.n ^ a) → transAt W I u I.d I.e ≤ V →
    let S := full I.d (μ - 1) μ I.e
    let r := kit.sweep W.n Cd I μ dv G
    Inv C W u G (fun f j => ((G f).term j).val ≠ none) r.val ∧
      (kit.read r.val).Reads S (transAt W I u) (L W.n ^ a₀) ∧
      ((kit.rects r.val).length ≤ 2 * V + 1 ∧ (∀ x ∈ kit.rects r.val, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ ∀ x z, S.Feas x z → rectSum (kit.rects r.val) x z = transAt W I u x z) ∧
      r.cost ≤ L W.n ^ a' * (viewSum C G + (1 + C.t) * (1 + V))

theorem low_laws (kit : LowKit) (h : kit.Ok) (b : ℕ) : ∃ a₀, ∀ a, ∃ a', a₀ ≤ a' ∧ ∃ Inv, LowLaws kit b a₀ a a' Inv := by
  obtain ⟨a₀, h⟩ := h b
  refine ⟨a₀, fun a => ?_⟩
  obtain ⟨a', l, Inv, h1, h2, h3, h4⟩ := h a
  exact ⟨a', l, Inv, h1, h2, h3, h4⟩

/-- **The desk after an event.**  `r` is the life of the parts. -/
theorem cold_event (Y : LowLaws kit b a₀ a a' Inv) (hW : W.Ok b) (big : 2 ^ 64 ≤ W.n) (X : Here W r E A (L W.n ^ a) K h C Zs i₁ leg) (few : C.t ≤ W.n) {Q : Calc} (e : Q.toCalcData = C) (e' : Q.I = r.G.I)
    {D : ℕ} {v : Ev} (hc : r.cs[k]? = some (D, .event v)) {st : kit.St} (I : Inv Q W (r.saved k) (raw A W r C leg k) (full_ A W r C leg k) st) :
    let x := coldsT (fun s f j τ => kit.cold W.n s C r.G.I f j τ) 1 (fan A W r C leg (k + 1)) st
    (Inv Q W (r.saved (k + 1)) (raw A W r C leg (k + 1)) (full_ A W r C leg (k + 1)) x.val ∧ kit.read x.val = kit.read st ∧ kit.rects x.val = kit.rects st) ∧
      x.cost ≤ 1 + ((fan A W r C leg (k + 1)).map (coldPrice (L W.n ^ a') (L W.n ^ a))).sum := by
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  have sv : r.saved (k + 1) = r.saved k := by rw [Clock.saved_succ hc]; rfl
  have fl := X.raw_follow (Q := Q) e hc
  have I0 : Inv Q W (r.saved (k + 1)) (raw A W r C leg (k + 1)) (fun f j => 1 ≤ f ∧ f ≤ C.t ∧ names A W r C leg (k + 1) f j ∧ ¬ news A W r C leg (k + 1) f j) st := by
    rw [sv]
    refine Y.weak _ _ _ _ _ _ _ _ I (fun f h1 h2 j t => fl f h1 h2 j t.2.2) fun f j ⟨h1, h2, h3, h4⟩ => ?_
    obtain ⟨τ, q⟩ := Option.ne_none_iff_exists'.1 h3
    obtain ⟨τ₀, q', -⟩ := fl f h1 (by rw [e]; exact h2) j ⟨h3, h4⟩ τ q
    exact ⟨h1, h2, by unfold names; rw [q']; exact Option.some_ne_none _⟩
  have key := X.colds_here (k := k + 1) (cold := fun s f j τ => kit.cold W.n s C r.G.I f j τ) (Iv := fun T s => Inv Q W (r.saved (k + 1)) (raw A W r C leg (k + 1)) T s ∧ kit.read s = kit.read st ∧ kit.rects s = kit.rects st) (c := L W.n ^ a') e e' hk
    (fun T s f j τ i h1 h2 q n => by
      subst e
      have := Y.cold Q W _ _ T s f j τ i.1 hW big (X.raw_reads rfl e' hk) few h1 h2 q (raw_plain X hc h1 h2 n q) (by rw [e']; exact X.raw_new hc h1 h2 n q)
      rw [e'] at this
      exact ⟨⟨this.1, this.2.1.1.trans i.2.1, this.2.1.2.trans i.2.2⟩, this.2.2⟩)
    (fun T T' s i t => ⟨Y.weak _ _ _ _ _ _ _ _ i.1 (fun f _ _ j _ τ q => ⟨τ, q, stays_refl τ⟩) t, i.2⟩) ⟨I0, rfl, rfl⟩ (fun f j h1 h2 n m => ⟨h1, h2, n, m⟩)
  exact key

end RangeLIS.Short.LowT
