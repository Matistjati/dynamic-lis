import RangeLIS.Short.LegParts

/-!
# Short proof, leg calculations, 13: the desk of a leg calculation through all commands

**Paper:** *Event* and *Save* for one leg calculation, `lem:advance`, `lem:cold-desk`.

`Laws`: the clauses of `LegKit.Ok` for one `b` and one exponent `a` of the views.  `Keep k st`: after `k` commands, `st` is the desk of the last save with all present terms; after `finish` it belongs already to the present date, for all later views (line 5 comes after line 4), and the last profiles have a finished helper.
**`keep_born`**, **`keep_step`**: the program `coldsT`, and `advance` at `finish`, keep this, and the time.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (Path full)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

/-- The events of slabs, between any dates. -/
theorem slabs_own (W : Truth) (g : Bool) (d e : ℤ) (D₀ u D : ℕ) : Curve.Pass.Slabs fun x y => ((⟨g, x, y, d, e, D₀⟩ : Place).own W u D).length := by
  have := Curve.Ind.locs_add W g d e u D
  exact this

/-- A calculation until an earlier date. -/
theorem calc_until {Q : Calc} {W : Truth} {now D : ℕ} (h : Q.Ok W now) (h1 : Q.I.D₀ ≤ D) (h2 : D ≤ now) : Q.Ok W D where
  place := ⟨h.place.1, h1, h2.trans h.place.2.2⟩
  cuts := h.cuts
  suffix := h.suffix
  pass D' a c := h.pass D' a (c.trans h2)
  rise D' a c := h.rise D' a (c.trans h2)
  event D' a c := h.event D' a (c.trans_le h2)
  grow D' a c := h.grow D' a (c.trans h2)
  site D' a c := h.site D' a (c.trans h2)

/-- The clauses of `LegKit.Ok`. -/
structure Laws (kit : LegKit) (b a₀ a a' : ℕ) (Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop) : Prop where
  desk : ∀ C W u G T s, Inv C W u G T s → ReadsAt C W G u W.n (L W.n ^ a) → (∀ f j, 1 ≤ f → f ≤ C.t → ((G f).term j).val ≠ none → T f j) → (kit.desk s G).Good C W u (L W.n ^ a') G
  prof : ∀ C W u G T s, Inv C W u G T s → ((kit.desk s G).prof C.t).Reads (C.shape C.I C.t) (C.F u C.t) (L W.n ^ a₀)
  weak : ∀ C W u G G' T T' s, Inv C W u G T s → Follows C G G' T' → (∀ f j, T' f j → T f j) → Inv C W u G' T' s
  birth : ∀ C W now trans src i₀ G, W.Ok b → 2 ^ 64 ≤ W.n → C.Ok W now → C.toCalcData.CutsOk C.I → OfKind C W trans src i₀ → src.length ≤ W.n → C.t ≤ W.n →
    let r := kit.birth W.n trans C.toCalcData C.I (ptsOf W C.I C.I.D₀) src i₀
    Inv C W C.I.D₀ G (fun _ _ => False) r.val ∧ r.cost ≤ L W.n ^ a' * (1 + C.t + (C.I.pop W C.I.D₀).card + src.length)
  cold : ∀ C W u G T s f j τ, Inv C W u G T s → W.Ok b → 2 ^ 64 ≤ W.n → ReadsAt C W G u W.n (L W.n ^ a) → 1 ≤ f → f ≤ C.t → ((G f).term j).val = some τ → Fresh W (C.slab C.I f) u τ →
    let r := kit.cold W.n s C.toCalcData C.I f j τ
    Inv C W u G (fun f' j' => T f' j' ∨ f' = f ∧ j' = j) r.val ∧ r.cost ≤ L W.n ^ a' * (1 + τ.size + τ.points)
  advance : ∀ C W u D X s src trans v i₀, let k := (C.I.own W u D).length; let ω := L W.n ^ a
    Inv C W u X.group (fun f j => ((X.group f).term j).val ≠ none) s → W.Ok b → 2 ^ 64 ≤ W.n → C.Ok W D → C.I.D₀ ≤ u → u ≤ D → 1 ≤ k → OfKind C W trans v i₀ → trans = false → v.length ≤ W.n →
      X.Good C W u D ω ω ω ω True src → C.t ≤ W.n → Path (C.shape C.I C.t) k (C.F u C.t) (C.F D C.t) →
      let r := kit.advance W.n s C.toCalcData C.I X k
      (∀ G' T, Follows C X.group G' T → (∀ f j, T f j → ((X.group f).term j).val ≠ none) → Inv C W D G' T r.val) ∧
      (kit.last r.val).Good (C.shape C.I C.t) (C.F u C.t) (C.F D C.t) k (L W.n ^ a₀) (L W.n ^ a₀) (L W.n ^ a₀ * k) (L W.n ^ a₀ * k) True ∧
      r.cost ≤ L W.n ^ a' * ((1 + v.length) * (C.t * k) + layerSum C X.group)

theorem laws_of (kit : LegKit) (h : kit.Ok) (b : ℕ) : ∃ a₀, ∀ a, ∃ a', a₀ ≤ a' ∧ ∃ Inv, Laws kit b a₀ a a' Inv := by
  obtain ⟨a₀, h⟩ := h b
  refine ⟨a₀, fun a => ?_⟩
  obtain ⟨a', h0, Inv, h1, h2, h3, h4, h5, h6⟩ := h a
  exact ⟨a', h0, Inv, h1, h2, h3, h4, h5, h6⟩

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {K h k b a₀ a a' : ℕ} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {kit : LegKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop}

/-- The prepared terms: all that are there, in the groups `1 … t`. -/
def full_ (A : GMaker) (W : Truth) (r : Life) (C : CalcData) (leg : Bool) (k f j : ℕ) : Prop := 1 ≤ f ∧ f ≤ C.t ∧ names A W r C leg k f j

/-- **The desk after `k` commands.** -/
structure Keep (kit : LegKit) (Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop) (a₀ : ℕ) (W : Truth) (r : Life) (A : GMaker) (C : CalcData) (k : ℕ) (st : kit.St) : Prop where
  calm : ¬ r.fin k → Inv (legQ W r C) W (r.saved k) (raw A W r C true k) (full_ A W r C true k) st
  done : r.fin k → (∀ G' T, Follows (legQ W r C) (raw A W r C true k) G' T → (∀ f j, T f j → full_ A W r C true k f j) → Inv (legQ W r C) W (r.date k) G' T st) ∧
    (kit.last st).Good (C.shape r.G.I C.t) ((legQ W r C).F (r.saved k) C.t) ((legQ W r C).F (r.date k) C.t) (unsaved W r k) (L W.n ^ a₀) (L W.n ^ a₀) (L W.n ^ a₀ * unsaved W r k) (L W.n ^ a₀ * unsaved W r k) True

/-- What is fixed for one leg calculation. -/
structure LegCtx (kit : LegKit) (Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop) (b a₀ a a' : ℕ) (W : Truth) (r : Life) (E : Env) (A : GMaker) (K h : ℕ) (C : CalcData) (Zs : List (List PaperText.Below.Pt)) : Prop where
  laws : Laws kit b a₀ a a' Inv
  hW : W.Ok b
  big : 2 ^ 64 ≤ W.n
  ne : r.G.src ≠ []
  X : Here W r E A (L W.n ^ a) K h C Zs (r.G.i₀ + r.G.src.length - 1) true
  ok : (legQ W r C).Ok W r.now
  start : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → ∀ f < C.t, ∀ i z, (C.newShape r.G.I (f + 1)).Feas i z →
    (legQ W r C).F D (f + 1) i z = Curve.legSecond (ptsOf W (C.slab r.G.I (f + 1)) D) (C.cut (f + 1)) (source' r.G.src r.G.i₀) (Om W.n) i z
  few : r.G.src.length ≤ W.n ∧ C.t ≤ W.n

namespace LegCtx
variable (Y : LegCtx kit Inv b a₀ a a' W r E A K h C Zs)
include Y

theorem mono {u : ℕ} {G : ℕ → GView} (T T' : ℕ → ℕ → Prop) (s : kit.St) (h : Inv (legQ W r C) W u G T s) (i : ∀ f j, T' f j → T f j) : Inv (legQ W r C) W u G T' s :=
  Y.laws.weak _ _ _ _ _ _ _ _ h (fun f _ _ j _ τ q => ⟨τ, q, stays_refl τ⟩) i

/-- Line 6 for the views after `k` commands. -/
theorem colds (hk : k ≤ r.cs.length) (fresh : ∀ f j τ, 1 ≤ f → f ≤ C.t → news A W r C true k f j → ((raw A W r C true k f).term j).val = some τ → Fresh W (C.slab r.G.I f) (r.saved k) τ)
    {T : ℕ → ℕ → Prop} {s : kit.St} (h : Inv (legQ W r C) W (r.saved k) (raw A W r C true k) T s) (hT : ∀ f j, 1 ≤ f → f ≤ C.t → names A W r C true k f j → ¬ news A W r C true k f j → T f j) :
    let x := coldsT (fun s f j τ => kit.cold W.n s C r.G.I f j τ) 1 (fan A W r C true k) s
    Inv (legQ W r C) W (r.saved k) (raw A W r C true k) (full_ A W r C true k) x.val ∧ x.cost ≤ 1 + ((fan A W r C true k).map (coldPrice (L W.n ^ a') (L W.n ^ a))).sum :=
  Y.X.colds_here (Q := legQ W r C) rfl rfl hk (fun T s f j τ i h1 h2 q n => Y.laws.cold (legQ W r C) W _ _ T s f j τ i Y.hW Y.big (Y.X.raw_reads rfl rfl hk) h1 h2 q (fresh f j τ h1 h2 n q)) Y.mono h hT

/-- **The first desk.** -/
theorem keep_born : let s := kit.birth W.n false C r.G.I (ptsOf W r.G.I r.G.I.D₀) r.G.src r.G.i₀
    let x := coldsT (fun s f j τ => kit.cold W.n s C r.G.I f j τ) 1 (fan A W r C true 0) s.val
    Keep kit Inv a₀ W r A C 0 x.val ∧ s.cost + x.cost ≤ L W.n ^ a' * (1 + C.t + r.G.Z.length + r.G.src.length) + (1 + ((fan A W r C true 0).map (coldPrice (L W.n ^ a') (L W.n ^ a))).sum) := by
  intro s x
  obtain ⟨i, c⟩ := Y.laws.birth (legQ W r C) W r.now false r.G.src r.G.i₀ (raw A W r C true 0) Y.hW Y.big Y.ok Y.X.H.cuts (leg_kind Y.X.R.right Y.ne Y.X.H) Y.few.1 Y.few.2
  obtain ⟨i', c'⟩ := Y.colds (k := 0) (Nat.zero_le _) (fun f j τ h1 h2 _ q => (Y.X.raw_first h1 h2 q).1) i (fun f j h1 h2 n m => by
    obtain ⟨τ, q⟩ := Option.ne_none_iff_exists'.1 n
    exact m (Y.X.raw_first h1 h2 q).2)
  have z : r.G.Z.length = (r.G.I.pop W r.G.I.D₀).card := by rw [Y.X.R.right.list, Clock.pts_len]
  refine ⟨⟨fun _ => i', fun q => (by obtain ⟨_, q⟩ := q; simp at q)⟩, Nat.add_le_add ?_ c'⟩
  rw [z]; exact c

/-- The time of `advance`: `(1 + p) t k` and the marked layers. -/
def advTime (W : Truth) (r : Life) (C : CalcData) (a : ℕ) (e : ℕ) : ℕ := (1 + r.G.src.length) * (C.t * e) + e * (L W.n ^ a * L W.n ^ a) * (1 + L W.n ^ a * (L W.n ^ a * r.G.N.S))

/-- **The marked layers of all groups.** -/
theorem layers (hk : k ≤ r.cs.length) : layerSum (legQ W r C) (viewAt (fan A W r C true k).toArray) ≤ unsaved W r k * (L W.n ^ a * L W.n ^ a) * (1 + L W.n ^ a * (L W.n ^ a * r.G.N.S)) := by
  classical
  have one : ∀ f ∈ Finset.range C.t, (((viewAt (fan A W r C true k).toArray (f + 1)).marked.val.map fun j => ((((viewAt (fan A W r C true k).toArray (f + 1)).term j).val.map TermView.count).getD 0)).sum) ≤
      ((C.slab r.G.I (f + 1)).own W (r.saved k) (r.date k)).length * (L W.n ^ a * L W.n ^ a) * (1 + L W.n ^ a * (L W.n ^ a * r.G.N.S)) := fun f hf => by
    have hf := Finset.mem_range.1 hf
    refine layer_few (Y.X.view_good hk (Nat.succ_pos f) hf) fun j τ ls q e l m => ?_
    rw [fan_view (Nat.succ_pos f) hf] at q
    obtain ⟨τ₀, q1, q2⟩ := seat_term q
    obtain ⟨Lf, cp⟩ := (Y.X.I f hf).life hk
    have nr := Y.X.A.narrow W _ Lf cp _ le_rfl j τ₀
    have q1 : ((A.view (seatAt A W r (partG W r C true f) (ids A W r C true f) k).s).term j).val = some τ₀ := q1
    rw [(seatAt_play (A := A) (W := W) (r := r) (G := partG W r C true f) (js := ids A W r C true f) (k := k)).2] at q1
    have N : (partLife W r (partG W r C true f) k).G.N = r.G.N := by show (partG W r C true f).N = _; rw [partG_eq]
    rw [N] at nr
    rcases q2 with rfl | rfl
    · exact nr ls q1 e l m
    · obtain ⟨box, leaf, body, rows, size, points⟩ := τ₀
      cases body with
      | ord s => cases e
      | high ls₀ =>
        have e : ls₀.map (fun l => (⟨l.ps, l.fst.still, l.snd.still⟩ : LayerView)) = ls := Body.high.inj e
        rw [← e] at m
        obtain ⟨l₀, m0, rfl⟩ := List.mem_map.1 m
        exact nr ls₀ q1 rfl l₀ m0
  unfold layerSum
  have sh : ∀ φ : ℕ → ℕ, ∑ f ∈ Finset.Icc 1 C.t, φ f = ∑ f ∈ Finset.range C.t, φ (f + 1) := fun φ => by
    rw [Finset.sum_bij (fun f _ => f - 1) (t := Finset.range C.t) (g := fun f => φ (f + 1))]
    · intro f hf; have := Finset.mem_Icc.1 hf; exact Finset.mem_range.2 (by omega)
    · intro f hf f' hf' e; have := Finset.mem_Icc.1 hf; have := Finset.mem_Icc.1 hf'; omega
    · intro f hf; have := Finset.mem_range.1 hf; exact ⟨f + 1, Finset.mem_Icc.2 (by omega), by omega⟩
    · intro f hf; have := Finset.mem_Icc.1 hf; rw [Nat.sub_add_cancel this.1]
  refine (sh _).trans_le ((Finset.sum_le_sum one).trans ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  exact slab_sum (φ := fun x y => ((⟨r.G.I.g, x, y, r.G.I.d, r.G.I.e, r.G.I.D₀⟩ : Place).own W (r.saved k) (r.date k)).length) (slabs_own W r.G.I.g r.G.I.d r.G.I.e r.G.I.D₀ (r.saved k) (r.date k)) Y.X.H.cuts

/-- **One command.** -/
theorem keep_step {c : ℕ × Cmd} (hc : r.cs[k]? = some c) {st : kit.St} (S : Keep kit Inv a₀ W r A C k st) :
    let x := coldsT (fun s f j τ => kit.cold W.n s C r.G.I f j τ) 1 (fan A W r C true (k + 1)) st
    x.cost ≤ 1 + ((fan A W r C true (k + 1)).map (coldPrice (L W.n ^ a') (L W.n ^ a))).sum ∧
      (c.2 = .finish → let y := kit.advance W.n x.val C r.G.I (partsOf (fan A W r C true (k + 1)).toArray) (unsaved W r k)
        Keep kit Inv a₀ W r A C (k + 1) y.val ∧ y.cost ≤ L W.n ^ a' * advTime W r C a (unsaved W r k)) ∧
      (c.2 ≠ .finish → Keep kit Inv a₀ W r A C (k + 1) x.val) := by
  classical
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  have fs := Clock.fin_succ hc
  have ss := Clock.saved_succ hc
  have fn := Clock.fin_next Y.X.R.right hc
  have fl := Y.X.raw_follow (Q := legQ W r C) rfl hc
  -- the desk for the new views, before the preparations
  have I0 : Inv (legQ W r C) W (r.saved (k + 1)) (raw A W r C true (k + 1)) (fun f j => 1 ≤ f ∧ f ≤ C.t ∧ names A W r C true (k + 1) f j ∧ ¬ news A W r C true (k + 1) f j) st := by
    have sub : ∀ f j, (1 ≤ f ∧ f ≤ C.t ∧ names A W r C true (k + 1) f j ∧ ¬ news A W r C true (k + 1) f j) → full_ A W r C true k f j := fun f j ⟨h1, h2, h3, h4⟩ => by
      obtain ⟨τ, q⟩ := Option.ne_none_iff_exists'.1 h3
      obtain ⟨τ₀, q', -⟩ := fl f h1 h2 j ⟨h3, h4⟩ τ q
      exact ⟨h1, h2, by unfold names; rw [q']; exact Option.some_ne_none _⟩
    have fl' : Follows (legQ W r C) (raw A W r C true k) (raw A W r C true (k + 1)) (fun f j => 1 ≤ f ∧ f ≤ C.t ∧ names A W r C true (k + 1) f j ∧ ¬ news A W r C true (k + 1) f j) := fun f h1 h2 j t => fl f h1 h2 j t.2.2
    by_cases f0 : r.fin k
    · obtain rfl := fn.1 f0
      rw [show r.saved (k + 1) = r.date k from ss]
      exact (S.done f0).1 _ _ fl' sub
    · have : r.saved (k + 1) = r.saved k := by
        rw [ss, ite_eq_right]; intro q
        obtain ⟨D, c⟩ := c
        cases c with
        | event v => cases q
        | finish => cases q
        | renew => exact f0 (fn.2 rfl).1
      rw [this]
      exact Y.laws.weak _ _ _ _ _ _ _ _ (S.calm f0) fl' sub
  obtain ⟨I1, I2⟩ := Y.colds (k := k + 1) hk (fun f j τ h1 h2 n q => Y.X.raw_new hc h1 h2 n q) I0 fun f j h1 h2 n m => ⟨h1, h2, n, m⟩
  refine ⟨I2, ?_⟩
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have f1 : r.fin (k + 1) := fs.2 e
    have ct := (counts Y.X.R.right (k := k + 1) hk).2.2
    have sv := saved_le Y.X.R.right (k := k + 1) hk
    have dn := (Clock.date_now Y.X.R.right (k := k + 1) hk).2
    have same : unsaved W r (k + 1) = unsaved W r k := by
      have := unsaved_succ Y.X.R.right hc
      unfold unsaved at this ⊢
      rw [ss, Clock.date_succ hc, ite_eq_right (by rw [e]; simp [Cmd.isRenew]), this, e]; rfl
    have pos : 1 ≤ unsaved W r (k + 1) := by
      obtain ⟨D, c⟩ := c
      obtain rfl : c = .finish := e
      have := (Y.X.R.right.finish k D hc).1
      have e' := unsaved_succ Y.X.R.right hc
      rw [same]
      have e' : (r.G.I.own W (r.saved k) D).length = unsaved W r k := by simpa [Cmd.event?] using e'
      omega
    have okD : (legQ W r C).Ok W (r.date (k + 1)) := calc_until Y.ok (sv.1.trans sv.2) dn
    have P := leg_parts Y.hW Y.ne Y.X (k := k + 1) hk Y.ok Y.start
    simp only [f1, ite_true] at P
    have fv := Here.view_follow (A := A) (W := W) (r := r) (leg := true) (k := k + 1) (Q := legQ W r C) (C := C) rfl
    have I3 : Inv (legQ W r C) W (r.saved (k + 1)) (partsOf (fan A W r C true (k + 1)).toArray).group (fun f j => (((partsOf (fan A W r C true (k + 1)).toArray).group f).term j).val ≠ none) _ :=
      Y.laws.weak _ _ _ _ _ _ _ _ I1 (fv _) fun f j q => by
        obtain ⟨h1, h2⟩ := fan_out q
        exact ⟨h1, h2, (Here.view_names h1 h2 j).1 q⟩
    obtain ⟨J1, J2, J3⟩ := Y.laws.advance (legQ W r C) W (r.saved (k + 1)) (r.date (k + 1)) _ _ _ false r.G.src r.G.i₀ I3 Y.hW Y.big okD sv.1 sv.2 pos (leg_kind Y.X.R.right Y.ne Y.X.H) rfl Y.few.1 P Y.few.2
      (leg_path Y.X.R.right Y.hW Y.ne Y.X.H sv.2)
    have J1 := J1
    have ke : ((legQ W r C).I.own W (r.saved (k + 1)) (r.date (k + 1))).length = unsaved W r k := same
    rw [ke] at J1 J2 J3
    refine ⟨⟨fun q => absurd f1 q, fun _ => ⟨fun G' T F i => J1 G' T ?_ ?_, by rw [same]; exact J2⟩⟩, J3.trans (Nat.mul_le_mul_left _ ?_)⟩
    · exact Here.view_unfollow rfl F
    · intro f j t
      obtain ⟨h1, h2, h3⟩ := i f j t
      exact (Here.view_names h1 h2 j).2 h3
    · unfold advTime
      refine Nat.add_le_add_left ?_ _
      have := Y.layers (k := k + 1) hk
      rw [same] at this; exact this
  · exact ⟨fun _ => I1, fun q => absurd (fs.1 q) e⟩

end LegCtx

end RangeLIS.Short
