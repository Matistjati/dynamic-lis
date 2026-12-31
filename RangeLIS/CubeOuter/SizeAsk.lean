module

public import RangeLIS.CubeOuter.SizeCube

/-!
# The numbers that a question to a block makes

A probe of a block adds a value of the profile that enters and values that the indices return, and compares. These numbers are not stored. They are
bounded here **from a bound `C` for what an index returns** (`LegsSay`, `ShortSay`), which belongs to the files of `CubeBlock/` and is not proved in these
files. `D` bounds the profile that is read; in the chain it is a tree of tails, and `D = 2 b + 1` (`readS_small`).

* `probe_small`: the values of a probe are at most `D + 2 C`, the ends of the interval of the winners at most `B + 1`; the same for all that is
  collected on the way (`Heard`), as each step of the loop keeps it.
* The tip that is reported with it has a window and a pivot of the block, and a weight of at most `D + 2 C`. So the walk of `Event*.lean`, which compares
  `u.W + E.half u s` with a value, meets numbers of at most `D + 3 C`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O5 (better askLayers askShort askRooms)

variable {σ τ : Type} {OL : LegOps σ} {OS : ShortOps τ} {B C D : ℤ} {d : ℤ → Steps ℤ}

/-- What a leg index returns is at most `C`, for thresholds up to `B + 1`. -/
def LegsSay (OL : LegOps σ) (B C : ℤ) (g : σ) : Prop := ∀ t i, |i| ≤ B + 1 → |(OL.readF g t i).val| ≤ C ∧ |(OL.readB g t i).val| ≤ C

def ShortSay (OS : ShortOps τ) (B C : ℤ) (g : τ) : Prop := ∀ i j, |i| ≤ B + 1 → |j| ≤ B + 1 → |(OS.read g i j).val| ≤ C

/-- The numbers of an answer. -/
def foundFine (B V : ℤ) (f : Found) : Prop := |f.value| ≤ V ∧ |f.lo| ≤ B + 1 ∧ |f.hi| ≤ B + 1

theorem foundFine.mono {V V' : ℤ} {f : Found} (h : foundFine B V f) (hV : V ≤ V') : foundFine B V' f := ⟨h.1.trans hV, h.2⟩

theorem readS_small {b : ℕ} {t : Ordnode ℤ} (h : Tails b t) (i : ℤ) : |(O7.readS t i).val| ≤ 2 * (b : ℤ) + 1 := by
  have e : (O7.readS t i).val = (((tset t).filter (· ≤ i)).card : ℤ) := by
    simp only [O7.readS, SqrtAlg.rankS_eq, val_bind, val_ofPair, val_pure, rankC_fst h.valid]
  have := h.size
  have c : ((tset t).filter (· ≤ i)).card ≤ Ordnode.size t := by rw [size_eq_card h.valid]; exact Finset.card_filter_le _ _
  rw [e, abs_le]; omega

/-! ### Entries of the row trees, and weights -/

/-- An answer of a row tree: a value and a row. -/
def Hit (B V : ℤ) (o : Option (ℤ × ℤ)) : Prop := ∀ x v, o = some (x, v) → |x| ≤ V ∧ |v| ≤ B

theorem merge_long {V : ℤ} {f : Found} (h : foundFine B V f) {a b : Option (ℤ × ℤ)} (ha : Hit B V a) (hb : Hit B V b) : foundFine B V (O3.merge f a b) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases a with _ | ⟨x, v⟩
  · exact ⟨h1, h2, h3⟩
  rcases b with _ | ⟨y, u⟩
  · exact ⟨h1, h2, h3⟩
  obtain ⟨a1, a2⟩ := ha x v rfl
  obtain ⟨b1, b2⟩ := hb y u rfl
  simp only [abs_le] at *
  simp only [O3.merge]
  split_ifs
  · exact ⟨abs_le.2 a1, abs_le.2 (by simp only; omega), abs_le.2 (by simp only; omega)⟩
  · exact ⟨abs_le.2 h1, abs_le.2 (by simp only; omega), abs_le.2 (by simp only; omega)⟩
  · exact ⟨abs_le.2 h1, abs_le.2 h2, abs_le.2 h3⟩

theorem merge_short {f : Found} {a b : Option (ℤ × ℤ)} : O4.merge f a b = O3.merge f a b := by cases a <;> cases b <;> rfl

theorem ask_hit {e : ℤ → ℤ → Steps (Option ℤ)} {t : RowTree} (h : rowTree B t) {V : ℤ} {j : ℤ} (he : ∀ v x, |v| ≤ B → (e v j).val = some x → |x| ≤ V)
    (tie : Bool) : Hit B V (treeOps.ask e tie t j).val := fun x v hx => by
  obtain ⟨h1, h2⟩ := ask_row tie j h x v hx
  exact ⟨he v x h1 h2, h1⟩

variable (hd : ∀ i, |(d i).val| ≤ D)

include hd in
theorem firstE_small {g : σ} (hg : LegsSay OL B C g) {ps : Array Point} {v t x : ℤ} (hv : |v| ≤ B) (h : (O3.firstE OL d g ps v t).val = some x) :
    |x| ≤ D + C := by
  simp only [O3.firstE, val_bind] at h
  split at h
  · simp at h
  · simp only [val_ite, val_bind, val_pure] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact (abs_add_le _ _).trans (add_le_add (hd _) (hg _ _ (by rw [abs_le] at *; omega)).1)

include hd in
/-- **The weight of a pivot.** -/
theorem weight_small (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) {f : Front σ RowTree} (hf : front B (LegsSay OL B C) f) (t : ℕ) :
    foundFine B (D + C) (O3.weight OL treeOps d f t).val := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  simp only [O3.weight, val_bind]
  split
  · exact ⟨abs_le.2 (by change -(D + C) ≤ 0 ∧ 0 ≤ D + C; omega), abs_le.2 (by change -(B + 1) ≤ 0 ∧ 0 ≤ B + 1; omega),
      abs_le.2 (by change -(B + 1) ≤ 0 ∧ 0 ≤ B + 1; omega)⟩
  · rename_i p hp
    have hp' := (h2 p (Array.mem_of_getElem? hp)).2
    have hit := fun {t'} (h : rowTree B t') tie => ask_hit (e := O3.firstE OL d f.legs f.ps) (V := D + C) (j := (t : ℤ)) h
      (fun v x hv hx => firstE_small hd h1 hv hx) tie
    simp only [val_bind, val_pure]
    exact merge_long (merge_long ⟨(hd _).trans (by omega), hp'.trans (by omega), hp'.trans (by omega)⟩ (hit h3 _) (hit h3 _)) (hit h4 _) (hit h4 _)

include hd in
theorem secondE_small (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) {f : Front σ RowTree} (hf : front B (LegsSay OL B C) f) {t j x : ℤ} (hj : |j| ≤ B + 1)
    (h : (O3.secondE OL treeOps d f t j).val = some x) : |x| ≤ D + 2 * C := by
  have w := (weight_small hd hB hD hC hf t.toNat).1
  simp only [O3.secondE, val_bind] at h
  split at h
  · simp at h
  · simp only [val_ite, val_bind, val_pure] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    have := (abs_add_le _ _).trans (add_le_add w (hf.1 t.toNat j hj).2)
    omega

/-! ### Probes of the parts -/

include hd in
/-- **A probe of a layer**: the answer, the number of the pivot, and its weight. -/
theorem long_small (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) {s : Layer σ RowTree} (hs : layer B (LegsSay OL B C) s) {j : ℤ} (hj : |j| ≤ B + 1)
    {f : Found} {t : ℕ} {W : ℤ} (h : (O3.probe OL treeOps d s j).val = some (f, t, W)) :
    foundFine B (D + 2 * C) f ∧ (t : ℤ) ≤ B ∧ |W| ≤ D + C := by
  have hit := fun tie => ask_hit (e := O3.secondE OL treeOps d s.front) (V := D + 2 * C) (j := j) hs.2.2.2.2.2.2
    (fun v x _ hx => secondE_small hd hB hD hC hs.1 hj hx) tie
  simp only [O3.probe, val_bind] at h
  split at h
  · rename_i a b ea eb
    obtain ⟨a1, a2⟩ := hit false a.1 a.2 ea
    simp only [val_bind, val_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have w := weight_small hd hB hD hC hs.1 a.2.toNat
    have w' := weight_small hd hB hD hC hs.1 b.2.toNat
    exact ⟨⟨a1, w.2.1, w'.2.2⟩, by rw [abs_le] at a2; omega, w.1⟩
  · simp at h

include hd in
/-- **A probe of a short window.** -/
theorem short_small (hC : 0 ≤ C) {s : ShortPart τ RowTree} (hs : shortPart B (ShortSay OS B C) s) {j : ℤ} (hj : |j| ≤ B + 1) :
    foundFine B (D + C) (O4.probe OS treeOps d s j).val := by
  have entry : ∀ v x, |v| ≤ B → (O4.entryE OS d s.s v j).val = some x → |x| ≤ D + C := fun v x hv h => by
    simp only [O4.entryE, val_bind, val_ite, val_pure] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact (abs_add_le _ _).trans (add_le_add (hd _) (hs.1 _ _ (by rw [abs_le] at *; omega) hj))
  have hit := fun {t'} (h : rowTree B t') tie => ask_hit (V := D + C) (j := j) h entry tie
  simp only [O4.probe, val_bind, val_pure, merge_short]
  exact merge_long (merge_long ⟨(hd _).trans (by omega), hj, hj⟩ (hit hs.2.2.2.2.2.1 _) (hit hs.2.2.2.2.2.1 _)) (hit hs.2.2.2.2.2.2 _)
    (hit hs.2.2.2.2.2.2 _)

/-! ### The probe of a block -/

/-- The numbers of an answer with its tip. `q` is the number of the layer. -/
def Heard (B V : ℤ) (x : Found × Option Tip) : Prop := foundFine B V x.1 ∧ ∀ u, x.2 = some u → win B u.win ∧ (u.t : ℤ) ≤ B ∧ pt B u.p ∧ |u.W| ≤ V

theorem better_small {V : ℤ} {x y : Found × Option Tip} (hx : Heard B V x) (hy : Heard B V y) : Heard B V (better x y) := by
  unfold better
  split_ifs
  · exact hy
  · exact hx
  · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hx
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := hy
    simp only [abs_le] at *
    refine ⟨⟨abs_le.2 a1, abs_le.2 (by simp only; omega), abs_le.2 (by simp only; omega)⟩, fun u hu => ?_⟩
    simp only at hu
    split at hu
    · simpa only [abs_le] using a4 u hu
    · rename_i u' e
      obtain rfl := Option.some.inj hu
      simpa only [abs_le] using b4 u' e

variable {β : Type} {M R : ℕ} {K : Kit β (Layer σ RowTree) (ShortPart τ RowTree) M R} (hL : K.long = layerOps OL treeOps)
  (hP : K.pivot = O3.pivot) (hS : K.short = shortPartOps OS treeOps)

include hd hL hP in
theorem askLayers_small (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) {j : ℤ} (hj : |j| ≤ B + 1) {w : Win} (hw : win B w) :
    ∀ (ss : List (Layer σ RowTree)) (q : ℕ) {b : Found × Option Tip}, (∀ s ∈ ss, layer B (LegsSay OL B C) s) → Heard B (D + 2 * C) b →
      Heard B (D + 2 * C) (askLayers K d j w ss q b).val
  | [], _, _, _, h => h
  | s :: ss, q, b, hs, h => by
    have h0 := hs s List.mem_cons_self
    have rest := fun s' h' => hs s' (List.mem_cons_of_mem _ h')
    simp only [askLayers, hL, val_bind]
    split
    · exact askLayers_small hB hD hC hj hw ss _ rest h
    · rename_i f t W e
      obtain ⟨g1, g2, g3⟩ := long_small hd hB hD hC h0 hj e
      simp only [hP, val_bind]
      refine askLayers_small hB hD hC hj hw ss _ rest (better_small h ⟨g1, fun u hu => ?_⟩)
      obtain rfl := Option.some.inj hu
      refine ⟨hw, g2, ?_, g3.trans (by omega)⟩
      change pt B (s.front.ps.getD t (0, 0))
      rw [Array.getD_eq_getD_getElem?]
      cases e : s.front.ps[t]? with
      | none => exact ⟨by simpa using hB, by simpa using hB⟩
      | some p => exact h0.1.2.1 p (Array.mem_of_getElem? e)

include hd hS in
theorem askShort_small (hC : 0 ≤ C) {j : ℤ} (hj : |j| ≤ B + 1) {ρ : Room (Layer σ RowTree) (ShortPart τ RowTree)}
    (hρ : room B (LegsSay OL B C) (ShortSay OS B C) ρ) {b : Found × Option Tip} (h : Heard B (D + 2 * C) b) :
    Heard B (D + 2 * C) (askShort K d j ρ b).val := by
  simp only [askShort, val_bind, val_ite]
  split_ifs
  · split
    · exact h
    · rename_i s e
      simp only [hS, val_bind, val_pure]
      exact better_small h ⟨(short_small hd hC (hρ.2.1 s e) hj).mono (by omega), fun u hu => by simp at hu⟩
  · exact h

include hd hL hP hS in
/-- **A probe of a block**, from the rooms that it reads. -/
theorem probe_small (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) {s : β} {j : ℤ} (hj : |j| ≤ B + 1)
    (hs : ∀ ρ ∈ (K.table.near s j).val, room B (LegsSay OL B C) (ShortSay OS B C) ρ) : Heard B (D + 2 * C) (O5.probe K s d j).val := by
  have loop : ∀ (rs : List (Room (Layer σ RowTree) (ShortPart τ RowTree))) {b : Found × Option Tip},
      (∀ ρ ∈ rs, room B (LegsSay OL B C) (ShortSay OS B C) ρ) → Heard B (D + 2 * C) b → Heard B (D + 2 * C) (askRooms K d j rs b).val := by
    intro rs
    induction rs with
    | nil => intro b _ h; exact h
    | cons ρ rs ih =>
      intro b hρ h
      have h0 := hρ ρ List.mem_cons_self
      simp only [askRooms, val_bind]
      exact ih (fun ρ' h' => hρ ρ' (List.mem_cons_of_mem _ h'))
        (askLayers_small hd hL hP hB hD hC hj h0.1 _ _ h0.2.2 (askShort_small hd hS hC hj h0 h))
  simp only [O5.probe, val_bind]
  exact loop _ hs ⟨⟨(hd j).trans (by omega), hj, hj⟩, fun u hu => by simp at hu⟩

end DynLIS.CubeOuter.Words
