import RangeLIS.Curve.GRuns
import RangeLIS.Curve.GWalk

/-!
# One group: R3 on the private optimizers of one term (H3, step 3)

**Paper:** `lem:new-maxima`, `lem:peak`.

`Item`: one box, a name with the sites `s … t` and the columns `q … q'`.  `items_runs`, `items_points`: R3 on an ordered list of such boxes, one optimizer for each box.  The reads of a layer and of an ordinary term (`GTerm.lean`) are special cases.

The weights that a version stands for are known only on the sites of its box.  `jobs_weights` picks them for all boxes at once; the numbers of the boxes make this possible.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits VecGood Vec)
open RangeLIS.Curve.High (mx mx_mem le_mx First)
open DynLIS.CubeOuter (Price lg)

variable {σ τ α : Type}

theorem num_pairwise {R : α → α → Prop} : ∀ {L : List α} (n : ℕ), L.Pairwise R → ((L.zipIdx n).map Prod.swap).Pairwise fun q q' => q.1 < q'.1 ∧ R q.2 q'.2
  | [], _, _ => .nil
  | x :: L, n, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    refine List.pairwise_cons.2 ⟨fun q hq => ?_, num_pairwise (n + 1) h2⟩
    obtain ⟨a, b⟩ := mem_num hq
    exact ⟨by show n < q.1; omega, h1 _ (List.mem_of_getElem? b)⟩

theorem num_inj {L : List α} {n : ℕ} {q q' : ℕ × α} (h : q ∈ (L.zipIdx n).map Prod.swap) (h' : q' ∈ (L.zipIdx n).map Prod.swap) (e : q.1 = q'.1) : q = q' := by
  have a := (mem_num h).2
  have b := (mem_num h').2
  rw [e] at a
  exact Prod.ext e (Option.some.inj (a.symm.trans b))

/-- One choice of weights for each box. -/
theorem jobs_weights {N : List (ℕ × α)} (job : ℕ × α → Job τ) (hid : ∀ q ∈ N, (job q).id = q.1) (inj : ∀ q ∈ N, ∀ q' ∈ N, q.1 = q'.1 → q = q') {P : ℕ × α → (ℤ → ℤ) → Prop} (h : ∀ q ∈ N, ∃ w, P q w) :
    ∃ b : Job τ → ℤ → ℤ, ∀ q ∈ N, P q (b (job q)) := by
  classical
  refine ⟨fun J => if e : ∃ q ∈ N, job q = J then (h _ e.choose_spec.1).choose else fun _ => 0, fun q hq => ?_⟩
  have e : ∃ q' ∈ N, job q' = job q := ⟨q, hq, rfl⟩
  have eq : e.choose = q := inj _ e.choose_spec.1 _ hq (by rw [← hid _ e.choose_spec.1, ← hid _ hq, e.choose_spec.2])
  simp only [dif_pos e]
  have gen : ∀ q' (hq' : q' ∈ N), q' = q → P q (h q' hq').choose := fun q' hq' e' => by subst e'; exact (h q' hq').choose_spec
  exact gen _ e.choose_spec.1 eq

/-! ### Boxes of one term -/

/-- A box for the private optimizer of the name `i`, with a coalesced correction list. -/
structure Item where
  i : ℤ
  K : Array Piece
  s : ℤ
  t : ℤ
  q : ℤ
  q' : ℤ

/-- The box is in the domain, and the list is right on its sites. -/
structure Item.Ok (S : Shape) (Name : ℤ → Prop) (f f' : Mat) (n : ℕ) (x : Item) : Prop where
  name : Name x.i
  box : (⟨x.s, x.t, x.q, x.q'⟩ : Box).In S
  corr : ∃ (P : List Piece) (l h : ℤ), x.K = P.toArray ∧ Runs (fun y => f' x.i y - f x.i y) l h P ∧ P.length ≤ n + 1 ∧ l ≤ x.s ∧ x.t ≤ h
  small : x.t - x.s ≤ n ∧ x.q' - x.q ≤ n

/-- The variation of the correction on the sites. -/
def Item.move (f f' : Mat) (x : Item) : ℕ := vary (fun y => f' x.i y - f x.i y) x.s x.t

/-- The optimizer of an item. -/
def ownT (U : Side τ) (q : ℕ × Item) : Steps (Own τ) := privateT U q.1 q.2.i q.2.K q.2.s q.2.t q.2.q q.2.q'

variable {U : Side τ} {S : Shape} {Name : ℤ → Prop} {f f' A₀ A : Mat} {κ w m n d : ℕ}

theorem ownT_spec (hU : U.Good S Name f A₀ A κ w m) {x : Item} (hx : x.Ok S Name f f' n) (k : ℕ) :
    Owned U S f f' A₀ κ d k x.i x.s x.t x.q x.q' (ownT U (k, x)).val ∧ (ownT U (k, x)).cost ≤ 2 * lg n + κ + 7 + x.move f f' * (κ + 4) := by
  obtain ⟨P, l, h, e, c1, c2, c3, c4⟩ := hx.corr
  have := privateT_spec (id := k) (d := d) hU hx.name hx.box c1 c2 c3 c4
  unfold ownT Item.move
  rw [e]; exact this

/-- What is known of all boxes of a list together. -/
theorem items_jobs (hU : U.Good S Name f A₀ A κ w m) (hd : 2 * n + 2 ≤ 2 ^ d) {L : List Item} (hL : ∀ x ∈ L, x.Ok S Name f f' n) :
    ∃ b : Job τ → ℤ → ℤ, ∀ q ∈ (L.zipIdx 0).map Prod.swap, let J := (ownT U q).val.job
      J.Good S A₀ κ d (b J) ∧ ∀ y, q.2.s ≤ y → y ≤ q.2.t → b J y = f' q.2.i y - (ownT U q).val.h := by
  have pow : ((2 * n + 2 : ℕ) : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast hd
  push_cast at pow
  have mem : ∀ q ∈ (L.zipIdx 0).map Prod.swap, q.2 ∈ L := fun q hq => List.mem_of_getElem? (mem_num hq).2
  refine jobs_weights (P := fun q w => (ownT U q).val.job.Good S A₀ κ d w ∧ ∀ y, q.2.s ≤ y → y ≤ q.2.t → w y = f' q.2.i y - (ownT U q).val.h) (fun q => (ownT U q).val.job) (fun q hq => ?_) (fun q hq q' hq' => num_inj hq hq') fun q hq => ?_
  · exact (ownT_spec (d := d) hU (hL _ (mem q hq)) q.1).1.box.1
  · have ok := hL _ (mem q hq)
    obtain ⟨⟨-, e1, e2, e3, e4⟩, -, -, I, g1, -, w, g3, g4⟩ := (ownT_spec (d := d) hU ok q.1).1
    change (ownT U q).val.job.r₀ = _ at e1
    change (ownT U q).val.job.r₁ = _ at e2
    change (ownT U q).val.job.c₀ = _ at e3
    change (ownT U q).val.job.c₁ = _ at e4
    refine ⟨w, ⟨by rw [e1, e2, e3, e4]; exact ok.box, ?_, I, ?_, g3⟩, fun y y1 y2 => g4 y y2 y1⟩
    · rw [e1, e2, e3, e4]; have := ok.small; constructor <;> omega
    · unfold Job.shape; rw [e1, e2, e3, e4]; exact g1

/-- The boxes are in order. -/
def Item.Before (x y : Item) : Prop := x.t ≤ y.s ∧ x.q' ≤ y.q

theorem items_before (hU : U.Good S Name f A₀ A κ w m) {L : List Item} (hL : ∀ x ∈ L, x.Ok S Name f f' n) (ord : L.Pairwise Item.Before) :
    ((L.zipIdx 0).map Prod.swap).Pairwise fun q q' => (ownT U q).val.job.Before (ownT U q').val.job ∧ (ownT U q).val.job.id ≠ (ownT U q').val.job.id := by
  refine (num_pairwise 0 ord).imp_of_mem fun {q q'} hq hq' h => ?_
  have b := (ownT_spec (d := 0) hU (hL _ (List.mem_of_getElem? (mem_num hq).2)) q.1).1.box
  have b' := (ownT_spec (d := 0) hU (hL _ (List.mem_of_getElem? (mem_num hq').2)) q'.1).1.box
  change _ = q.1 ∧ _ at b
  change _ = q'.1 ∧ _ at b'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (b.2.2.1.trans_le h.2.1).trans_eq b'.2.1.symm
  · exact (b.2.2.2.2.trans_le h.2.2).trans_eq b'.2.2.2.1.symm
  · intro e
    have : q.1 = q'.1 := b.1.symm.trans (e.trans b'.1)
    omega

/-! ### R3 on the boxes -/

/-- What `b J` stands for: the current weights less the scalar of the box. -/
theorem Item.top {x : Item} {A : Mat} (hx : x.s ≤ x.t) {J : Job τ} (hJ : J.r₀ = x.s ∧ J.r₁ = x.t ∧ J.c₀ = x.q ∧ J.c₁ = x.q') {b : ℤ → ℤ} {h : ℤ} (hb : ∀ y, x.s ≤ y → y ≤ x.t → b y = f' x.i y - h) :
    Top J.shape b A fun p => (mx x.s x.t fun y => f' x.i y + A y p) - h where
  le y p f := by
    have h1 : x.s ≤ y := hJ.1 ▸ f.1.1
    have h2 : y ≤ x.t := by have : y < J.r₁ + 1 := f.1.2; rw [hJ.2.1] at this; omega
    have := le_mx (f := fun y => f' x.i y + A y p) h1 h2
    rw [hb y h1 h2]; omega
  hit p f := by
    obtain ⟨y, y1, y2, y3⟩ := mx_mem (f := fun y => f' x.i y + A y p) hx
    refine ⟨y, ⟨⟨?_, ?_⟩, f.1, f.2⟩, ?_⟩
    · show J.r₀ ≤ y; rw [hJ.1]; exact y1
    · show y < J.r₁ + 1; rw [hJ.2.1]; omega
    · rw [hb y y1 y2, y3]; ring

/-- **All runs of the change of the matrix**, each box with its own weights (R3, `manyRunsT`). -/
theorem items_runs (hU : U.Good S Name f A₀ A κ w m) {Q : Screen} {c φ ρ : ℕ} (hQ : Q.Good S (fun p j => A p j - A₀ p j) κ φ ρ) (hP : Path S c A₀ A) (hd : 2 * n + 2 ≤ 2 ^ d) {L : List Item}
    (hL : ∀ x ∈ L, x.Ok S Name f f' n) (ord : L.Pairwise Item.Before) :
    let r := manyRunsT Q d (((L.zipIdx 0).map Prod.swap).map fun q => (ownT U q).val.job)
    List.Forall₂ (fun x P => Runs (fun p => (mx x.s x.t fun y => f' x.i y + A y p) - mx x.s x.t fun y => f' x.i y + A₀ y p) x.q x.q' P) L r.val ∧ tot r.val ≤ L.length + 4 * c ∧
      r.cost ≤ runsF (d + 1) κ * (L.length + c + φ + ρ + 1) := by
  intro r
  obtain ⟨b, hb⟩ := items_jobs hU hd hL
  have mem : ∀ q ∈ (L.zipIdx 0).map Prod.swap, q.2 ∈ L := fun q hq => List.mem_of_getElem? (mem_num hq).2
  -- the maxima, as functions of the job
  obtain ⟨g, hg⟩ := jobs_weights (N := (L.zipIdx 0).map Prod.swap) (P := fun q g => g = fun p => (mx q.2.s q.2.t fun y => f' q.2.i y + A₀ y p) - (ownT U q).val.h) (fun q => (ownT U q).val.job)
    (fun q hq => (ownT_spec (d := d) hU (hL _ (mem q hq)) q.1).1.box.1) (fun q hq q' hq' => num_inj hq hq') fun q _ => ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ := jobs_weights (N := (L.zipIdx 0).map Prod.swap) (P := fun q g => g = fun p => (mx q.2.s q.2.t fun y => f' q.2.i y + A y p) - (ownT U q).val.h) (fun q => (ownT U q).val.job)
    (fun q hq => (ownT_spec (d := d) hU (hL _ (mem q hq)) q.1).1.box.1) (fun q hq q' hq' => num_inj hq hq') fun q _ => ⟨_, rfl⟩
  have len : (((L.zipIdx 0).map Prod.swap).map fun q => (ownT U q).val.job).length = L.length := by simp
  obtain ⟨m1, m2, m3⟩ := manyRuns_spec (js := ((L.zipIdx 0).map Prod.swap).map fun q => (ownT U q).val.job) (G := g) (G' := g') (b := b) (d := d) hQ hP (List.pairwise_map.2 (items_before hU hL ord)) fun J hJ => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hJ
    have ok := hL _ (mem q hq)
    have bx := (ownT_spec (d := d) hU ok q.1).1.box.2
    refine ⟨(hb q hq).1, ?_, ?_⟩
    · rw [hg q hq]; exact Item.top ok.box.1.1 bx (hb q hq).2
    · rw [hg' q hq]; exact Item.top ok.box.1.1 bx (hb q hq).2
  rw [len] at m2 m3
  refine ⟨?_, m2.trans (by have := Nat.mul_le_mul_left (2 * c) (min_le_left 2 L.length); omega), m3⟩
  rw [List.forall₂_map_left_iff] at m1
  have key : List.Forall₂ (fun (q : ℕ × Item) P => Runs (fun p => (mx q.2.s q.2.t fun y => f' q.2.i y + A y p) - mx q.2.s q.2.t fun y => f' q.2.i y + A₀ y p) q.2.q q.2.q' P) ((L.zipIdx 0).map Prod.swap) r.val := by
    refine (forall₂_mem m1).imp fun q P ⟨hq, h⟩ => ?_
    have bx := (ownT_spec (d := d) hU (hL _ (mem q hq)) q.1).1.box.2
    have e3 : (ownT U q).val.job.c₀ = q.2.q := bx.2.2.1
    have e4 : (ownT U q).val.job.c₁ = q.2.q' := bx.2.2.2
    rw [hg q hq, hg' q hq, e3, e4] at h
    exact ⟨splits_congr (fun p _ _ => by ring) h.1, h.2⟩
  rw [← num_snd L 0, List.forall₂_map_left_iff]
  exact key

/-- The first optimizer, from the maximum. -/
theorem first_of {l h x : ℤ} {g : ℤ → ℤ} (hx : l ≤ x ∧ x ≤ h) (e : g x = mx l h g) (min : ∀ y, l ≤ y → y ≤ h → g y = mx l h g → x ≤ y) : First l h g x := by
  have best : High.Best l h g x := ⟨hx, fun y y1 y2 => by rw [e]; exact le_mx y1 y2⟩
  refine ⟨best, fun y hy => min y hy.1.1 hy.1.2 ?_⟩
  exact le_antisymm (le_mx hy.1.1 hy.1.2) (by rw [← e]; exact hy.2 x hx.1 hx.2)

theorem num_map {β : Type} (g : α → β) (L : List α) (k : ℕ) : ((L.map g).zipIdx k).map Prod.swap = ((L.zipIdx k).map Prod.swap).map fun q => (q.1, g q.2) := by
  rw [List.zipIdx_map]; simp [List.map_map, Function.comp_def, Prod.swap, Prod.map]

/-- **The value and the least site at one column**, each box with its own weights (R3, `manyPointsT`). -/
theorem items_points (hU : U.Good S Name f A₀ A κ w m) {Q : Screen} {c φ ρ : ℕ} (hQ : Q.Good S (fun p j => A p j - A₀ p j) κ φ ρ) (hP : Path S c A₀ A) (hd : 2 * n + 2 ≤ 2 ^ d) {L : List Item}
    (hL : ∀ x ∈ L, x.Ok S Name f f' n ∧ x.q = x.q') (ord : L.Pairwise Item.Before) :
    let r := manyPointsT Q d false (((L.zipIdx 0).map Prod.swap).map fun q => ((ownT U q).val.job, [q.2.q]))
    List.Forall₂ (fun q P => ∃ a : ℤ × ℤ, P = [a] ∧ a.1 + (ownT U q).val.h = (mx q.2.s q.2.t fun y => f' q.2.i y + A y q.2.q) ∧ First q.2.s q.2.t (fun y => f' q.2.i y + A y q.2.q) a.2) ((L.zipIdx 0).map Prod.swap) r.val ∧
      r.cost ≤ pointsF (d + 1) κ * (2 * L.length + c + φ + ρ + 1) := by
  intro r
  have hL' : ∀ x ∈ L, x.Ok S Name f f' n := fun x hx => (hL x hx).1
  obtain ⟨b, hb⟩ := items_jobs hU hd hL'
  have mem : ∀ q ∈ (L.zipIdx 0).map Prod.swap, q.2 ∈ L := fun q hq => List.mem_of_getElem? (mem_num hq).2
  obtain ⟨g', hg'⟩ := jobs_weights (N := (L.zipIdx 0).map Prod.swap) (P := fun q g => g = fun p => (mx q.2.s q.2.t fun y => f' q.2.i y + A y p) - (ownT U q).val.h) (fun q => (ownT U q).val.job)
    (fun q hq => (ownT_spec (d := d) hU (hL' _ (mem q hq)) q.1).1.box.1) (fun q hq q' hq' => num_inj hq hq') fun q _ => ⟨_, rfl⟩
  have topq := fun q (hq : q ∈ (L.zipIdx 0).map Prod.swap) => (Item.top (A := A) (hL' _ (mem q hq)).box.1.1 (ownT_spec (d := d) hU (hL' _ (mem q hq)) q.1).1.box.2 (hb q hq).2)
  have col : ∀ q ∈ (L.zipIdx 0).map Prod.swap, (ownT U q).val.job.shape.Col q.2.q := fun q hq => by
    have bx := (ownT_spec (d := d) hU (hL' _ (mem q hq)) q.1).1.box.2
    have e3 : (ownT U q).val.job.c₀ = q.2.q := bx.2.2.1
    have e4 : (ownT U q).val.job.c₁ = q.2.q' := bx.2.2.2
    have := (hL _ (mem q hq)).2
    exact ⟨by show (ownT U q).val.job.c₀ ≤ _; omega, by show _ < (ownT U q).val.job.c₁ + 1; omega⟩
  obtain ⟨m1, m3⟩ := manyPoints_spec (top := false) (js := ((L.zipIdx 0).map Prod.swap).map fun q => ((ownT U q).val.job, [q.2.q])) (G' := g') (b := b) (d := d) hQ hP.masks hP.rising.1 hP.rising.2
    (List.pairwise_map.2 ((items_before hU hL' ord).imp fun h => h.1)) fun J hJ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hJ
      refine ⟨(hb q hq).1, ?_, fun j hj => ?_, List.pairwise_singleton _ _⟩
      · rw [hg' q hq]; exact topq q hq
      · rw [List.mem_singleton.1 hj]; exact col q hq
  have l1 : (((L.zipIdx 0).map Prod.swap).map fun q => ((ownT U q).val.job, [q.2.q])).length = L.length := by simp
  have l2 : ((((L.zipIdx 0).map Prod.swap).map fun q => ((ownT U q).val.job, [q.2.q])).map fun x => x.2.length).sum = L.length := by simp [Function.comp_def]
  rw [l1, l2] at m3
  refine ⟨?_, m3.trans (pointsC_le.trans (Nat.mul_le_mul_left _ (by omega)))⟩
  rw [List.forall₂_map_left_iff] at m1
  refine (forall₂_mem m1).imp fun q P ⟨hq, h⟩ => ?_
  obtain ⟨a, l', ha, hl', rfl⟩ := List.forall₂_cons_left_iff.1 h
  rw [List.forall₂_nil_left_iff.1 hl']
  refine ⟨a, rfl, ?_, ?_⟩
  · have := ha.1
    rw [hg' q hq] at this
    rw [this]
    show (mx q.2.s q.2.t fun y => f' q.2.i y + A y q.2.q) - _ + _ = _
    ring
  · -- the least winner is the first optimizer
    have bx := (ownT_spec (d := d) hU (hL' _ (mem q hq)) q.1).1.box.2
    have e1 : (ownT U q).val.job.r₀ = q.2.s := bx.1
    have e2 : (ownT U q).val.job.r₁ = q.2.t := bx.2.1
    have hs := (hL' _ (mem q hq)).box.1.1
    have win : ∀ y, Wins (ownT U q).val.job.shape (b (ownT U q).val.job) A (g' (ownT U q).val.job) y q.2.q ↔ (q.2.s ≤ y ∧ y ≤ q.2.t) ∧ f' q.2.i y + A y q.2.q = mx q.2.s q.2.t fun y => f' q.2.i y + A y q.2.q := by
      intro y
      have row : (ownT U q).val.job.shape.Feas y q.2.q ↔ q.2.s ≤ y ∧ y ≤ q.2.t := by
        constructor
        · intro h
          have h1 : (ownT U q).val.job.r₀ ≤ y := h.1.1
          have h2 : y < (ownT U q).val.job.r₁ + 1 := h.1.2
          omega
        · intro h
          exact ⟨⟨by show (ownT U q).val.job.r₀ ≤ y; omega, by show y < (ownT U q).val.job.r₁ + 1; omega⟩, (col q hq).1, (col q hq).2⟩
      unfold Wins
      rw [row, hg' q hq]
      refine and_congr_right fun h => ?_
      rw [(hb q hq).2 y h.1 h.2]
      constructor <;> intro e <;> [linarith; linarith]
    have hx : IsLeast {y | Wins (ownT U q).val.job.shape (b (ownT U q).val.job) A (g' (ownT U q).val.job) y q.2.q} a.2 := ha.2
    have h1 := (win a.2).1 hx.1
    exact first_of h1.1 h1.2 fun y y1 y2 y3 => hx.2 ((win y).2 ⟨⟨y1, y2⟩, y3⟩)

end RangeLIS.Curve.One
