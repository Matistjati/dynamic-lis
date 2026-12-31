import RangeLIS.Curve.RBatch
import RangeLIS.Curve.RPieces

/-!
# All values of a difference on ordered lines: `linesT` is right, and its price

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.

H1: "To list the runs of a leg difference on ordered line segments, bisect the flagged segments and use point probes on singletons.  At any depth there are the original segments or at most twice the flag allowance from the preceding depth.  This costs `≲ b' + P` on `b'` segments."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Splits)

variable {S : Shape} {D : Mat} {Q : Screen} {κ φ ρ : ℕ}

/-- What is known of the lines with `d` depths to go; `N₀` is the length of the first list. -/
structure LInv (S : Shape) (N₀ φ : ℕ) (d : ℕ) (L : List Line) : Prop where
  mem : ∀ s ∈ L, s.box.In S
  short : ∀ s ∈ L, 2 * (s.r - s.l) + 2 ≤ 2 ^ d
  ord : Ordered (L.map Line.box)
  len : L.length ≤ N₀ + 2 * φ

/-- The answer for a line: pieces with the values of `D`. -/
def LOk (D : Mat) (s : Line) (P : List Piece) : Prop := Splits (fun p => D p s.x) s.r s.l P

/-- What one line becomes, from a value and the answer of the screen. -/
def lineTurn (s : Line) (v : ℤ) (t : Option ℤ) : Turn Line (List Piece) Unit :=
  if s.l = s.r ∨ t.isSome then .done [(s.l, s.r, v)] else .split ⟨s.l, (s.l + s.r) / 2, s.x⟩ ⟨(s.l + s.r) / 2 + 1, s.r, s.x⟩ ()

theorem lineTurnT_spec : ∀ (L : List Line) (f : Line → ℤ) (T : List (Option ℤ)), L.length = T.length →
    (lineTurnT L (L.map f) T).val = List.zipWith (fun s t => lineTurn s (f s) t) L T ∧ (lineTurnT L (L.map f) T).cost = L.length + 1
  | [], _, [], _ => ⟨rfl, rfl⟩
  | s :: L, f, t :: T, h => by
    obtain ⟨h1, h2⟩ := lineTurnT_spec L f T (by simpa using h)
    simp only [List.map_cons, lineTurnT, val_bind, cost_bind, cost_tick, h1, h2, List.zipWith_cons_cons, lineTurn, List.length_cons]
    split_ifs <;> exact ⟨rfl, by simp only [cost_pure]; omega⟩

theorem zipWith_forall₂ {α β γ : Type} {A : α → β → Prop} {B : α → γ → Prop} {f : α → β → γ} (h : ∀ a b, A a b → B a (f a b)) :
    ∀ {L : List α} {T : List β}, List.Forall₂ A L T → List.Forall₂ B L (List.zipWith f L T)
  | [], [], _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 => List.Forall₂.cons (h _ _ h1) (zipWith_forall₂ h h2)

/-- Membership goes into the relation. -/
theorem forall₂_mem {α β : Type} {A : α → β → Prop} : ∀ {L : List α} {T : List β}, List.Forall₂ A L T → List.Forall₂ (fun a b => a ∈ L ∧ A a b) L T
  | [], [], _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 =>
    List.Forall₂.cons ⟨List.mem_cons_self, h1⟩ ((forall₂_mem h2).imp fun _ _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)

theorem countP_zipWith {α β γ : Type} {f : α → β → γ} {p : γ → Bool} {q : β → Bool} (h : ∀ a b, p (f a b) = true → q b = true) :
    ∀ (L : List α) (T : List β), (List.zipWith f L T).countP p ≤ T.countP q
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: L, b :: T => by
    have := countP_zipWith h L T
    rw [List.zipWith_cons_cons, List.countP_cons, List.countP_cons]
    have := h a b
    split_ifs <;> first | omega | tauto

theorem own_le_length {α γ δ : Type} : ∀ (R : List (Turn α (List δ) γ)) (c : ℕ), (∀ t ∈ R, ∀ b, t = .done b → b.length ≤ c) → own R ≤ c * R.length
  | [], _, _ => by simp [own]
  | t :: R, c, h => by
    have := own_le_length R c fun t ht => h t (List.mem_cons_of_mem _ ht)
    have := h t List.mem_cons_self
    simp only [own, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
    cases t with
    | done b => have := this b rfl; simp only; omega
    | split => simp only; omega

/-- One turn of the whole list. -/
def linesTurnT (Q : Screen) (L : List Line) : Steps (List (Turn Line (List Piece) Unit)) := do
  let P ← mapL (fun s : Line => (s.l, s.x)) L
  let V ← Q.points P
  let B ← mapL Line.box L
  let T ← Q.test B
  lineTurnT L V T

theorem lines_step (hQ : Q.Good S D κ φ ρ) {N₀ d : ℕ} {L : List Line} (H : LInv S N₀ φ (d + 1) L) :
    (List.Forall₂ (Fits (LOk D) fun _ => appendL) L (linesTurnT Q L).val ∧ LInv S N₀ φ d (kids (linesTurnT Q L).val)) ∧
      ((linesTurnT Q L).cost ≤ 2 * (κ * (L.length + 1) + ρ) + 3 * L.length + 3 ∧ (linesTurnT Q L).val.length = L.length) ∧
        ∀ t ∈ (linesTurnT Q L).val, ∀ b, t = .done b → b.length ≤ 1 := by
  -- the corners are in order
  have hpts := hQ.points (L.map fun s => (s.l, s.x)) (fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact (H.mem s hs).2 _ _ ⟨⟨le_rfl, (H.mem s hs).1.1⟩, le_rfl, le_rfl⟩) (by
      refine List.pairwise_map.2 ((List.pairwise_map.1 H.ord).imp_of_mem fun {a b} ha hb h => ?_)
      exact ⟨((H.mem a ha).1.1).trans h.1, h.2⟩)
  obtain ⟨t1, t2, t3⟩ := hQ.test (L.map Line.box) (fun b hb => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb; exact H.mem s hs) H.ord
  have tl : L.length = (Q.test (L.map Line.box)).val.length := by have := t1.length_eq; rwa [List.length_map] at this
  obtain ⟨p1, p2⟩ := hpts
  rw [List.map_map] at p1
  obtain ⟨l1, l2⟩ := lineTurnT_spec L (fun s => D s.l s.x) _ tl
  have e1 : (linesTurnT Q L).val = List.zipWith (fun s t => lineTurn s (D s.l s.x) t) L (Q.test (L.map Line.box)).val := by
    simp only [linesTurnT, val_bind, val_mapL, p1]; exact l1
  have e2 : (linesTurnT Q L).cost ≤ 2 * (κ * (L.length + 1) + ρ) + 3 * L.length + 3 := by
    simp only [linesTurnT, cost_bind, val_mapL, cost_mapL, p1]
    have : (lineTurnT L (List.map ((fun x => D x.1 x.2) ∘ fun s : Line => (s.l, s.x)) L) (Q.test (L.map Line.box)).val).cost = L.length + 1 := l2
    rw [List.length_map] at p2 t3
    omega
  have t1' := forall₂_mem (List.forall₂_map_left_iff.1 t1)
  rw [e1]
  refine ⟨⟨zipWith_forall₂ (fun s t h => ?_) t1', ?_⟩, ⟨e2, by rw [List.length_zipWith]; omega⟩, fun t ht b hb => ?_⟩
  · obtain ⟨hs, ht⟩ := h
    have box := (H.mem s hs).1.1
    simp only [Line.box] at box
    unfold lineTurn
    split_ifs with c
    · refine splits_one box fun i h1 h2 => ?_
      rcases c with c | c
      · obtain rfl : i = s.l := by omega
        rfl
      · obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.1 c
        exact (ht w rfl i s.x ⟨⟨h1, h2⟩, le_rfl, le_rfl⟩).trans (ht w rfl s.l s.x ⟨⟨le_rfl, box⟩, le_rfl, le_rfl⟩).symm
    · intro b b' hb hb'
      exact splits_append (by simp only; omega) (by simp only; omega) hb hb'
  · have hsplit : ∀ x y c, Turn.split x y c ∈ List.zipWith (fun s t => lineTurn s (D s.l s.x) t) L (Q.test (L.map Line.box)).val →
        ∃ s ∈ L, s.l < s.r ∧ x = ⟨s.l, (s.l + s.r) / 2, s.x⟩ ∧ y = ⟨(s.l + s.r) / 2 + 1, s.r, s.x⟩ := by
      intro x y c h
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
      rw [List.getElem_zipWith] at he
      have hs : L[i]'(by rw [List.length_zipWith] at hi; omega) ∈ L := List.getElem_mem _
      refine ⟨_, hs, ?_⟩
      have box := (H.mem _ hs).1.1
      simp only [Line.box] at box
      unfold lineTurn at he
      split_ifs at he with c'
      · have := Turn.split.inj he
        exact ⟨by omega, this.1.symm, this.2.1.symm⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_, List.pairwise_map.2 (kids_pairwise (L := L) (List.pairwise_map.1 H.ord) ?_), ?_⟩
    · obtain ⟨x, y, c, h1, h2⟩ := mem_kids hz
      obtain ⟨s, hs, lt, rfl, rfl⟩ := hsplit x y c h1
      have hb := (H.mem s hs).2
      rcases h2 with rfl | rfl <;> refine ⟨⟨by simp only [Line.box]; omega, le_rfl⟩, fun p j h => hb p j ?_⟩ <;> simp only [Line.box, Box.Has] at h ⊢ <;> omega
    · obtain ⟨x, y, c, h1, h2⟩ := mem_kids hz
      obtain ⟨s, hs, lt, rfl, rfl⟩ := hsplit x y c h1
      have := halve lt (H.short s hs)
      rcases h2 with rfl | rfl
      exacts [this.1, this.2]
    · refine zipWith_forall₂ (fun s t h => ?_) t1'
      intro x y c e
      have box := (H.mem s h.1).1.1
      simp only [Line.box] at box
      unfold lineTurn at e
      split_ifs at e with c'
      obtain ⟨rfl, rfl, -⟩ := Turn.split.inj e
      refine ⟨⟨by simp only [Line.box]; omega, le_rfl⟩, fun z hz => ?_, fun z hz => ?_⟩ <;> simp only [Line.box] at hz ⊢ <;> omega
    · rw [kids_length]
      have := countP_zipWith (f := fun s t => lineTurn s (D s.l s.x) t) (p := Turn.isSplit) (q := Option.isNone) (fun s t h => by
        unfold lineTurn at h
        split_ifs at h with c
        · simp [Turn.isSplit] at h
        · simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at c; exact c.2) L (Q.test (L.map Line.box)).val
      omega

  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 ht
    rw [List.getElem_zipWith] at he
    subst hb
    unfold lineTurn at he
    split_ifs at he
    rw [← Turn.done.inj he]; simp

/-- The price of `linesT` on `N` lines, to the depth `d`. -/
def linesC (d N κ φ ρ : ℕ) : ℕ := d * (2 * (κ * (N + 2 * φ + 1) + ρ) + 6 * (N + 2 * φ) + 6) + d * d * (N + 2 * φ) + 1

/-- **The values of `D` on ordered lines.**  At most `d (N + 2 φ)` pieces. -/
theorem linesT_spec (hQ : Q.Good S D κ φ ρ) {d : ℕ} {L : List Line} (mem : ∀ s ∈ L, s.box.In S) (short : ∀ s ∈ L, 2 * (s.r - s.l) + 2 ≤ 2 ^ d)
    (ord : Ordered (L.map Line.box)) :
    List.Forall₂ (LOk D) L (linesT Q d L).val ∧ tot (linesT Q d L).val ≤ d * (L.length + 2 * φ) ∧ (linesT Q d L).cost ≤ linesC d L.length κ φ ρ := by
  have h0 : LInv S L.length φ d L := ⟨mem, short, ord, by omega⟩
  refine ⟨batch_ok (turn := linesTurnT Q) (Inv := LInv S L.length φ) (fun M h => ?_) (fun d M _ h => (lines_step hQ h).1) d L h0, ?_⟩
  · match M, h with
    | [], _ => rfl
    | s :: M, h =>
      have h1 := h.short s List.mem_cons_self
      have h2 := (h.mem s List.mem_cons_self).1.1
      simp only [Line.box] at h2
      norm_num at h1; omega
  · have := batch_cost (turn := linesTurnT Q) (Inv := LInv S L.length φ) (C := 2 * (κ * (L.length + 2 * φ + 1) + ρ) + 3 * (L.length + 2 * φ) + 3)
      (N := L.length + 2 * φ) (Z := L.length + 2 * φ) (fun d M _ h => by
        obtain ⟨⟨-, h1⟩, ⟨h2, h3⟩, h4⟩ := lines_step hQ h
        have hl := h.len
        refine ⟨⟨h2.trans ?_, h3.trans_le hl, (own_le_length _ 1 fun t ht b hb => ?_).trans (by rw [one_mul, h3]; exact hl)⟩, h1⟩
        · have : κ * (M.length + 1) ≤ κ * (L.length + 2 * φ + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        · exact h4 t ht b hb) d L h0
    refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
    unfold linesC
    ring

end RangeLIS.Curve
