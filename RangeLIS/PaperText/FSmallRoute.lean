import RangeLIS.PaperText.FSmallMeter

/-!
# The size of the numbers in a route of `textS`: one event

For any small piece whose operations keep the sizes (`Meter`): `P k`, `N k`, `G k`, `T k` are the conditions for a profile, the version of an input, a version of a piece, a ticket, after at most `k` changes or events.

* `CellS`, `LineS`, `PieceS`, `TickS`, `RouteS`: the conditions for the parts of a route after at most `k` events since the start of the epoch; slots and heights are between `-H` and `H`, and there are at most `r₀` sources.
* **`event_small`**: one event (`eventT`), with the rebuilding: from `k` to `k + 1`.  `event_waves`: the intervals of the changes of the profiles at `X`.

Every point with a height in the grid is allowed, right or wrong.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit Wave Shelf Frame Start Meter Waves Fits InBox Fair none_near fill_fair)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {m k r₀ : ℕ} {H b : ℤ}

def CellS (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (H : ℤ) (k : ℕ) (c : TCell ρ γ ν) : Prop := (|c.a| ≤ H ∧ |c.b| ≤ H) ∧ G k c.ver ∧ P k c.inp ∧ N k c.name

def LineS (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (H : ℤ) (r₀ k : ℕ) (l : TLine ρ γ ν) : Prop :=
  l.num < r₀ ∧ (|l.src.1| ≤ H ∧ |l.src.2| ≤ H) ∧ (∀ c ∈ l.cells, CellS P N G H k c) ∧ P k l.out

def PieceS (G : ℕ → γ → Prop) (H : ℤ) (k : ℕ) (p : TPiece γ) : Prop := (-H ≤ p.a ∧ p.a ≤ p.b ∧ p.b ≤ H) ∧ G k p.ver ∧ p.age ≤ k ∧ Fair H p.a p.b p.pts

def TickS (G : ℕ → γ → Prop) (T : ℕ → τ → Prop) (H : ℤ) (k : ℕ) (t : TTick γ τ) : Prop := (|t.a| ≤ H ∧ |t.b| ≤ H) ∧ G k t.ver ∧ T k t.tkt

/-- **A route after at most `k` events.** -/
structure RouteS (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (H : ℤ) (r₀ k : ℕ) (R : TRoute ρ γ ν) : Prop where
  pieces : ∀ p ∈ R.pieces, PieceS G H k p
  lines : ∀ l ∈ R.lines, LineS P N G H r₀ k l
  few : R.lines.length ≤ r₀

variable (M : Meter K P N G T H r₀ m)
include M

theorem CellS.more {k' : ℕ} (h : k ≤ k') {c : TCell ρ γ ν} (hc : CellS P N G H k c) : CellS P N G H k' c := ⟨hc.1, M.moreG h hc.2.1, M.moreP h hc.2.2.1, M.moreN h hc.2.2.2⟩

theorem LineS.more {k' : ℕ} (h : k ≤ k') {l : TLine ρ γ ν} (hl : LineS P N G H r₀ k l) : LineS P N G H r₀ k' l := ⟨hl.1, hl.2.1, fun c hc => (hl.2.2.1 c hc).more M h, M.moreP h hl.2.2.2⟩

theorem PieceS.more {k' : ℕ} (h : k ≤ k') {p : TPiece γ} (hp : PieceS G H k p) : PieceS G H k' p := ⟨hp.1, M.moreG h hp.2.1, hp.2.2.1.trans h, hp.2.2.2⟩

theorem TickS.more {k' : ℕ} (h : k ≤ k') {t : TTick γ τ} (ht : TickS G T H k t) : TickS G T H k' t := ⟨ht.1, M.moreG h ht.2.1, M.moreT h ht.2.2⟩

theorem RouteS.more {k' : ℕ} (h : k ≤ k') {R : TRoute ρ γ ν} (hR : RouteS P N G H r₀ k R) : RouteS P N G H r₀ k' R :=
  ⟨fun p hp => (hR.pieces p hp).more M h, fun l hl => (hR.lines l hl).more M h, hR.few⟩

/-! ### A new copy of a piece -/

omit M in
theorem gather_small {look : TLine ρ γ ν → Steps (Option ρ)} (hlook : ∀ l w, LineS P N G H r₀ k l → (look l).val = some w → P k w) : ∀ ls : List (TLine ρ γ ν), (∀ l ∈ ls, LineS P N G H r₀ k l) →
    (gatherT look ls).val.length ≤ ls.length ∧ ∀ p ∈ (gatherT look ls).val, |p.1| ≤ H ∧ P k p.2
  | [], _ => ⟨le_rfl, fun p hp => by simp [gatherT] at hp⟩
  | l :: ls, h => by
    obtain ⟨i1, i2⟩ := gather_small hlook ls fun l hl => h l (List.mem_cons_of_mem _ hl)
    have h0 := h l List.mem_cons_self
    simp only [gatherT, val_bind]
    cases hw : (look l).val with
    | none => exact ⟨i1.trans (Nat.le_succ _), i2⟩
    | some w =>
      refine ⟨Nat.succ_le_succ i1, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨h0.2.1.2, hlook l w h0 hw⟩
      · exact i2 p hp

omit M in
theorem spread_small {look : TLine ρ γ ν → Steps (Option ρ)} {put : TLine ρ γ ν → ρ → ν → Steps (TLine ρ γ ν)} (hlook : ∀ l w, LineS P N G H r₀ k l → (look l).val = some w → P k w)
    (hput : ∀ l w y, LineS P N G H r₀ k l → P k w → N 0 y → LineS P N G H r₀ k (put l w y).val) : ∀ (ls : List (TLine ρ γ ν)) (ys : List ν), (∀ y ∈ ys, N 0 y) → (∀ l ∈ ls, LineS P N G H r₀ k l) →
    (spreadT look put ys ls).val.length = ls.length ∧ ∀ l ∈ (spreadT look put ys ls).val, LineS P N G H r₀ k l
  | [], ys, _, _ => by simp [spreadT]
  | l :: ls, ys, hy, h => by
    have h0 := h l List.mem_cons_self
    have rest := fun ys' hy' => spread_small hlook hput ls ys' hy' fun l hl => h l (List.mem_cons_of_mem _ hl)
    have keep : ∀ {x : TLine ρ γ ν} {xs : List (TLine ρ γ ν)}, LineS P N G H r₀ k x → (xs.length = ls.length ∧ ∀ l ∈ xs, LineS P N G H r₀ k l) → (x :: xs).length = (l :: ls).length ∧ ∀ l ∈ x :: xs, LineS P N G H r₀ k l :=
      fun a b => ⟨by simp only [List.length_cons, b.1], fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ a) (b.2 y)⟩
    simp only [spreadT, val_bind]
    cases hw : (look l).val with
    | none => exact keep h0 (rest ys hy)
    | some w =>
      cases ys with
      | nil => exact keep h0 (rest [] hy)
      | cons y ys => exact keep (hput l w y h0 (hlook l w h0 hw) (hy y List.mem_cons_self)) (rest ys fun y hy' => hy y (List.mem_cons_of_mem _ hy'))

/-- **A piece is built again**, for any points of its slab. -/
theorem make_small (hk : k ≤ m) {lo hi : ℤ} (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) {L : ℤ × ℤ} (hL : -H ≤ L.1 ∧ L.1 ≤ L.2 ∧ L.2 ≤ H) {look : TLine ρ γ ν → Steps (Option ρ)} {put : γ → TLine ρ γ ν → ρ → ν → Steps (TLine ρ γ ν)}
    (hlook : ∀ l w, LineS P N G H r₀ k l → (look l).val = some w → P k w) (hput : ∀ g l w y, G k g → LineS P N G H r₀ k l → P k w → N 0 y → LineS P N G H r₀ k (put g l w y).val)
    {Z : List Pt} (hZ : InBox H L.1 L.2 Z) {ls : List (TLine ρ γ ν)} (hl : ls.length ≤ r₀) (h : ∀ l ∈ ls, LineS P N G H r₀ k l) : let q := makeT K lo hi L look put Z ls
    PieceS G H k q.val.1 ∧ q.val.2.length = ls.length ∧ ∀ l ∈ q.val.2, LineS P N G H r₀ k l := by
  obtain ⟨a1, a2⟩ := gather_small hlook ls h
  obtain ⟨b1, b2⟩ := M.build ⟨L.1, L.2, lo, hi⟩ (gatherT look ls).val Z ⟨hL.1, hL.2.2, hlo, hhi, hZ, hL.2.1⟩ (a1.trans hl) fun p hp => ⟨(a2 p hp).1, M.moreP hk (a2 p hp).2⟩
  have g := M.moreG (Nat.zero_le k) b1
  obtain ⟨c1, c2⟩ := spread_small (put := put (K.build ⟨L.1, L.2, lo, hi⟩ (gatherT look ls).val Z).val.1) hlook (fun l w y => hput _ l w y g) ls _ b2 h
  intro q
  simp only [q, makeT, val_bind, val_pure]
  exact ⟨⟨hL, g, Nat.zero_le _, fill_fair _ fun z hz => (hZ.2 z hz).2.2⟩, c1, c2⟩

/-! ### An event -/

theorem tickets_small {z : Pt} (hz : |z.2| ≤ H) (up : Bool) : ∀ ps : List (TPiece γ), (∀ p ∈ ps, PieceS G H k p) →
    (∀ p ∈ (ticketsT K z up ps).val.1, PieceS G H (k + 1) p) ∧ ∀ t ∈ (ticketsT K z up ps).val.2, TickS G T H (k + 1) t
  | [], _ => ⟨by simp [ticketsT], by simp [ticketsT]⟩
  | p :: ps, h => by
    obtain ⟨i1, i2⟩ := tickets_small hz up ps fun p hp => h p (List.mem_cons_of_mem _ hp)
    have h0 := h p List.mem_cons_self
    obtain ⟨g1, g2⟩ := M.edit z up h0.2.1
    have hp := h0.1
    simp only [ticketsT, val_bind, val_ite]
    split_ifs
    · refine ⟨fun x hx => ?_, fun t ht => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨hp, g1, Nat.succ_le_succ h0.2.2.1, h0.2.2.2.put z up hz⟩
        · exact i1 x hx
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨⟨by rw [abs_le]; dsimp only; omega, by rw [abs_le]; dsimp only; omega⟩, g1, g2⟩
        · exact i2 t ht
    · refine ⟨fun x hx => ?_, i2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h0.more M (Nat.le_succ k)
      · exact i1 x hx

omit M in
theorem find_mem (a b : ℤ) : ∀ (ts : List (TTick γ τ)) t, (findT a b ts).val = some t → t ∈ ts
  | [], t, h => by simp [findT] at h
  | s :: ts, t, h => by
    simp only [findT, val_bind, val_ite] at h
    split_ifs at h
    · obtain rfl := Option.some.inj h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (find_mem a b ts t h)

/-- The walk along one path. -/
theorem pass_small (x : ℤ) {ts : List (TTick γ τ)} (ht : ∀ t ∈ ts, TickS G T H (k + 1) t) : ∀ cs : List (TCell ρ γ ν), (∀ c ∈ cs, CellS P N G H k c) → ∀ c ∈ (passT K x ts cs).val.1, CellS P N G H (k + 1) c
  | [], _ => by simp [passT]
  | c :: cs, h => by
    have h0 := h c List.mem_cons_self
    have h' := fun c hc => h c (List.mem_cons_of_mem _ hc)
    have ih := pass_small x ht cs h'
    have old : ∀ y ∈ c :: cs, CellS P N G H (k + 1) y := fun y hy => (h y hy).more M (Nat.le_succ k)
    simp only [passT, val_bind, val_ite]
    split_ifs
    · cases hf : (findT c.a c.b ts).val with
      | none => exact old
      | some t =>
        have t0 := ht t (find_mem _ _ ts t hf)
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨h0.1, t0.2.1, M.moreP (Nat.le_succ k) h0.2.2.1, M.apply t0.2.2 h0.2.2.2⟩
        · exact old y (List.mem_cons_of_mem _ hy)
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨h0.1, M.moreG (Nat.le_succ k) h0.2.1, M.fix _ h0.2.2.1, M.shift _ h0.2.1 h0.2.2.2⟩
      · exact ih y hy
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact old _ List.mem_cons_self
      · exact ih y hy

omit M in
/-- The interval behind the last piece. -/
theorem pass_near (A : Waves K N G T b k) (x : ℤ) {ts : List (TTick γ τ)} {j : ℕ} (ht : ∀ t ∈ ts, TickS G T H j t) : ∀ cs : List (TCell ρ γ ν), (∀ c ∈ cs, CellS P N G H k c) → (passT K x ts cs).val.2.Near b
  | [], _ => none_near A.pos
  | c :: cs, h => by
    have h0 := h c List.mem_cons_self
    have ih := pass_near A x ht cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [passT, val_bind, val_ite]
    split_ifs
    · cases hf : (findT c.a c.b ts).val with
      | none => exact none_near A.pos
      | some t => exact A.apply (ht t (find_mem _ _ ts t hf)).2.2 h0.2.2.2
    · exact A.shift _ h0.2.1 h0.2.2.2
    · exact ih

theorem passes_small (x : ℤ) {ts : List (TTick γ τ)} (ht : ∀ t ∈ ts, TickS G T H (k + 1) t) : ∀ ls : List (TLine ρ γ ν), (∀ l ∈ ls, LineS P N G H r₀ k l) →
    (passesT K x ts ls).val.1.length = ls.length ∧ ∀ l ∈ (passesT K x ts ls).val.1, LineS P N G H r₀ (k + 1) l
  | [], _ => by simp [passesT]
  | l :: ls, h => by
    obtain ⟨i1, i2⟩ := passes_small x ht ls fun l hl => h l (List.mem_cons_of_mem _ hl)
    have h0 := h l List.mem_cons_self
    simp only [passesT, val_bind, val_ite]
    split_ifs
    · refine ⟨by simp only [val_bind, val_pure, List.length_cons, i1], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨h0.1, h0.2.1, pass_small M x ht l.cells h0.2.2.1, M.fix _ h0.2.2.2⟩
      · exact i2 y hy
    · refine ⟨by simp only [val_pure, List.length_cons, i1], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h0.more M (Nat.le_succ k)
      · exact i2 y hy

omit M in
theorem passes_near (A : Waves K N G T b k) (x : ℤ) {ts : List (TTick γ τ)} {j : ℕ} (ht : ∀ t ∈ ts, TickS G T H j t) : ∀ ls : List (TLine ρ γ ν), (∀ l ∈ ls, LineS P N G H r₀ k l) → ∀ w ∈ (passesT K x ts ls).val.2, w.Near b
  | [], _ => by simp [passesT]
  | l :: ls, h => by
    have ih := passes_near A x ht ls fun l hl => h l (List.mem_cons_of_mem _ hl)
    have h0 := h l List.mem_cons_self
    simp only [passesT, val_bind, val_ite]
    split_ifs <;> intro w hw <;> rcases List.mem_cons.1 hw with rfl | hw
    · exact pass_near A x ht l.cells h0.2.2.1
    · exact ih w hw
    · exact none_near A.pos
    · exact ih w hw

end RangeLIS.PaperText.Below
