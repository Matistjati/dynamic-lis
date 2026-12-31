module

public import RangeLIS.BelowHalf.ReplayDefs
public import RangeLIS.BelowHalf.SizeShelf
public import RangeLIS.BelowHalf.SizeVec
public import RangeLIS.BelowHalf.SnapStartDefs
public import RangeLIS.BelowHalf.SizeSnap

/-!
# How often the numbers of a route can change

A vector at a cut is a lazy store over the static oracle, a name is a set of lazy stores; one change raises their bounds by a constant (`SizeVec.lean`, `SizeName.lean`). So it remains to count
the changes. `Meter`: `P k r` and `N k v` say that the vector `r` and the name `v` have had at most `k` changes, up to a date `m`; a new installation reads vectors with at most `m` changes and makes
names with none.

* **`edit_count`**, **`refresh_count`**, `push_count`: one edit of a family adds at most one change to every vector and every name, and new installations add none. So after `k ≤ m` phases
  since the birth there are at most `k`, and `m` is the length of an epoch, since then everything is made anew from the mirror.
* **`sweep_count`**, **`replay_count`**: a strand of a capture has at most as many more as there are levels, a replay adds two for each entry of the log.
* `root_meter`: the vectors of the final program. After `k` changes all numbers are at most `N + 2 k`, `N` the number of vertices of the oracle.

All this holds for any versions, tickets and waves, right or wrong.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

variable {ρ γ τ ν σ : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {m k r₀ : ℕ} {H : ℤ}

/-- `P`, `N` count the changes of vectors and names, and `G` the edits of versions; `T k` is for a ticket that leads to a version after at most `k` edits. Installations have coordinates between `-H` and `H`, and at most `r₀`
inputs. -/
structure Meter (K : Kit ρ γ τ ν) (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (T : ℕ → τ → Prop) (H : ℤ) (r₀ m : ℕ) : Prop where
  moreP : ∀ {k k' r}, k ≤ k' → P k r → P k' r
  moreN : ∀ {k k' v}, k ≤ k' → N k v → N k' v
  moreG : ∀ {k k' g}, k ≤ k' → G k g → G k' g
  moreT : ∀ {k k' t}, k ≤ k' → T k t → T k' t
  fix : ∀ {k r} e, P k r → P (k + 1) (K.fix r e).val
  shift : ∀ {j k g v} e, G j g → N k v → N (k + 1) (K.shift g v e).val.1
  apply : ∀ {j k t v}, T j t → N k v → N (k + 1) (K.apply t v).val.1
  edit : ∀ {k g} z up, G k g → G (k + 1) (K.edit g z up).val.1 ∧ T (k + 1) (K.edit g z up).val.2
  build : ∀ F ins Z, Fits H F Z → ins.length ≤ r₀ → (∀ p ∈ ins, |p.1| ≤ H ∧ P m p.2) → G 0 (K.build F ins Z).val.1 ∧ ∀ v ∈ (K.build F ins Z).val.2, N 0 v

/-! ### Strands -/

/-- One cell and its version. -/
def CellK (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (H : ℤ) (k : ℕ) (c : Cell ρ γ ν) : Prop := P k c.inp ∧ N k c.name ∧ G k c.ver ∧ |c.b| ≤ H

def StrandK (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (H : ℤ) (k : ℕ) (s : Strand ρ γ ν) : Prop := (∀ c ∈ s.cells, CellK P N G H k c) ∧ P k s.out

variable (M : Meter K P N G T H r₀ m)
include M

theorem CellK.more {k' : ℕ} (h : k ≤ k') {c : Cell ρ γ ν} (hc : CellK P N G H k c) : CellK P N G H k' c := ⟨M.moreP h hc.1, M.moreN h hc.2.1, M.moreG h hc.2.2.1, hc.2.2.2⟩

theorem StrandK.more {k' : ℕ} (h : k ≤ k') {s : Strand ρ γ ν} (hs : StrandK P N G H k s) : StrandK P N G H k' s := ⟨fun c hc => (hs.1 c hc).more M h, M.moreP h hs.2⟩

theorem wave_count : ∀ (cs : List (Cell ρ γ ν)) (o : ρ) (e : Wave), StrandK P N G H k ⟨cs, o⟩ → StrandK P N G H (k + 1) (wave K e cs o).val.1
  | [], o, e, h => ⟨by simp [wave], M.fix e h.2⟩
  | c :: cs, o, e, h => by
    have hc := h.1 c List.mem_cons_self
    have r := wave_count cs o (K.shift c.ver c.name e).val.2 ⟨fun c hc => h.1 c (List.mem_cons_of_mem _ hc), h.2⟩
    simp only [wave, val_bind, val_ite]
    split_ifs
    · refine ⟨fun x hx => ?_, r.2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨M.fix e hc.1, M.shift e hc.2.2.1 hc.2.1, M.moreG (Nat.le_succ k) hc.2.2.1, hc.2.2.2⟩
      · exact r.1 x hx
    · exact h.more M (Nat.le_succ k)

theorem editAt_count (x : ℤ) {g : γ} {t : τ} {j : ℕ} (hg : G (k + 1) g) (ht : T j t) : ∀ (cs : List (Cell ρ γ ν)) (o : ρ), StrandK P N G H k ⟨cs, o⟩ → StrandK P N G H (k + 1) (editAt K x g t cs o).val.1
  | [], o, h => ⟨by simp [editAt], M.moreP (Nat.le_succ k) h.2⟩
  | c :: cs, o, h => by
    have hc := h.1 c List.mem_cons_self
    have h' : StrandK P N G H k ⟨cs, o⟩ := ⟨fun c hc => h.1 c (List.mem_cons_of_mem _ hc), h.2⟩
    have r := wave_count M cs o (K.apply t c.name).val.2 h'
    have r' := editAt_count x hg ht cs o h'
    simp only [editAt, val_bind, val_ite]
    split_ifs
    · refine ⟨fun y hy => ?_, r'.2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hc.more M (Nat.le_succ k)
      · exact r'.1 y hy
    · refine ⟨fun y hy => ?_, r.2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨M.moreP (Nat.le_succ k) hc.1, M.apply ht hc.2.1, hg, hc.2.2.2⟩
      · exact r.1 y hy

/-- **A capture**: at most one more change for each level. -/
theorem sweep_count (q : ℤ → Steps ℤ) (l c : ℤ) : ∀ (j k : ℕ) (s : Strand ρ γ ν), StrandK P N G H k s → ∀ x ∈ (sweep K q l c j s).val, StrandK P N G H (k + j) x
  | 0, k, s, h, x, hx => by obtain rfl := List.mem_singleton.1 (by simpa [sweep] using hx); exact h
  | j + 1, k, s, h, x, hx => by
    simp only [sweep, val_bind, val_pure, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.more M (by omega)
    · have := sweep_count q l c j (k + 1) _ (wave_count M s.cells s.out _ h) x hx
      rwa [Nat.add_right_comm] at this

/-- **A replay**: at most two more changes for each entry of the log. -/
theorem replay_count (l i : ℤ) : ∀ (Es : List (Entry γ τ)) (s : Strand ρ γ ν), (∀ E ∈ Es, G k E.ver ∧ T k E.tkt) → StrandK P N G H k s → StrandK P N G H (k + 2 * Es.length) (replay K l i Es s).val
  | [], s, _, h => h
  | E :: Es, s, hE, h => by
    have ih := replay_count l i Es s (fun E h => hE E (List.mem_cons_of_mem _ h)) h
    obtain ⟨g, t⟩ := hE E List.mem_cons_self
    simp only [replay, Entry.play, val_bind, val_pure]
    have := editAt_count M E.x (M.moreG (by omega) g) t _ _ (wave_count M _ _ (turned l i E.dq) ih)
    exact this.more M (by simp only [List.length_cons]; omega)

/-! ### Families -/

/-- A piece: its version, its columns and its shelf. -/
def SlabK (G : γ → Prop) (H : ℤ) (s : Slab γ) : Prop := G s.ver ∧ -H ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ H ∧ Fair H s.a s.b s.pts

/-- A line: its strand has at most `k` changes; its source. -/
def LineK (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (H : ℤ) (k : ℕ) (L : Line ρ γ ν) : Prop := StrandK P N G H k L.run ∧ |L.src.1| ≤ H ∧ |L.src.2| ≤ H

/-- All strands have at most `k` changes and all versions at most `k` edits, the pieces are as they should be, and there are at most `r₀` lines. -/
structure FamK (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (H : ℤ) (r₀ k : ℕ) (F : Family ρ γ ν) : Prop where
  lines : ∀ L ∈ F.lines, LineK P N G H k L
  num : F.lines.length ≤ r₀
  slabs : ∀ s ∈ F.slabs, SlabK (G k) H s
  lo : |F.lo| ≤ H
  hi : |F.hi| ≤ H

theorem SlabK.more {k' : ℕ} (hk : k ≤ k') {s : Slab γ} (h : SlabK (G k) H s) : SlabK (G k') H s := ⟨M.moreG hk h.1, h.2⟩

theorem FamK.more {k' : ℕ} (hk : k ≤ k') {F : Family ρ γ ν} (h : FamK P N G H r₀ k F) : FamK P N G H r₀ k' F := ⟨fun L hL => ⟨(h.lines L hL).1.more M hk, (h.lines L hL).2⟩, h.num, fun s hs => (h.slabs s hs).more M hk, h.lo, h.hi⟩

theorem editSlabs_count {z : Point} (hz : |z.2| ≤ H) (up : Bool) : ∀ ss : List (Slab γ), (∀ s ∈ ss, SlabK (G k) H s) → (∀ s ∈ (editSlabs K z up ss).val.1, SlabK (G (k + 1)) H s) ∧
    ∀ e, (editSlabs K z up ss).val.2 = some e → G (k + 1) e.2.1 ∧ T (k + 1) e.2.2
  | [], h => ⟨by simp [editSlabs], by simp [editSlabs]⟩
  | s :: ss, h => by
    have ih := editSlabs_count hz up ss fun s hs => h s (List.mem_cons_of_mem _ hs)
    have h0 := h s List.mem_cons_self
    have g := M.edit z up h0.1
    simp only [editSlabs, val_bind, val_ite]
    split_ifs
    · refine ⟨fun x hx => ?_, ih.2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h0.more M (Nat.le_succ k)
      · exact ih.1 x hx
    · refine ⟨fun x hx => ?_, fun e he => by obtain rfl := Option.some.inj he; exact g⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨g.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.put z up hz⟩
      · exact (h x (List.mem_cons_of_mem _ hx)).more M (Nat.le_succ k)

theorem editLines_count (x a b : ℤ) {g : γ} {t : τ} {j : ℕ} (hg : G (k + 1) g) (ht : T j t) : ∀ (Ls : List (Line ρ γ ν)) (es : List Wave), (∀ L ∈ Ls, LineK P N G H k L) →
    ∀ L ∈ (editLines K x a b g t es Ls).val.1, LineK P N G H (k + 1) L
  | [], es, _, L, hL => by simp [editLines] at hL
  | L₀ :: Ls, es, h, L, hL => by
    have ih := fun es => editLines_count x a b hg ht Ls es fun L hL => h L (List.mem_cons_of_mem _ hL)
    obtain ⟨h0, h1⟩ := h L₀ List.mem_cons_self
    simp only [editLines, val_bind, val_ite] at hL
    split_ifs at hL <;> rcases List.mem_cons.1 hL with rfl | hL
    · exact ⟨editAt_count M x hg ht _ _ h0, h1⟩
    · exact ih _ L hL
    · exact ⟨wave_count M _ _ _ h0, h1⟩
    · exact ih _ L hL
    · exact ⟨h0.more M (Nat.le_succ k), h1⟩
    · exact ih _ L hL

omit M in
theorem editLines_length (x a b : ℤ) (g : γ) (t : τ) : ∀ (Ls : List (Line ρ γ ν)) (es : List Wave), (editLines K x a b g t es Ls).val.1.length = Ls.length
  | [], es => rfl
  | L :: Ls, es => by
    simp only [editLines, val_bind, val_ite]
    split_ifs <;> simp only [val_bind, val_pure, List.length_cons, editLines_length x a b g t Ls]

/-- **One edit of a family.** -/
theorem edit_count {F : Family ρ γ ν} (h : FamK P N G H r₀ k F) {z : Point} (hz : |z.2| ≤ H) (up : Bool) (es : List Wave) :
    FamK P N G H r₀ (k + 1) (F.edit K z up es).val.1 ∧ ∀ e, (F.edit K z up es).val.2.1 = some e → G (k + 1) e.1 ∧ T (k + 1) e.2 := by
  obtain ⟨h1, h2⟩ := editSlabs_count M hz up F.slabs h.slabs
  simp only [Family.edit, val_bind]
  cases hs : (editSlabs K z up F.slabs).val.2 with
  | none => exact ⟨⟨(h.more M (Nat.le_succ k)).lines, h.num, h1, h.lo, h.hi⟩, by simp⟩
  | some e =>
    obtain ⟨g, t⟩ := h2 e hs
    exact ⟨⟨editLines_count M z.1 e.1.1 e.1.2 g t F.lines es h.lines, (editLines_length ..).trans_le h.num, h1, h.lo, h.hi⟩,
      fun e' he => by obtain rfl := Option.some.inj he; exact ⟨g, t⟩⟩

omit M in
theorem cellAt_count (b : ℤ) : ∀ cs : List (Cell ρ γ ν), (∀ c ∈ cs, CellK P N G H k c) → ∀ i, (cellAt b cs).val = some i → P k i
  | [], _, i, h => by simp [cellAt] at h
  | c :: cs, hc, i, h => by
    simp only [cellAt, val_bind, val_ite] at h
    split_ifs at h
    · exact cellAt_count b cs (fun c h => hc c (List.mem_cons_of_mem _ h)) i h
    · obtain rfl := Option.some.inj h; exact (hc c List.mem_cons_self).1

omit M in
theorem inputsAt_count (a b : ℤ) : ∀ Ls : List (Line ρ γ ν), (∀ L ∈ Ls, LineK P N G H k L) → (inputsAt a b Ls).val.length ≤ Ls.length ∧ ∀ p ∈ (inputsAt a b Ls).val, |p.1| ≤ H ∧ P k p.2
  | [], _ => ⟨le_rfl, fun p hp => by simp [inputsAt] at hp⟩
  | L :: Ls, h => by
    obtain ⟨il, ih⟩ := inputsAt_count a b Ls fun L hL => h L (List.mem_cons_of_mem _ hL)
    obtain ⟨h0, h1⟩ := h L List.mem_cons_self
    simp only [inputsAt, val_bind, val_ite]
    split_ifs
    · cases hc : (cellAt b L.run.cells).val with
      | none => exact ⟨il.trans (Nat.le_succ _), ih⟩
      | some i =>
        refine ⟨by simp only [val_pure, List.length_cons]; omega, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨h1.2, cellAt_count b _ h0.1 i hc⟩
        · exact ih p hp
    · exact ⟨il.trans (Nat.le_succ _), ih⟩

theorem putAt_count (b : ℤ) {g : γ} {y : ν} (hg : G k g) (hy : N 0 y) : ∀ cs : List (Cell ρ γ ν), (∀ c ∈ cs, CellK P N G H k c) → ∀ c ∈ (putAt b g y cs).val, CellK P N G H k c
  | [], _, c, hc => by simp [putAt] at hc
  | c₀ :: cs, h, c, hc => by
    simp only [putAt, val_bind, val_ite] at hc
    split_ifs at hc <;> rcases List.mem_cons.1 hc with rfl | hc
    · exact h _ List.mem_cons_self
    · exact putAt_count b hg hy cs (fun c h' => h c (List.mem_cons_of_mem _ h')) c hc
    · exact ⟨(h c₀ List.mem_cons_self).1, M.moreN (Nat.zero_le k) hy, hg, (h c₀ List.mem_cons_self).2.2.2⟩
    · exact h c (List.mem_cons_of_mem _ hc)

theorem renew_count (a b : ℤ) {g : γ} (hg : G k g) : ∀ (Ls : List (Line ρ γ ν)) (ys : List ν), (∀ y ∈ ys, N 0 y) → (∀ L ∈ Ls, LineK P N G H k L) →
    ∀ L ∈ (renew a b g ys Ls).val, LineK P N G H k L
  | [], ys, _, _, L, hL => by cases ys <;> simp [renew] at hL
  | L₀ :: Ls, [], _, h, L, hL => h L (by simpa [renew] using hL)
  | L₀ :: Ls, y :: ys, hy, h, L, hL => by
    have h' : ∀ L ∈ Ls, LineK P N G H k L := fun L hL => h L (List.mem_cons_of_mem _ hL)
    obtain ⟨h0, h1⟩ := h L₀ List.mem_cons_self
    simp only [renew, val_bind, val_ite] at hL
    split_ifs at hL <;> rcases List.mem_cons.1 hL with rfl | hL
    · exact ⟨⟨putAt_count M b hg (hy y List.mem_cons_self) _ h0.1, h0.2⟩, h1⟩
    · exact renew_count a b hg Ls ys (fun y h => hy y (List.mem_cons_of_mem _ h)) h' L hL
    · exact ⟨h0, h1⟩
    · exact renew_count a b hg Ls (y :: ys) hy h' L hL

omit M in
theorem renew_length (a b : ℤ) (g : γ) : ∀ (Ls : List (Line ρ γ ν)) (ys : List ν), (renew a b g ys Ls).val.length = Ls.length
  | [], ys => by cases ys <;> rfl
  | L :: Ls, [] => rfl
  | L :: Ls, y :: ys => by
    simp only [renew, val_bind, val_ite]
    split_ifs <;> simp only [val_bind, val_pure, List.length_cons, renew_length a b g Ls]

/-- **New installations** add nothing, at any date `k ≤ m`. -/
theorem refresh_count (hk : k ≤ m) {lo hi : ℤ} (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) (d : ℕ) : ∀ (ss : List (Slab γ)) (Ls : List (Line ρ γ ν)), (∀ s ∈ ss, SlabK (G k) H s) → Ls.length ≤ r₀ →
    (∀ L ∈ Ls, LineK P N G H k L) → let r := (Route.refresh K lo hi d ss Ls).val; (∀ s ∈ r.1, SlabK (G k) H s) ∧ r.2.length = Ls.length ∧ ∀ L ∈ r.2, LineK P N G H k L
  | [], Ls, _, _, h => ⟨by simp [Route.refresh], rfl, h⟩
  | s :: ss, Ls, hs, hl, h => by
    obtain ⟨r1, rl, r2⟩ := refresh_count hk hlo hhi d ss Ls (fun s h => hs s (List.mem_cons_of_mem _ h)) hl h
    obtain ⟨-, sa, sab, sb, sf⟩ := hs s List.mem_cons_self
    have l := sf.list sab
    obtain ⟨i1, i2⟩ := inputsAt_count s.a s.b _ r2
    simp only [Route.refresh, val_bind, val_ite]
    split_ifs
    · obtain ⟨g1, g2⟩ := M.build ⟨s.a, s.b, lo, hi⟩ (inputsAt s.a s.b (Route.refresh K lo hi d ss Ls).val.2).val s.pts.list.val ⟨sa, sb, hlo, hhi, l, sab⟩ (by omega) fun p hp =>
        ⟨(i2 p hp).1, M.moreP hk (i2 p hp).2⟩
      have g1 := M.moreG (Nat.zero_le k) g1
      refine ⟨fun x hx => ?_, (renew_length ..).trans rl, renew_count M s.a s.b g1 _ _ g2 r2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨g1, sa, sab, sb, fill_fair _ fun z hz => (l.2 z hz).2.2⟩
      · exact r1 x hx
    · refine ⟨fun x hx => ?_, rl, r2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hs _ List.mem_cons_self
      · exact r1 x hx

/-- New installations in a family. -/
theorem renewal_count {F : Family ρ γ ν} (h : FamK P N G H r₀ k F) (hk : k ≤ m) (d : ℕ) : FamK P N G H r₀ k (F.refresh K d).val := by
  obtain ⟨a, l, b⟩ := refresh_count M hk h.lo h.hi d _ _ h.slabs h.num h.lines
  exact ⟨b, l.trans_le h.num, a, h.lo, h.hi⟩

/-- **One phase at a family.** -/
theorem push_count {F : Family ρ γ ν} (h : FamK P N G H r₀ k F) (hk : k + 1 ≤ m) (d : ℕ) {z : Point} (hz : |z.2| ≤ H) (up : Bool) (es : List Wave) :
    FamK P N G H r₀ (k + 1) (F.push K d z up es).val.1 := renewal_count M (edit_count M h hz up es).1 hk d

end RangeLIS.BelowHalf.Route
