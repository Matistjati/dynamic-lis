module

public import RangeLIS.BelowHalf.SizeBounds
public import RangeLIS.BelowHalf.SizeWords

/-!
# From the clauses of `Size*.lean` to `Words`: vectors, names, indices, small pieces, tickets

`Big n E B`: the number `B` is large enough for all bounds of an epoch with `E` phases. Each theorem turns a clause (`VecK`, `NameK`, `VerG`, `TktG`, `Near`) into the condition of `Words` for the
same type. The count of the changes is at most `4 E + highN n`, the one of the private copy of a query.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Words

open Steps WaveLIS Frame
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock (SegMap)
open Odds (gridN)
open Route (Root)

/-- `B` is large enough for all numbers inside an index of the size `H`, `n` after at most `k` events. -/
def Deep (H n k : ℕ) (B : ℤ) : Prop :=
  DynLIS.CubeBlock.K9.cap (Piece.span H n) (2 * H + 1) ≤ B ∧ DynLIS.CubeBlock.K9.grown (Piece.span H n) (2 * H + 1) k ≤ B

/-- What `B` must be at least. -/
structure Big (n E : ℕ) (B : ℤ) : Prop where
  slim : 6 * coordN n ^ 3 + 2 ≤ B
  cell : Piece.cap (highN n + E) (readN n) (coordN n) + 10 * ((4 * E + highN n : ℕ) : ℤ) ≤ B
  wave : waveN n E + 2 * gridN n ≤ B
  par : 256 ≤ B ∧ (E : ℤ) ≤ B
  inner : Deep (gridN n) (gridN n) (4 * E + highN n) B

variable {n E k : ℕ} {B Y : ℤ}

theorem coord_ge (n : ℕ) : 258 ≤ coordN n ∧ coordN n = 2 * gridN n + 2 := by unfold coordN gridN; push_cast; omega

/-- The rough consequences. -/
theorem Big.coord (h : Big n E B) : 4 * coordN n ≤ B := by
  have c := (coord_ge n).1
  have s := h.slim
  have : 6 * coordN n * 1 ≤ 6 * coordN n * coordN n ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by omega)
  have e : 6 * coordN n * coordN n ^ 2 = 6 * coordN n ^ 3 := by ring
  omega

theorem Big.grid (h : Big n E B) : 4 * (gridN n : ℤ) + 4 ≤ B := by have := h.coord; have := (coord_ge n).2; omega

theorem Big.high (h : Big n E B) : 0 ≤ readN n ∧ (highN n : ℤ) + E + 2 * ((4 * E + highN n : ℕ) : ℤ) ≤ B := by
  have r := readN_pos n; have c := h.cell; have d := (coord_ge n).1
  refine ⟨r, ?_⟩
  unfold Piece.cap Sel.Seed.bound at c; push_cast at c ⊢; omega

/-! ### Stores -/

theorem node_of : ∀ (t : Store.Node), (∀ x ∈ t.nums, |x| ≤ B) → node B t
  | .cold, _ => trivial
  | .flat v, h => h v (by simp [Store.Node.nums])
  | .tag k m l r, h => ⟨h k (by simp [Store.Node.nums]), h m (by simp [Store.Node.nums]), node_of l fun x hx => h x (by simp [Store.Node.nums, hx]), node_of r fun x hx => h x (by simp [Store.Node.nums, hx])⟩

theorem vec_of {H : ℤ} {v : Store.Vec} (h : v.In H) (hn : ∀ x ∈ v.t.nums, |x| ≤ B) (h2 : 2 ≤ H) (hB : 2 * H + 1 ≤ B) : vec B v := by
  obtain ⟨a, b, c⟩ := h
  have := lg_self (x := (2 * H).toNat) (by omega)
  exact ⟨a.trans (by omega), b.trans (by omega), by omega, node_of _ hn⟩

theorem table_of {α : Type} {f : α → Prop} {T : Store.Table α} (h : T.Slim Y) (hf : ∀ i x, (T.get i).val = some x → f x) (hY : 1 ≤ Y) (hB : 6 * Y ^ 3 + 2 ≤ B) : table B f T := by
  obtain ⟨a, b, c, d⟩ := h
  have y : 1 ≤ Y ^ 3 := one_le_pow₀ hY
  have := lg_self (x := (6 * Y ^ 3 + 1).toNat) (by omega)
  exact ⟨by rw [a, abs_zero]; omega, b.trans (by omega), by omega, fun x hx => let ⟨i, _, e⟩ := d.look x hx; hf i x e⟩

theorem look_leaves {α : Type} (i : ℤ) : ∀ (t : Store.Arr α) (a b : ℤ) (x : α), (t.look i a b).val = some x → x ∈ t.leaves
  | .nil, _, _, _, h => by simp [Store.Arr.look] at h
  | .leaf y, _, _, x, h => by
    simp only [Store.Arr.look, val_bind, val_pure, Option.some.injEq] at h
    exact List.mem_singleton.2 h.symm
  | .node l r, a, b, x, h => by
    simp only [Store.Arr.look, val_bind, val_ite] at h
    split_ifs at h
    · exact List.mem_append_left _ (look_leaves i l _ _ x h)
    · exact List.mem_append_right _ (look_leaves i r _ _ x h)

/-- What a reader finds at any index has the property of the entries. -/
theorem table.found {α : Type} {f : α → Prop} {T : Store.Table α} (h : table B f T) (i : ℤ) (x : α) (e : (T.get i).val = some x) : f x := h.2.2.2 x (look_leaves i T.t _ _ x e)

theorem seg_of {V : ℤ} (hV : V ≤ B) : ∀ (t : DynLIS.CubeBlock.K3.Seg), Store.Seg.In V t → seg B t
  | .leaf _, h => le_trans h hV
  | .node l r, h => ⟨seg_of hV l h.1, seg_of hV r h.2⟩

theorem map_of {V : ℤ} {N : ℕ} {m : SegMap} (h : Store.Map.In N V m) (hV : V ≤ B) (hN : 3 ≤ N) (hB : 2 * (N : ℤ) + 1 ≤ B) : segMap B m := by
  obtain ⟨a, b, c⟩ := h
  have w := DynLIS.CubeBlock.K3.wide_spec N
  have w' := (DynLIS.CubeBlock.K3.wide_aux N).2.2.1
  have := lg_self hN
  exact ⟨by rw [b]; omega, by rw [c, abs_of_nonneg (by omega)]; omega, seg_of hV _ a⟩

theorem mask_of {V : ℤ} {N : ℕ} {D : Store.Mask} (h : D.In N V) (hV : V ≤ B) (hN : 3 ≤ N) (hB : 2 * (N : ℤ) + 1 ≤ B) : mask B D := by
  obtain ⟨⟨a, b, c, d⟩, a', b', c', d'⟩ := h
  exact ⟨⟨map_of a hV hN hB, map_of b hV hN hB, map_of c hV hN hB, map_of d hV hN hB⟩, map_of a' hV hN hB, map_of b' hV hN hB, map_of c' hV hN hB, map_of d' hV hN hB⟩

/-! ### Vectors -/

theorem halves_of {N : ℕ} (hN : (N : ℤ) ≤ B) : ∀ (H : DynLIS.CubeBlock.K4.Halves), (∀ x ∈ H.nums, |x| ≤ B) → H.Links N → halves B H
  | .nil, _, _ => trivial
  | .node m arr lo hi, h, ⟨h1, h2, h3, h4⟩ => by
    have tgt : ∀ {r : DynLIS.CubeBlock.K4.Ref}, DynLIS.CubeBlock.K4.Ref.To N r → ∀ t, r.1 = some t → (t : ℤ) ≤ B := fun h t e => le_trans (by exact_mod_cast h t e) hN
    refine ⟨le_trans (by exact_mod_cast h1) hN, fun c hc => ?_, halves_of hN lo (fun x hx => h x ?_) h3, halves_of hN hi (fun x hx => h x ?_) h4⟩
    · have m : ∀ x ∈ [c.val, c.lo.2, c.hi.2], |x| ≤ B := fun x hx => h x (by
        simp only [DynLIS.CubeBlock.K4.Halves.nums, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨c, by simpa using hc, hx⟩)
      exact ⟨m _ (by simp), ⟨tgt (h2 c hc).1, m _ (by simp)⟩, tgt (h2 c hc).2, m _ (by simp)⟩
    all_goals simp only [DynLIS.CubeBlock.K4.Halves.nums, List.mem_append]; simp [hx]

theorem snap_of {N : ℤ} {S : DynLIS.CubeBlock.K4.Snap} (h : S.Box Y) (t : S.tree.In N) (hY : Y ≤ B) (hN : N ≤ B) (h2 : 2 ≤ B) (hs : (S.spots.size : ℤ) ≤ B) : snap B S := by
  obtain ⟨t1, ⟨m, t2, t3⟩, t4⟩ := t
  exact ⟨h.top.trans hY, fun p hp => ⟨(h.src p hp).1.trans hY, (h.src p hp).2.trans hY⟩, fun s hs => by
    obtain ⟨a, b, c, d⟩ := h.spots s hs; exact ⟨a.trans hY, b.trans hY, c.trans hY, by omega⟩, halves_of (t2.trans hN) _ (fun x hx => (t1 x hx).trans hN) t3, t4.trans hN, hs⟩

theorem root_of (b : Big n E B) (hk : k ≤ 4 * E + highN n) {r : Root} (h : VecK n k r) : root B r := by
  have g := b.grid; have c := b.coord; have d := coord_ge n; have w := b.high.2
  have hk' : (k : ℤ) ≤ ((4 * E + highN n : ℕ) : ℤ) := by exact_mod_cast hk
  refine ⟨snap_of h.2.snap h.2.tree (by omega) (by omega) (by omega) (h.2.spots.trans (by omega)), by have := h.2.num; omega, h.2.col.trans (by omega), vec_of h.2.ends (fun x hx => ?_) (by omega) (by omega)⟩
  exact (h.1.2.stored (by omega) x hx).trans (by omega)

/-! ### Names -/

theorem cell_of (b : Big n E B) (hk : k ≤ 4 * E + highN n) {C : Piece.Cell} (h : C.After (Piece.cap (highN n + E) (readN n) (coordN n)) (highN n + E) k) (s : C.Sites (coordN n)) : cell B C := by
  have c := b.coord; have d := coord_ge n; obtain ⟨r, w⟩ := b.high; have u := b.cell
  have hk' : (k : ℤ) ≤ ((4 * E + highN n : ℕ) : ℤ) := by exact_mod_cast hk
  have p : 0 ≤ Piece.cap (highN n + E) (readN n) (coordN n) := by unfold Piece.cap Sel.Seed.bound; omega
  have m := h.stored p
  simp only [List.mem_append] at m
  obtain ⟨e1, e2, e3, e4⟩ := s.ends
  refine ⟨s.num.trans (by omega), s.lo.trans (by omega), s.hi.trans (by omega), h.1.trans (by omega), s.x0.trans (by omega), vec_of e1 (fun x hx => ?_) (by omega) (by omega),
    vec_of e2 (fun x hx => ?_) (by omega) (by omega), vec_of e3 (fun x hx => ?_) (by omega) (by omega), vec_of e4 (fun x hx => ?_) (by omega) (by omega)⟩
  · exact (m x (by simp [hx])).trans (by omega)
  · exact (m x (by simp [hx])).trans (by omega)
  · exact (m x (by simp [hx])).trans (by omega)
  · exact (m x (by simp [hx])).trans (by omega)

theorem getD_of {α : Type} {a : Array (Option α)} {x : α} (h : some x ∈ a) : ∃ i : ℕ, a.getD i none = some x := by
  obtain ⟨i, hi, e⟩ := Array.getElem_of_mem h
  exact ⟨i, by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, e]; rfl⟩

theorem name_of {env : Env} (b : Big env.n E B) (hk : k ≤ 4 * E + highN env.n) {v : NameI} (h : NameK env E k v) : name B v := by
  have g := b.grid; have c := b.coord; have d := coord_ge env.n; have w := b.high.2
  have hk' : (k : ℤ) ≤ ((4 * E + highN env.n : ℕ) : ℤ) := by exact_mod_cast hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5, h6⟩ := h
  have i : |v.i| ≤ B := by have := h3.num; rw [abs_le]; omega
  refine ⟨i, by rw [h3.same]; exact i, h3.low.trans (by omega), vec_of h3.ends (fun x hx => (h1.stored (by omega) x hx).trans (by omega)) (by omega) (by omega), table_of h5 (fun j N e => ?_) (by omega) b.slim⟩
  have a := h2 j N e
  have s := h6 j N e
  cases N with
  | short C => exact cell_of b hk a s
  | high Cs => exact fun C hC => by obtain ⟨j, e⟩ := getD_of hC; exact ⟨cell_of b hk (a j C e).1 (s j C e).1, cell_of b hk (a j C e).2 (s j C e).2⟩

/-! ### Short and leg indices -/

/-- **All numbers inside the indices of one term.** -/
theorem index_of {H N k' : ℕ} (d : Deep H N k' B) (hk : k ≤ k') : ∀ {G : Piece.TermGeo Piece.ShortX Piece.LegX}, Piece.IndexSize H N k G → index B G := by
  have g := (DynLIS.CubeBlock.K9.grown_mono (P := Piece.span H N) (m := 2 * H + 1) hk).trans d.2
  intro G h
  cases G with
  | short s => exact DynLIS.CubeBlock.Nums.whole_mono d.1 g h.nums
  | high Ls =>
    intro s hs
    obtain ⟨i, e⟩ := getD_of hs
    exact DynLIS.CubeBlock.Nums.face_mono d.1 g (h i s e).nums

/-! ### Installations -/

theorem term_of {t : Term} (h : t.In Y) (hY : Y ≤ B) : term B t := ⟨h.1.trans hY, h.2.1.trans hY, h.2.2.1.trans hY, h.2.2.2.trans hY⟩

theorem part_of : ∀ (p : Part), (∀ e ∈ p.entries, entry B e) → (∀ c ∈ p.divs, |c| ≤ B) → part B p
  | .leaf e, h, _ => h e (by simp [Part.entries])
  | .node c es l r, h, d => ⟨d c (by simp [Part.divs]), fun e he => h e (by simp [Part.entries, he]), part_of l (fun e he => h e (by simp [Part.entries, he])) fun x hx => d x (by simp [Part.divs, hx]),
      part_of r (fun e he => h e (by simp [Part.entries, he])) fun x hx => d x (by simp [Part.divs, hx])⟩

theorem tree_of (hY : Y ≤ B) : ∀ (T : Sel.Tree), T.In Y → tree B T
  | .one _ _, h => ⟨h.1.trans hY, h.2.trans hY⟩
  | .two _ _ _ p q, ⟨h1, h2, h3, h4, h5⟩ => ⟨h1.trans hY, h2.trans hY, fun x hx => ⟨(h3 x hx).1.trans hY, (h3 x hx).2.trans hY⟩, tree_of hY p h4, tree_of hY q h5⟩

theorem inst_of {s : Piece.Inst ShortI LegI} (h : Piece.Near Y s) (hi : ∀ (i : ℤ) x, (s.birth.get i).val = some x → index B x.2) (h1 : Y + 2 ≤ B) (h2 : 6 * Y ^ 3 + 2 ≤ B) : inst B s := by
  refine ⟨part_of _ (fun e he => ⟨(h.num e he).trans (by omega), term_of (h.term e he) (by omega), fun p hp => ⟨(h.pts e he p hp).1.trans (by omega), (h.pts e he p hp).2.trans (by omega)⟩⟩)
    fun c hc => (h.divs c hc).trans (by omega), table_of h.tab (fun i x e => ⟨?_, hi i x e⟩) h.pos h2⟩
  obtain ⟨b1, b2⟩ := h.birth i x e
  revert b1 b2
  cases x.1 with
  | short T => exact fun b1 _ => tree_of h1 T (b1 T rfl)
  | high Ls =>
    intro _ b2 L hL
    obtain ⟨j, e⟩ := getD_of hL
    have := b2 Ls rfl j L e
    exact ⟨fun p hp => ⟨(this.marks p hp).1.trans (by omega), (this.marks p hp).2.trans (by omega)⟩, tree_of h1 _ this.one, tree_of h1 _ this.two⟩

/-! ### Versions and tickets -/

theorem spot_of {q : Piece.Spot} {F : Route.Frame} {N T m : ℕ} {ws : List ℕ} {H : ℤ} {Z : List Point} (e : q = Route.spotOf N T ws F m) (hF : Route.Fits H F Z) (h0 : 256 ≤ B) (h1 : (N : ℤ) ≤ B)
    (h2 : (T : ℤ) ≤ B) (h3 : H ≤ B) (h4 : (m : ℤ) ≤ B) (hw : ∀ w ∈ ws, (w : ℤ) ≤ B) : spot B q := by
  subst e
  obtain ⟨f1, f2, f3, f4, -, f6⟩ := hF
  exact ⟨h1, h2, h0, hw, by change |F.x₀| ≤ B; rw [abs_le]; omega, by change |F.x₁| ≤ B; rw [abs_le]; omega, f3.trans h3, f4.trans h3, by change |(0 : ℤ)| ≤ B; rw [abs_zero]; omega,
    by change |(m : ℤ) - 1| ≤ B; rw [abs_le]; omega⟩

theorem ver_of {env : Env} (b : Big env.n E B) (hT : (Route.four env.R : ℤ) ≤ B) (hw : ∀ w ∈ env.ws, (w : ℤ) ≤ B) (hk : k ≤ 4 * E + highN env.n) {g : PieceI} (h : VerG env E k g) : ver B g := by
  have g' := b.grid; have c := b.coord; have d := coord_ge env.n
  obtain ⟨⟨⟨-, h1⟩, h2, h3, -⟩, h4⟩ := h
  obtain ⟨F, e, hF⟩ := h1.spot
  have r : (g.roots.size : ℤ) ≤ gridN env.n := by exact_mod_cast h1.size
  refine ⟨spot_of e hF b.par.1 (by omega) hT (by omega : (gridN env.n : ℤ) ≤ B) (by omega) hw, fun p hp => ?_, fun x hx => ⟨(h1.roots x hx).1.trans (by omega), root_of b (by omega) (h1.roots x hx).2⟩,
    inst_of h2 (fun i x e => index_of b.inner hk (h4.birth i x e)) (by omega) b.slim, table_of h3.slim (fun i G e => index_of b.inner hk (h4.geo i G e)) (by omega) b.slim⟩
  obtain ⟨p1, p2, p3⟩ := hF.2.2.2.2.1.2 p hp
  have := hF.1; have := hF.2.1
  exact ⟨by rw [abs_le]; omega, p3.trans (by omega)⟩

theorem ticket_of {env : Env} (b : Big env.n E B) (hT : (Route.four env.R : ℤ) ≤ B) (hw : ∀ w ∈ env.ws, (w : ℤ) ≤ B) (hk : k ≤ 4 * E + highN env.n) {t : TicketI} (h : TktG env E k t) : ticket B t := by
  have g' := b.grid; have c := b.coord; have d := coord_ge env.n
  obtain ⟨⟨⟨-, -, h1⟩, h2⟩, h3, h4, h5⟩ := h
  refine ⟨ver_of b hT hw hk ⟨h2, h3⟩, table_of h1.old.slim (fun i G e => index_of b.inner hk (h4.geo i G e)) (by omega) b.slim, table_of h1.new.slim (fun i G e => index_of b.inner hk (h5.geo i G e)) (by omega) b.slim, fun x hx =>
    ⟨⟨(h1.num x hx).trans (by have := b.slim; omega), term_of (h1.term x hx) (by omega), fun p hp => ⟨(h1.pts x hx p hp).1.trans (by omega), (h1.pts x hx p hp).2.trans (by omega)⟩⟩, ?_⟩⟩
  have m := h1.masks x hx
  have ok : ∀ {D : Store.Mask}, D.In (gridN env.n) (coordN env.n + gridN env.n + 1) → mask B D := fun h => mask_of h (by omega) (by omega) (by omega)
  revert m
  cases x.2 with
  | short D => exact fun m => ok m
  | high Ds =>
    intro m D hD
    obtain ⟨j, e⟩ := getD_of hD
    have := m j D e
    cases D with
    | one D => exact ok this
    | two D => exact ok this

end RangeLIS.BelowHalf.Words
