module

public import RangeLIS.BelowHalf.SizeLayers

/-!
# Two lengths, in every state (2): the terms, the epoch and the frame

`SizeLayers.lean` says what is counted: the layers of a high term and the breakpoints of a selector (`Piece.Shape`). Here: every term of every epoch of a frame has `TermLayers`.
**To cite: `layers_run`**, for any array, any random bits and any legal phases, together with the sizes (`FrameSize`); `TermLayers` is what one gets for one term.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS Route
open Odds (gridN)
open Scale (side)
open Piece (Layered Shape build_layered installed_thin innerK)

variable {env : Env} {k : ℕ}

/-- **A term after at most `k` phases**: its small pieces with all their numbers and with at most `env.ws.length` layers in a high term, and few breakpoints. -/
def TermLayers (env : Env) (k : ℕ) : (joinT leafTerms lowTerms highTerms).State → Prop
  | .leaf x => Shape env.ws.length (4 * leafH env.n + 7) x.s ∧ x.q.ws = env.ws
  | .low x => ∃ j ≤ k, LowRun env (NameK env env.E) (VerL env env.E) (TktL env env.E) env.E j x
  | .high x => ∃ j ≤ k, HighRun env (NameK env env.E) (VerL env env.E) j x

theorem TermLayers.mono {k' : ℕ} (h : k ≤ k') : ∀ {s : (joinT leafTerms lowTerms highTerms).State}, TermLayers env k s → TermLayers env k' s
  | .leaf _, h => h
  | .low _, ⟨j, a, b⟩ => ⟨j, a.trans h, b⟩
  | .high _, ⟨j, a, b⟩ => ⟨j, a.trans h, b⟩

/-- A new installation of a leaf. -/
theorem leaf_shape (env : Env) {t : Term} (h1 : |t.l| ≤ leafH env.n) (h2 : |t.w| ≤ leafH env.n) {Z : List Point} (hZ : Spread (leafH env.n) Z) (hl : Z.length ≤ 2 * leafH env.n + 1) :
    Shape env.ws.length (4 * leafH env.n + 7) (Piece.build innerK (leafSpot env t) (noInk (leafSpot env t)) Z).val.1 :=
  ⟨build_layered innerK (leafSpot env t) _ _, installed_thin innerK (leafSpot env t) _ h1 h2 (fun z hz => ⟨(hZ z hz).1.trans (by omega), (hZ z hz).2⟩) hl
    (by change |(0 : ℤ)| ≤ _; simp; omega) (by change |(0 : ℤ)| ≤ _; simp; omega)⟩

theorem term_layers_new (hW : env.Large) {e : Entry} (he : Seated env e) : TermLayers env 0 ((joinT leafTerms lowTerms highTerms).build env e).val := by
  cases k : e.term.kind with
  | leaf =>
    have q : ((joinT leafTerms lowTerms highTerms).build env e).val = .leaf (leafTerms.build env e).val := by simp only [joinT, k]; rfl
    rw [q]
    have g := grid_leaf env.n
    have x := hW.wide.X
    have y := hW.short
    obtain ⟨s1, s2, s3⟩ := he.within.span
    exact ⟨leaf_shape env (by rw [abs_le]; omega) (by rw [abs_le]; omega) (fun z hz => by obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.within.cols z hz; rw [abs_le, abs_le]; omega) (by have := he.few; omega), rfl⟩
  | low =>
    have q : ((joinT leafTerms lowTerms highTerms).build env e).val = .low (lowTerms.build env e).val := by simp only [joinT, k]; rfl
    rw [q]
    exact ⟨0, le_rfl, low_run_new (layer_meter env _) hW.wide he.within he.mid.1⟩
  | high =>
    have q : ((joinT leafTerms lowTerms highTerms).build env e).val = .high (highTerms.build env e).val := by simp only [joinT, k]; rfl
    rw [q]
    exact ⟨0, le_rfl, high_run_new (layer_meter env _) hW.wide he.within⟩

theorem term_layers_push (hW : env.Large) (hk : k + 1 ≤ env.E) {z : Point} (hz : OnGrid env z) (up : Bool) : ∀ {s : (joinT leafTerms lowTerms highTerms).State},
    TermSize env k s → TermLayers env k s → TermLayers env (k + 1) ((joinT leafTerms lowTerms highTerms).edit env s z up).val := by
  intro s sz h
  match s, sz, h with
  | .leaf y, ⟨j, hj, b⟩, ⟨h, q⟩ =>
    have g := grid_leaf env.n
    have x := hW.wide.X
    obtain ⟨t, e, t1, t2⟩ := b.spot
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    have one : ∀ {Z : List Point}, Spread (leafH env.n) Z → Spread (leafH env.n) (z :: Z) := fun hZ p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩) (hZ p)
    have i1 : Spread (leafH env.n) (if up then z :: y.ins else y.ins) := by split_ifs <;> first | exact one b.ins | exact b.ins
    have i2 : (if up then z :: y.ins else y.ins).length ≤ y.ins.length + 1 := by split_ifs <;> simp
    obtain ⟨m1, m2⟩ := merge_sub y.base (if up then z :: y.ins else y.ins) (if up then y.outs else z :: y.outs)
    have f1 := b.few.1
    have f2 := hW.short
    change Shape _ _ (LeafSt.push innerK y z up).val.s ∧ (LeafSt.push innerK y z up).val.q.ws = _
    simp only [LeafSt.push, val_bind]
    by_cases a : y.age + 1 < y.q.T
    · rw [if_pos a]; exact ⟨h, q⟩
    · rw [if_neg a]
      simp only [val_bind]
      rw [e]
      exact ⟨leaf_shape env t1 t2 (fun p hp => (m1 p hp).elim (i1 p) (b.base p)) (by omega), rfl⟩
  | .low y, _, ⟨j, a, b⟩ => exact ⟨j + 1, by omega, low_run_push (layer_meter env _) b (by omega) hz.2 up⟩
  | .high y, _, ⟨j, a, b⟩ => exact ⟨j + 1, by omega, high_run_push (layer_meter env _) hW.wide b (by omega) hz.2 up⟩

/-- **All terms of an epoch.** -/
def EpochLayers (env : Env) (k : ℕ) (G : epochS.State) : Prop := ∀ (i : ℕ) s, G.terms.getD i none = some s → TermLayers env k s

theorem epoch_layers_new (hW : env.Large) (hB : 2 ≤ env.B) (hS : 0 < env.S) {Z : List Point} (hs : Sorted Z) (hZ : ∀ z ∈ Z, OnGrid env z) (hn : Z.length ≤ env.n) :
    EpochLayers env 0 (epochS.opn env Z).val := by
  have p := part_new hB hS hs hZ hn
  have l := (listS_spec (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1 []).1
  rw [List.append_nil] at l
  intro i s h
  simp only [epochS, epochOps, val_bind, val_pure, val_traverseL, val_toArrayL, l] at h
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at h
  cases he : (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1.entries[i]? with
  | none => rw [he] at h; simp at h
  | some e =>
    rw [he] at h
    obtain rfl : _ = s := by simpa using h
    exact term_layers_new hW (p.entries e (List.mem_of_getElem? he))

theorem editAll_layers (hW : env.Large) (hk : k + 1 ≤ env.E) {z : Point} (hz : OnGrid env z) (up : Bool) : ∀ (es : List Entry) (A : Array (Option (joinT leafTerms lowTerms highTerms).State)),
    (es.map Entry.id).Nodup → (∀ (i : ℕ) s, A.getD i none = some s → TermLayers env (k + 1) s ∧ (i ∈ es.map Entry.id → TermSize env k s ∧ TermLayers env k s)) →
      ∀ (i : ℕ) s, (editAll (joinT leafTerms lowTerms highTerms) env z up es A).val.getD i none = some s → TermLayers env (k + 1) s
  | [], A, _, h => fun i s e => (h i s e).1
  | e :: es, A, nd, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [editAll]
    simp only [val_bind]
    cases ha : A.getD e.id none with
    | none => exact editAll_layers hW hk hz up es A n2 fun i s q => ⟨(h i s q).1, fun m => (h i s q).2 (List.mem_cons_of_mem _ m)⟩
    | some s =>
      simp only [val_bind, val_writeA]
      have new := term_layers_push hW hk hz up ((h _ s ha).2 (by simp)).1 ((h _ s ha).2 (by simp)).2
      refine editAll_layers hW hk hz up es (A.setIfInBounds e.id (some ((joinT leafTerms lowTerms highTerms).edit env s z up).val)) n2 fun i s' q => ?_
      by_cases hi : e.id = i
      · subst hi
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_pos rfl] at q
        split_ifs at q
        · obtain rfl : _ = s' := by simpa using q
          exact ⟨new, fun m => absurd m n1⟩
        · simp at q
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_neg hi, ← Array.getD_eq_getD_getElem?] at q
        exact ⟨(h i s' q).1, fun m => (h i s' q).2 (List.mem_cons_of_mem _ m)⟩

theorem epoch_layers_push (hW : env.Large) (hk : k + 1 ≤ env.E) {z : Point} (hz : OnGrid env z) (up : Bool) {G : epochS.State} (p : EpochSize env k G) (h : EpochLayers env k G) :
    EpochLayers env (k + 1) (epochS.push env G z up).val := by
  obtain ⟨Z, Q, sp⟩ := p.part.shape
  have nd : ((incidentS z.2 G.part).val.map Entry.id).Nodup := by
    rw [(incidentS_spec sp z.2 (Account.heights_lt env.n)).1]
    exact (List.filter_sublist.map Entry.id).nodup (by rw [p.part.nums]; exact List.nodup_range')
  exact editAll_layers hW hk hz up (incidentS z.2 G.part).val G.terms nd fun i s q => ⟨(h i s q).mono (Nat.le_succ k), fun _ => ⟨p.terms i s q, h i s q⟩⟩

/-! ### The frame -/

/-- **The epoch of a frame.** -/
def FrameLayers (env : Env) (F : Frame epochS.State) : Prop := ∀ x, F.live = some x → EpochLayers env F.age x

variable {n Y : ℕ} {ws : List ℕ}

theorem renew_layers (hn : 1 ≤ n) (hY : Y ≤ 24 * n) {M : Array (Option ℕ)} (hM : Proper n M.toList) (hl : 2 * M.toList.length = Y) :
    EpochLayers (Env.std n (side n) Y ws) 0 (renewS epochS (Env.std n (side n) Y ws) M).val := by
  have R2 := Scale.two_le_side n
  have e : (renewS epochS (Env.std n (side n) Y ws) M).val = (epochS.opn (Env.std n (side n) Y ws) (gridOf M.toList)).val := by simp only [renewS, val_bind, (pointsS_spec M).1]
  rw [e]
  refine epoch_layers_new (std_large hn hY ws) (by change 2 ≤ 256; norm_num) (by change 0 < W⟮side n⟯; positivity) (gridOf_sorted _) (fun z hz => ?_) ((length_gridOf _).trans_le hM.length_le)
  obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := gridOf_bounds hM z hz
  have w : wide M.toList = Y := by unfold wide; exact_mod_cast hl
  rw [w] at a2
  exact ⟨⟨by omega, a2⟩, by omega, a4⟩

/-- **One phase of the frame.** -/
theorem frame_layers (hn : 1 ≤ n) (hY : Y ≤ 24 * n) {U : ℕ} {f : Slots} (hf : Proper n f) (hl : 2 * f.length = Y) {F : Frame epochS.State} (h : FrameSize (Env.std n (side n) Y ws) U f F)
    (g : FrameLayers (Env.std n (side n) Y ws) F) {z : Phase} (hz : z.Ok n f) : FrameLayers (Env.std n (side n) Y ws) (pushF epochS F z).val := by
  have L := std_large hn hY ws
  have m : (mirS F.mirror z).val.toList = Phase.act f z := by rw [(mirS_spec _ _).1, h.mirror]
  have fresh := renew_layers (ws := ws) hn hY (M := (mirS F.mirror z).val) (by rw [m]; exact hf.act hz) (by rw [m]; simpa [Phase.act] using hl)
  intro y hy
  cases hx : F.live with
  | none => simp [pushF, hx, Frame.off] at hy
  | some x =>
    have grow := epoch_layers_push L (h.tame.env_eq ▸ h.tame.age : F.age + 1 ≤ (Env.std n (side n) Y ws).E) (on_grid (ws := ws) hf hl hz) z.fill (h.live x hx) (g x hx)
    simp only [pushF, hx, val_bind] at hy ⊢
    cases hr : (Guard.meterS (F.credit + F.U) (epochS.push F.env x z.head z.fill)).val with
    | none => simp [hr, Frame.off] at hy
    | some r =>
      obtain ⟨a, u⟩ := r
      have ha := (Guard.meterS_some hr).1
      simp only [hr] at hy ⊢
      by_cases c : F.age + 1 < F.env.E
      · simp only [c, if_true, val_pure] at hy ⊢
        obtain rfl : a = y := by simpa using hy
        rw [ha, h.tame.env_eq]; exact grow
      · simp only [c, if_false, val_bind, val_pure, Guard.stopS_val] at hy ⊢
        split_ifs at hy
        obtain rfl : _ = y := by simpa using hy
        rw [h.tame.env_eq]; exact fresh

/-- **After any legal phases**: the sizes and the layers. -/
theorem frame_both {K e a c : ℕ} (hn : 1 ≤ n) (hY : Y ≤ 24 * n) {U : ℕ} : ∀ (zs : List Phase) {f : Slots} {F : Frame epochS.State}, Proper n f → 2 * f.length = Y → Legal n f zs →
    FrameSize (Env.std n (side n) Y ws) U f F → FrameLayers (Env.std n (side n) Y ws) F →
      FrameSize (Env.std n (side n) Y ws) U (after f zs) ((index epochS K e a c).pushS F zs).val ∧ FrameLayers (Env.std n (side n) Y ws) ((index epochS K e a c).pushS F zs).val
  | [], f, F, _, _, _, h, g => ⟨h, g⟩
  | z :: zs, f, F, hf, hl, hz, h, g => frame_both hn hY zs (hf.act hz.1) (by simpa [Phase.act] using hl) hz.2 (frame_push hn hY hf hl h hz.1) (frame_layers hn hY hf hl h g hz.1)

/-- **To cite.** From the first state of the index on `n ≥ 1` cells, with any random bits, after any legal phases: all sizes, and the number of layers. -/
theorem layers_run (K e a c : ℕ) (bits : List Bool) (hn : 1 ≤ n) {own : Array (Option ℕ)} (ho : own.size ≤ 12 * n) (hp : Proper n own.toList) {zs : List Phase} (hz : Legal n own.toList zs) :
    let env := Env.std n (side n) (2 * own.size) (Odds.drawS a c n bits).val
    let F := ((index epochS K e a c).pushS (startF epochS K e a c bits n own).val zs).val
    FrameSize env (cap K e n) (after own.toList zs) F ∧ FrameLayers env F := by
  refine frame_both hn (by omega) zs hp (by rw [Array.length_toList]) hz (frame_new K e a c bits hn ho hp) fun x hx => ?_
  rw [start_val] at hx ⊢
  simp only [Guard.stopS_val] at hx
  split_ifs at hx
  obtain rfl : _ = x := by simpa using hx
  exact renew_layers hn (by omega) hp (by rw [Array.length_toList])

end RangeLIS.BelowHalf.Frame
