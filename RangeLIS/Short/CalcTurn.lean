import RangeLIS.Short.CalcGaps

/-!
# Short proof, thm:calc: one depth of the search for all paths

**Paper:** `sec:calc-helper`, "*Points*": "all blocks of a depth together … For one depth the intervals at a cut form an ordered list."

`GapsOk Ψ P d`: the gaps when `d` depths are to go; `turn_ok`: the turn of each gap is right, and the time; `gaps_next`: the halves again are right.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Turn kids mem_kids kids_sum kids_length kids_pairwise)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open Grp (zipT optT there Opt zipT_spec optT_spec forall_ofFn)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {T : Trio τ} {dep : ℕ}

local notation "EE" => envOf T n C W K X u D dep

theorem allLoad_mono {N P : ℕ} (h : N ≤ P) : allLoad κ cφ cρ C W u D N ≤ allLoad κ cφ cρ C W u D P :=
  Finset.sum_le_sum fun g _ => by unfold load bulk; gcongr

/-- `round_spec` for lists. -/
theorem round_list {ψ M P : ℕ} (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (hd : 4 * n + 4 ≤ 2 ^ dep) (d1 : 1 ≤ dep) (hM : 1 ≤ M)
    {ms : List Mid} (ok : ∀ m ∈ ms, MidOk C W X D ψ m) (ord : ms.Pairwise Mid.Before) (hl : ms.length ≤ P) (hP : P ≤ n ^ 2) (few : 4 * ψ ≤ L W.n ^ 3) :
    List.Forall₂ (Solved C W X u D ψ) ms (roundT EE ms).val ∧ (roundT EE ms).cost ≤ 118 * M * dep ^ 2 * allLoad κ cφ cρ C W u D P := by
  obtain ⟨m, e⟩ := Grp.list_ofFn ms
  have ok' : ∀ i, MidOk C W X D ψ (m i) := fun i => ok _ (by rw [e]; exact (List.mem_ofFn' m _).2 ⟨i, rfl⟩)
  have ord' : (List.ofFn m).Pairwise Mid.Before := e ▸ ord
  obtain ⟨a, a1, a2, a3⟩ := round_spec A hT ⟨ok', Grp.pairwise_ofFn'.1 ord', hl.trans hP, few⟩ hd d1 hM
  rw [← e] at a1 a3
  refine ⟨?_, a3.trans (Nat.mul_le_mul_left _ (allLoad_mono hl))⟩
  rw [a1]; nth_rewrite 1 [e]
  exact Grp.forall_ofFn' a2

/-- The middle pair. -/
theorem cut_spec {g : Gap} (h : g.len = g.pts.length) :
    ((g.pts = [] ∧ (cutG g).val = none) ∨ ∃ l x r, g.pts = l ++ x :: r ∧ l.length = g.len / 2 ∧ (cutG g).val = some (⟨x.1, x.2, g.lo, g.up⟩, l, r)) ∧ (cutG g).cost ≤ g.len + 2 := by
  have e := List.take_append_drop (g.len / 2) g.pts
  unfold cutG
  simp only [val_bind, cost_bind, val_takeL, val_dropL, cost_takeL, cost_dropL]
  cases e' : g.pts.drop (g.len / 2) with
  | nil =>
    refine ⟨Or.inl ⟨?_, rfl⟩, by simp only [cost_pure]; omega⟩
    have := List.drop_eq_nil_iff.1 e'
    exact List.length_eq_zero_iff.1 (by omega)
  | cons x r =>
    rw [e'] at e
    exact ⟨Or.inr ⟨_, x, r, e.symm, by rw [List.length_take]; omega, rfl⟩, by simp only [cost_pure]; omega⟩

variable (C W X D) in
/-- **The gaps of one depth**, `d` depths to go. -/
structure GapsOk (Ψ P d : ℕ) (gs : List Gap) : Prop where
  ok : ∀ g ∈ gs, GapOk C W X D (Ψ - d) g
  ord : gs.Pairwise Gap.Before
  deep : ∀ g ∈ gs, 2 * g.len + 2 ≤ 2 ^ d
  sum : (gs.map Gap.len).sum ≤ P
  num : gs.length ≤ 2 * P + 1

/-- The number of middle pairs. -/
theorem mids_length {f : Gap → Option Mid} : ∀ {gs : List Gap}, (∀ g ∈ gs, ∀ m ∈ f g, 1 ≤ g.len) → (there (gs.map f)).length ≤ (gs.map Gap.len).sum
  | [], _ => by simp
  | g :: gs, h => by
    have ih := mids_length (gs := gs) fun g' hg => h g' (List.mem_cons_of_mem _ hg)
    rw [List.map_cons, List.map_cons, List.sum_cons]
    cases e : f g with
    | none => rw [Grp.there_none]; omega
    | some m => rw [Grp.there_some, List.length_cons]; have := h g List.mem_cons_self m e; omega

theorem zip_turns {S : Gap → Option (Way × ℤ) → Prop} {R : Gap → Turn Gap (List (Way × ℤ)) (Way × ℤ) → Prop} {c : Gap → Option (Mid × List (ℤ × ℤ) × List (ℤ × ℤ))} {gs : List Gap} {A : List (Option (Way × ℤ))} (h : List.Forall₂ S gs A)
    (hR : ∀ g ∈ gs, ∀ a, S g a → R g (turnG g (c g) a)) : List.Forall₂ R gs (List.zipWith (fun p a => turnG p.1 p.2 a) (List.zipWith Prod.mk gs (gs.map c)) A) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hR _ List.mem_cons_self _ h) (ih fun g hg => hR g (List.mem_cons_of_mem _ hg))

/-- **The turn of each gap is right.** -/
theorem turn_ok {Ψ P d M : ℕ} (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (hd : 4 * n + 4 ≤ 2 ^ dep) (d1 : 1 ≤ dep) (hM : 1 ≤ M) (hP : P ≤ n ^ 2) (few : 4 * Ψ ≤ L W.n ^ 3)
    {gs : List Gap} (H : GapsOk C W X D Ψ P d gs) :
    List.Forall₂ (TurnOk C W X u D (Ψ - d)) gs (turnT EE gs).val ∧ (turnT EE gs).cost ≤ 118 * M * dep ^ 2 * allLoad κ cφ cρ C W u D P + 20 * (P + 1) := by
  set c : Gap → Option (Mid × List (ℤ × ℤ) × List (ℤ × ℤ)) := fun g => (cutG g).val with hc
  set f : Gap → Option Mid := fun g => (c g).map Prod.fst with hf
  have cs := fun g hg => cut_spec (H.ok g hg).len
  have mid : ∀ g ∈ gs, ∀ m ∈ f g, ∃ l x r, g.pts = l ++ x :: r ∧ m = ⟨x.1, x.2, g.lo, g.up⟩ := fun g hg m hm => by
    obtain ⟨-, e⟩ | ⟨l, x, r, e, -, e'⟩ := (cs g hg).1
    · simp only [hf, hc, e] at hm; cases hm
    · simp only [hf, hc, e'] at hm; cases hm; exact ⟨l, x, r, e, rfl⟩
  have mem : ∀ m ∈ there (gs.map f), ∃ g ∈ gs, m ∈ f g := fun m hm => by
    have := Grp.mem_there.1 hm; obtain ⟨g, hg, e⟩ := List.mem_map.1 this; exact ⟨g, hg, e⟩
  have ok : ∀ m ∈ there (gs.map f), MidOk C W X D (Ψ - d) m := fun m hm => by
    obtain ⟨g, hg, h⟩ := mem m hm
    obtain ⟨l, x, r, e, rfl⟩ := mid g hg m h
    have G := H.ok g hg
    have mx : x ∈ g.pts := by rw [e]; simp
    exact ⟨(G.pts x mx).1, (G.pts x mx).2, fun w hw => ⟨(G.lo w hw).1, ((G.lo w hw).2 x mx).1, ((G.lo w hw).2 x mx).2⟩, fun w hw => ⟨(G.up w hw).1, ((G.up w hw).2 x mx).1, ((G.up w hw).2 x mx).2⟩, G.loss⟩
  have ord : (there (gs.map f)).Pairwise Mid.Before := by
    unfold there
    rw [List.filterMap_map]
    refine List.pairwise_filterMap.2 (H.ord.imp_of_mem fun {g g'} hg hg' h m hm m' hm' => ?_)
    obtain ⟨l, x, r, e, rfl⟩ := mid g hg m hm
    obtain ⟨l', x', r', e', rfl⟩ := mid g' hg' m' hm'
    obtain ⟨h1, v, hv, w, hw, h2⟩ := h
    exact ⟨h1 x (by rw [e]; simp) x' (by rw [e']; simp), v, hv, w, hw, h2⟩
  have len : (there (gs.map f)).length ≤ P := (mids_length fun g hg m hm => by
    obtain ⟨l, x, r, e, -⟩ := mid g hg m hm
    rw [(H.ok g hg).len, e, List.length_append, List.length_cons]; omega).trans H.sum
  obtain ⟨o1, o2⟩ := optT_spec (U := gs.map f) fun _ => round_list (T := T) (dep := dep) A hT hd d1 hM ok ord len hP (by omega)
  rw [List.length_map] at o2
  have eU : (gs.map c).map (fun c => c.map Prod.fst) = gs.map f := by rw [List.map_map]; rfl
  obtain ⟨z1, z1'⟩ := zipT_spec Prod.mk gs (gs.map c)
  obtain ⟨z2, z2'⟩ := zipT_spec (fun (p : Gap × Option (Mid × List (ℤ × ℤ) × List (ℤ × ℤ))) a => turnG p.1 p.2 a) (List.zipWith Prod.mk gs (gs.map c)) (optT (roundT EE) (gs.map f)).val
  have zl : (List.zipWith Prod.mk gs (gs.map c)).length = gs.length := by simp
  rw [zl] at z2'
  have tv : (traverseL cutG gs).val = gs.map c := val_traverseL _ _
  have tc : (traverseL cutG gs).cost ≤ P + 3 * gs.length + 1 := by
    have : ∀ gs' : List Gap, (∀ g ∈ gs', (cutG g).cost ≤ g.len + 2) → (traverseL cutG gs').cost ≤ (gs'.map Gap.len).sum + 3 * gs'.length + 1 := fun gs' => by
      induction gs' with
      | nil => intro _; simp [traverseL]
      | cons g gs' ih =>
        intro h
        have h1 := h g List.mem_cons_self
        have h2 := ih fun g' hg => h g' (List.mem_cons_of_mem _ hg)
        simp only [traverseL, cost_bind, cost_tick, cost_pure, List.map_cons, List.sum_cons, List.length_cons]; omega
    exact (this gs fun g hg => (cs g hg).2).trans (by have := H.sum; omega)
  constructor
  · unfold turnT
    simp only [val_bind, val_mapL, tv, eU, z1, z2]
    rw [List.forall₂_map_left_iff] at o1
    refine zip_turns o1 fun g hg a ha => ?_
    obtain ⟨e, e'⟩ | ⟨l, x, r, e, el, e'⟩ := (cs g hg).1
    · refine Or.inl ⟨e, ?_⟩
      show turnG g (cutG g).val a = _
      rw [e']; rfl
    · rcases ha with ⟨-, h⟩ | ⟨m, w, h1, rfl, h2⟩
      · simp only [hf, hc, e'] at h; cases h
      · simp only [hf, hc, e'] at h1; cases h1
        refine Or.inr ⟨l, x, r, w, e, el, h2, ?_⟩
        show turnG g (cutG g).val _ = _
        rw [e']; rfl
  · unfold turnT
    simp only [cost_bind, val_bind, val_mapL, cost_mapL, tv, eU, z1, List.length_map]
    have := H.num
    omega

/-- **The next gaps are right again.** -/
theorem gaps_next {Ψ P d : ℕ} {gs : List Gap} (hΨ : d + 1 ≤ Ψ) (H : GapsOk C W X D Ψ P (d + 1) gs) {R : List (Turn Gap (List (Way × ℤ)) (Way × ℤ))} (hR : List.Forall₂ (TurnOk C W X u D (Ψ - (d + 1))) gs R) :
    GapsOk C W X D Ψ P d (kids R) := by
  have inv : ∀ {x y : Gap} {a : Way × ℤ}, Turn.split x y a ∈ R → ∃ g ∈ gs, TurnOk C W X u D (Ψ - (d + 1)) g (.split x y a) := fun h => by
    clear H
    induction hR with
    | nil => cases h
    | cons h' _ ih =>
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self, h'⟩
      · obtain ⟨g, hg, h'⟩ := ih h; exact ⟨g, List.mem_cons_of_mem _ hg, h'⟩
  have e2 : Ψ - (d + 1) + 1 = Ψ - d := by omega
  have pw : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  have ev : d = 0 ∨ ∃ q, 2 ^ d = 2 * q := by cases d with | zero => exact Or.inl rfl | succ d => exact Or.inr ⟨2 ^ d, by ring⟩
  have sum : ((kids R).map Gap.len).sum + 1 * R.countP Turn.isSplit ≤ P := by
    refine le_trans ?_ H.sum
    have hR' := (RangeLIS.Curve.forall₂_mem hR).imp fun g t h => (⟨(H.ok g h.1).len, h.2⟩ : g.len = g.pts.length ∧ TurnOk C W X u D (Ψ - (d + 1)) g t)
    clear inv H hR
    induction hR' with
    | nil => simp [kids]
    | @cons g t gs R h _ ih =>
      obtain ⟨gl, ⟨-, rfl⟩ | ⟨l, x, r, a, e, el, -, rfl⟩⟩ := h
      · simp only [kids, List.map_cons, List.sum_cons, Turn.isSplit, Bool.false_eq_true, not_false_eq_true, List.countP_cons_of_neg]; omega
      · rw [e, List.length_append, List.length_cons] at gl
        rw [List.countP_cons_of_pos rfl]
        simp only [kids, List.map_cons, List.sum_cons]; omega
  refine ⟨fun g hg => ?_, ?_, fun g hg => ?_, by omega, by rw [kids_length]; omega⟩
  · obtain ⟨x, y, a, h, e⟩ := mem_kids hg
    obtain ⟨g', hg', ⟨-, h'⟩ | ⟨l, x', r, a', e1, el, s, h'⟩⟩ := inv h
    · cases h'
    · cases h'
      have := halves_ok (H.ok g' hg') e1 el s
      rw [e2] at this
      rcases e with rfl | rfl
      exacts [this.1, this.2]
  · refine kids_pairwise H.ord ?_
    refine (RangeLIS.Curve.forall₂_mem hR).imp fun g t h x y a e => ?_
    obtain ⟨hg, ⟨-, h'⟩ | ⟨l, x', r, a', e1, el, s, h'⟩⟩ := h
    · rw [e] at h'; cases h'
    · rw [e] at h'; cases h'
      exact halves_before (H.ok g hg) e1 s
  · obtain ⟨x, y, a, h, e⟩ := mem_kids hg
    obtain ⟨g', hg', ⟨-, h'⟩ | ⟨l, x', r, a', e1, el, s, h'⟩⟩ := inv h
    · cases h'
    · cases h'
      have h1 := H.deep g' hg'
      have h2 := (H.ok g' hg').len
      rw [e1, List.length_append, List.length_cons] at h2
      rcases e with rfl | rfl
      · show 2 * (g'.len / 2) + 2 ≤ 2 ^ d
        rcases ev with rfl | ⟨q, hq⟩
        · simp at h1; omega
        · omega
      · show 2 * (g'.len - g'.len / 2 - 1) + 2 ≤ 2 ^ d
        rcases ev with rfl | ⟨q, hq⟩
        · simp at h1; omega
        · omega

end

end RangeLIS.Short.Calcul
