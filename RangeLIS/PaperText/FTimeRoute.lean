import RangeLIS.PaperText.FTimeBirth

/-!
# The times of `lem:route`, for the procedure of the text and any paths

`lem_route_time`: birth, every sequence of events, and reading, for any small piece with the contract `Kit.Good` and any static scores with the contract `Static`.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame Start)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν σ : Type} {r Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {D : RouteData r} {n κ c₀ : ℕ} {Ps : List (ℤ × ℤ)}
  {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop}

theorem path_sorted {S : ℕ} {X : ℤ} : ∀ {Ls : List (ℤ × ℤ)} {a : ℤ}, PathOk S X a Ls → Ls.Pairwise fun L L' => L.2 < L'.2
  | [], _, _ => .nil
  | L :: Ls, a, h => by
    refine .cons (fun M hM => ?_) (path_sorted h.2.2.2)
    have := RouteData.pathOk_ge h.2.2.2 M hM
    omega

/-- If the pieces are listed by their right ends, a path is the list of its pieces in this order. -/
theorem path_eq (H : Plan D n c₀ Ps) (order : Ps.Pairwise fun L L' => L.2 ≤ L'.2) (i : Fin r) : Ps.filter (fun L => decide (L ∈ D.path i)) = D.path i := by
  have h1 := path_sorted (H.ok.paths i)
  have nd : (D.path i).Nodup := h1.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  have hm : ∀ L, L ∈ Ps.filter (fun L => decide (L ∈ D.path i)) ↔ L ∈ D.path i := fun L => by
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨(H.pieces L).2 ⟨i, h⟩, h⟩⟩
  have inj : ∀ L ∈ D.path i, ∀ L' ∈ D.path i, L.2 = L'.2 → L = L' := fun L hL L' hL' e => by
    by_contra ne
    have := List.Pairwise.forall_of_forall_of_flip (R := fun L L' : ℤ × ℤ => L.2 = L'.2 → L = L') (fun _ _ _ => rfl)
      (h1.imp fun h e => absurd e h.ne) (h1.imp fun h e => absurd e h.ne') hL hL'
    exact ne (this e)
  refine ((List.perm_ext_iff_of_nodup (H.nodup.filter _) nd).2 hm).eq_of_pairwise (le := fun L L' => L.2 ≤ L'.2) (fun a b ha hb h h' => ?_)
    (order.filter _) (h1.imp le_of_lt)
  exact inj a ((hm a).1 ha) b hb (le_antisymm h h')

/-- The price of the birth: `Õ(m + gS)`. -/
def birthPrice (κ c₀ g m S : ℕ) : ℕ := 20 * κ * (c₀ + 1) * (m + (g + 1) * S)

theorem buildT_spec (H : Plan D n c₀ Ps) (order : Ps.Pairwise fun L L' => L.2 ≤ L'.2) (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hc : Covers D χ Ps cov)
    (hP : OneEach P) (g : D.GoodAt χ (D.start P) P) {W : Start σ ρ} (hW : Static W D V P κ) {on : ℕ → ℤ × ℤ → Steps Bool} (ho : Knows D Ps κ on) :
    let q := buildT K W on D.xm D.xp D.X Ps ((nums r).map fun i : Fin r => ((i : ℕ), D.v i)) (D.points P)
    RouteSim D V n Ps (D.start P) q.val ∧ q.cost ≤ birthPrice κ c₀ Ps.length (D.points P).length D.S := by
  have hX : ∀ i, (D.v i).1 ≤ D.X := fun i => back_le (back_of_path (H.ok.paths i))
  have hsnd : ((nums r).map fun i : Fin r => ((i : ℕ), D.v i)).map Prod.snd = (nums r).map D.v := by rw [List.map_map]; rfl
  set o := W.build ((nums r).map D.v) (D.points P) with hoo
  have hm : Roots D V P κ (fun i p x => W.root D.xp o.val i p x) := fun i x h1 h2 => hW.root i x h1 h2
  intro q
  -- any version, for the slabs that are no pieces
  let g₀ : γ := (K.build (D.frame (0, 0)) [] []).val.1
  obtain ⟨l1, l2⟩ := linesT_spec (γ := γ) (ν := ν) (vs := fun _ => g₀) hm hX (nums r)
  set l := linesT (γ := γ) (ν := ν) (fun i p x => W.root D.xp o.val i p x) D.X ((nums r).map fun i : Fin r => ((i : ℕ), D.v i)) with hl
  obtain ⟨vs₁, -, p2, p3, p4⟩ := piecesT_spec G hκ hP H.ok H.low H.high hm ho (Ls := Ps) (done := []) (fun L hL => by
    obtain ⟨i, hi⟩ := (H.pieces L).1 hL
    have a := RouteData.pathOk_ge (H.ok.paths i) L hi
    exact ⟨hL, H.slab hL, a.2.1.le.trans a.2.2.2, hc (fun _ => P) P L hL hP hP (g i L hi)⟩) H.nodup l1
  set u := piecesT K D.xm D.xp on (fun i p x => W.root D.xp o.val i p x) (D.points P).toArray Ps l.val with hu
  have ev : q.val = ⟨u.val.1, u.val.2⟩ := by simp only [q, buildT, val_bind, val_mapL, val_toArrayL, val_pure, hsnd, ← hoo, ← hl, ← hu]
  have ec : q.cost = ((nums r).length + 1) + (o.cost + (((D.points P).length + 1) + (l.cost + u.cost))) := by
    simp only [q, buildT, cost_bind, cost_mapL, cost_toArrayL, cost_pure, val_mapL, val_toArrayL, hsnd, ← hoo, ← hl, ← hu, add_zero, List.length_map]
  rw [ev, ec]
  refine ⟨⟨vs₁, p2, both_imp p3 fun i l _ h => ?_⟩, ?_⟩
  · have e : part' D ([] ++ Ps) i = backs D i := by unfold part' backs; rw [List.nil_append, path_eq H order i]
    exact ⟨h.num, h.src, by rw [← e]; exact h.cells, h.out⟩
  · have b := hW.build
    rw [← hoo] at b
    have sh := share (Z := D.points P) H.few
    simp only [points_slab hP] at sh
    unfold newPrice at p4
    rw [List.sum_map_add, List.sum_map_mul_left] at p4
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at p4
    rw [List.length_finRange] at *
    have hr := H.ok.few
    have S1 := H.ok.size
    unfold birthPrice
    generalize (Ps.map fun L => (D.lst L P).length).sum = s at *
    generalize (D.points P).length = m at *
    generalize Ps.length = g' at *
    generalize D.S = S at *
    have e1 : 3 * κ * s ≤ 3 * κ * (c₀ * m) := Nat.mul_le_mul_left _ sh
    have e2 : r * (κ + 1) ≤ S * (κ + 1) := Nat.mul_le_mul_right _ hr
    have e3 : κ * (r + m + 1) ≤ κ * (S + m + S) := Nat.mul_le_mul_left _ (by omega)
    have hκ3 : 3 ≤ κ := by omega
    have e4 : 3 * (S + m) ≤ κ * (S + m) := Nat.mul_le_mul_right _ hκ3
    nlinarith [Nat.zero_le (κ * c₀ * m), Nat.zero_le (κ * c₀ * S), Nat.zero_le (κ * c₀ * g' * S), Nat.zero_le (κ * g' * S), Nat.zero_le (κ * S), Nat.zero_le (κ * m)]

/-! ### Every sequence of events -/

theorem allGood_head : ∀ {es : List Ev} {st : RouteSt r}, D.AllGood χ st es → D.GoodAt χ st st.P
  | [], _, h => h
  | _ :: _, _, h => h.1

theorem runT_spec (H : Plan D n c₀ Ps) (G : K.Good V cov n D.S κ) (hκ : 2 * lg n + 3 ≤ κ) (hc : Covers D χ Ps cov) :
    ∀ {es : List Ev} {st : RouteSt r} {R : TRoute ρ γ ν}, D.Inv st → OkRun st.P es → D.AllGood χ st es → (∀ e ∈ es, e.c.1 ≤ D.X) → RouteSim D V n Ps st R →
    let q := runT K D.S D.xm D.xp R es
    RouteSim D V n Ps (D.run χ st es) q.val ∧ q.cost + 9 * κ * D.S * ages Ps (D.run χ st es).age ≤
      9 * κ * D.S * ages Ps st.age + (es.map fun e => eventPrice κ c₀ Ps.length D e.c.1 + 1).sum + 1
  | [], st, R, _, _, _, _, hR => ⟨hR, by simp [runT, RouteData.run]; omega⟩
  | e :: es, st, R, I, ok, hg, hX, hR => by
    have hg' := hg.2.2
    have P' := RouteData.step_P (D := D) (χ := χ) st e
    obtain ⟨a1, -, -, a3⟩ := eventT_spec H G hκ hc I ok.1 (hX e List.mem_cons_self) hg.2.1 (by have := allGood_head hg'; rw [P'] at this; exact this) hR
    obtain ⟨b1, b2⟩ := runT_spec H G hκ hc (es := es) (RouteData.step_inv H.ok I ok.1 hg.1 hg.2.1) (by rw [P']; exact ok.2) hg' (fun e he => hX e (List.mem_cons_of_mem _ he)) a1
    intro q
    have ev : q.val = (runT K D.S D.xm D.xp (eventT K D.S D.xm D.xp R e.c e.ins).val.1 es).val := by simp only [q, runT, val_bind]
    have ec : q.cost = 1 + ((eventT K D.S D.xm D.xp R e.c e.ins).cost + (runT K D.S D.xm D.xp (eventT K D.S D.xm D.xp R e.c e.ins).val.1 es).cost) := by
      simp only [q, runT, cost_bind, cost_tick]
    rw [ev, ec, List.map_cons, List.sum_cons]
    refine ⟨b1, ?_⟩
    change _ + 9 * κ * D.S * ages Ps (D.run χ (D.step χ st e) es).age ≤ _
    omega

end RangeLIS.PaperText.Below
