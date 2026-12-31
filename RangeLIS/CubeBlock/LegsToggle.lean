module

public import RangeLIS.CubeBlock.LegsEnter

/-!
# The whole structure: invariant, read, toggle

`LegOk Zb Z h L`: the state `L`, built for the points `Zb`, is right for the points `Z`; `h` bounds the height of each strip. Besides the strips
(`StripsOk`) it has the store of the present points (`count`, four sums find out whether a point is present: `isNew_ok`) and the log at the
last cut, the line `position = X`. Main theorems: `read_ok`, `toggle_ok`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

variable {γ τ σ δ : Type} {A : Parts γ τ σ δ} {K : Kit A} {E : Env γ}
variable {Zb Z lo hi : Grid} {h : ℕ} {z : Point} {L : Leg γ τ σ δ}

/-! ### The present points -/

/-- What the store of the present points holds. -/
def count (Z : Grid) (s t : ℤ) : ℤ := (Z.map fun p => if p.1 < s ∧ p.2 < t then (1 : ℤ) else 0).sum

theorem count_new (Z : Grid) (z : Point) :
    count Z (z.1 + 1) (z.2 + 1) - count Z z.1 (z.2 + 1) - count Z (z.1 + 1) z.2 + count Z z.1 z.2 = (Z.count z : ℤ) := by
  induction Z with
  | nil => simp [count]
  | cons p Z ih =>
    unfold count at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, Nat.cast_add]
    have : (((if p = z then 1 else 0 : ℕ)) : ℤ) = (if p.1 < z.1 + 1 ∧ p.2 < z.2 + 1 then 1 else 0) - (if p.1 < z.1 ∧ p.2 < z.2 + 1 then 1 else 0) -
        (if p.1 < z.1 + 1 ∧ p.2 < z.2 then 1 else 0) + if p.1 < z.1 ∧ p.2 < z.2 then 1 else 0 := by
      by_cases c : p = z
      · subst c; simp
      · have : p.1 ≠ z.1 ∨ p.2 ≠ z.2 := by by_contra k; push Not at k; exact c (Prod.ext k.1 k.2)
        rw [ite_eq_right c]; split_ifs <;> omega
    rw [this]; omega

theorem count_step {X Y : ℤ} (st : Step X Y lo hi z) (up : Bool) :
    count (old up hi lo) = fun s t => count (old up lo hi) s t + if z.1 < s ∧ z.2 < t then (if up then 1 else -1) else 0 := by
  have key : ∀ s t, count hi s t = (if z.1 < s ∧ z.2 < t then 1 else 0) + count lo s t := fun s t => by
    unfold count
    rw [((List.perm_cons_erase st.mem).map _).sum_eq, ← st.eq, List.map_cons, List.sum_cons]
  funext s t
  have := key s t
  cases up <;> simp only [old, Bool.false_eq_true, ↓reduceIte] <;> split_ifs at this ⊢ <;> omega

theorem isNew_ok {n : ℕ} {d : δ} (hd : K.iD (n + 1) d (count Z)) (h1 : 1 ≤ z.1 ∧ z.1 ≤ n) (h2 : 1 ≤ z.2 ∧ z.2 ≤ n) :
    ((isNewS A d z).val = true ↔ z ∉ Z) ∧ (isNewS A d z).cost ≤ 1 + 4 * K.pD.unit (n + 1) 0 := by
  have sm := fun s t hs ht => ((K.dom (n + 1)).2 d _ hd).2 s t hs ht
  have f1 : Fit (n + 1) z.1 := by unfold Fit; omega
  have f2 : Fit (n + 1) (z.1 + 1) := by unfold Fit; omega
  have f3 : Fit (n + 1) z.2 := by unfold Fit; omega
  have f4 : Fit (n + 1) (z.2 + 1) := by unfold Fit; omega
  have s1 := sm _ _ f2 f4
  have s2 := sm _ _ f1 f4
  have s3 := sm _ _ f2 f3
  have s4 := sm _ _ f1 f3
  simp only [isNewS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, s1.1, s2.1, s3.1, s4.1, count_new, decide_eq_true_eq]
  refine ⟨by rw [Nat.cast_eq_zero, List.count_eq_zero], ?_⟩
  have := s1.2
  have := s2.2
  have := s3.2
  have := s4.2
  omega

/-! ### The invariant -/

variable (K) in
/-- The scores at the last cut. -/
def TopOk (E : Env γ) (Zb : Grid) (W : ℕ → Grid) (d : δ) : Prop := ∃ F, K.iD (E.n + 1) d F ∧ ∀ (i : ℕ) p w, E.src[i]? = some p → IsV E.X E.Y w →
  p ≤ vertex (above E.X E.Y []) w → base E.src Zb i (vertex (above E.X E.Y []) w) + F i w = score (W i) p (vertex (above E.X E.Y []) w)

variable (K) in
structure LegOk (Zb Z : Grid) (h : ℕ) (L : Leg γ τ σ δ) : Prop where
  env : EnvOk K L.env Zb
  grid : InGrid L.env.X L.env.Y Z
  past : ∀ z ∈ Z, Past (low L.env.X L.env.Y L.env.src) z
  live : K.iD (L.env.n + 1) L.live (count Z)
  strips : StripsOk K L.env Zb Z h L.hi L.strip L.rest
  log : TopOk K L.env Zb (fun _ => Z) L.log

/-- The last cut runs along `position = X`. -/
theorem top_vertex {X Y j : ℤ} (hX : 0 ≤ X) (h0 : 0 ≤ j) (hY : j ≤ Y) : vertex (above X Y []) (j - X) = (X, j) := by
  have : above X Y [] (j - X) = X := by simp only [above, List.foldr_nil]; omega
  unfold vertex; rw [this]; exact Prod.ext rfl (by dsimp only; omega)

theorem read_ok (s : LegOk K Zb Z h L) {i : ℕ} {p : Point} {j : ℤ} (hp : L.env.src[i]? = some p) (h1 : p.2 ≤ j) (h2 : j ≤ L.env.Y) :
    (readS A L i j).val = score Z p (L.env.X, j) ∧ (readS A L i j).cost ≤ 1 + K.pN.unit L.env.n 0 + K.pD.unit (L.env.n + 1) 0 := by
  have e := s.env
  obtain ⟨F, d, val⟩ := s.log
  have b := e.box p (mem_of_get hp)
  have hi := lt_of_get hp
  have := e.hX
  have := e.hY
  have := e.hn
  have := e.len
  have tv := top_vertex (X := L.env.X) (Y := L.env.Y) (j := j) e.hX (by omega) h2
  have le : p ≤ (L.env.X, j) := ⟨b.2.1, h1⟩
  have r := e.snap i p (L.env.X, j) hp le (by dsimp only; omega) (by dsimp only; omega)
  have q := ((K.dom (L.env.n + 1)).2 _ _ d).2 i (j - L.env.X) (by unfold Fit; omega) (by unfold Fit; omega)
  have v := val i p (j - L.env.X) hp (by unfold IsV; omega) (by rw [tv]; exact le)
  rw [tv, base, hp] at v
  simp only [readS, val_bind, cost_bind, val_pure, cost_pure, cost_tick, r.1, q.1]
  exact ⟨v, by have := r.2; have := q.2; omega⟩

theorem log_ok (e : EnvOk K E Zb) (up : Bool) {d : δ} (s : TopOk K E Zb (fun _ => old up lo hi) d) {os : List Span}
    (sp : List.Forall₂ (SpanAt E.X E.Y (above E.X E.Y []) lo hi) E.src os) :
    TopOk K E Zb (fun _ => old up hi lo) (eachS (fun d i a b => boxS A d i a b (if up then 1 else -1)) d 0 os).val ∧
      (eachS (fun d i a b => boxS A d i a b (if up then 1 else -1)) d 0 os).cost ≤ (1 + 4 * K.pD.unit (E.n + 1) 0 + 1) * E.src.length + 1 := by
  let W := fun (k j : ℕ) => if j < k then old up hi lo else old up lo hi
  have oldW : ∀ k j, j ≠ k → W (k + 1) j = W k j := fun k j n => if_congr (by omega) rfl rfl
  have at1 : ∀ k, W (k + 1) k = old up hi lo := fun k => ite_eq_left (by omega)
  have at0 : ∀ k, W k k = old up lo hi := fun k => ite_eq_right (by omega)
  have main := eachS_ok (fun d i a b => boxS A d i a b (if up then 1 else -1)) (fun k d => TopOk K E Zb (W k) d) (1 + 4 * K.pD.unit (E.n + 1) 0)
    (SpanAt E.X E.Y (above E.X E.Y []) lo hi) E.src
    (fun k d p hp r ⟨F, hd, val⟩ => ⟨F, hd, fun i q w hq hw le => by
      rw [val i q w hq hw le]
      by_cases ik : i = k
      · subst ik
        obtain rfl : p = q := by rw [hp] at hq; exact Option.some.inj hq
        have := r.2 w hw le
        rw [at1, at0]
        cases up <;> simpa [old, eq_comm] using this
      · rw [oldW k i ik]⟩)
    (fun k d p I hp r ⟨F, hd, val⟩ => by
      obtain ⟨a, b, c⟩ := r.1 I rfl
      have hk := lt_of_get hp
      have := e.len
      have := e.hn
      have := e.hX
      have := e.hY
      unfold IsV at a b
      have bx := box_ok (v := if up then 1 else -1) hd (show k < E.n + 1 by omega) (a := I.1) (b := I.2) (by push_cast; omega) c (by push_cast; omega)
      refine ⟨⟨_, bx.1, fun i q w hq hw le => ?_⟩, bx.2⟩
      have v := val i q w hq hw le
      by_cases ik : i = k
      · subst ik
        obtain rfl : p = q := by rw [hp] at hq; exact Option.some.inj hq
        have := r.2 w hw le
        simp only [Option.mem_some_iff, exists_eq_left'] at this
        rw [at0] at v
        rw [at1]
        cases up <;> simp only [old, Bool.false_eq_true, ↓reduceIte, true_and] at v this ⊢ <;> split_ifs at this ⊢ <;> omega
      · rw [oldW k i ik, ← v, ite_eq_right (by simp [ik]), add_zero])
    E.src os [] d rfl sp (by
      obtain ⟨F, hd, val⟩ := s
      exact ⟨F, hd, fun i q w hq hw le => by rw [val i q w hq hw le]; rfl⟩)
  obtain ⟨⟨F, hd, val⟩, c⟩ := main
  exact ⟨⟨F, hd, fun i q w hq hw le => by rw [val i q w hq hw le, show W E.src.length i = old up hi lo from ite_eq_left (lt_of_get hq)]⟩, c⟩

/-- The work of a change, per point of height and per source and strip. -/
def Kit.zc (K : Kit A) (n : ℕ) : ℕ := K.xc n + rc n + K.yc n + 10 * K.pD.unit (n + 1) 0 + 20

theorem toggle_ok (up : Bool) (s : LegOk K Zb (old up lo hi) h L) (st : Step L.env.X L.env.Y lo hi z) (pz : Past (low L.env.X L.env.Y L.env.src) z) :
    LegOk K Zb (old up hi lo) (h + 1) (toggleS A L z).val.1 ∧ (toggleS A L z).val.1.env = L.env ∧
      (toggleS A L z).val.1.rest.length = L.rest.length ∧ (toggleS A L z).val.2.length = L.env.src.length ∧
      (∀ (i : ℕ) p (o : Span), L.env.src[i]? = some p → (toggleS A L z).val.2[i]? = some o → ∀ j, p.2 ≤ j → j ≤ L.env.Y →
        score hi p (L.env.X, j) = score lo p (L.env.X, j) + if ∃ I ∈ o, I.1 ≤ j ∧ j ≤ I.2 then 1 else 0) ∧
      (toggleS A L z).cost ≤ K.zc L.env.n * ((L.env.src.length + 1) * (L.rest.length + 1) + h) := by
  have e := s.env
  have b := st.grid.box z st.mem
  have := e.hn
  have := e.hX
  have := e.hY
  have nw := isNew_ok (z := z) s.live (by omega) (by omega)
  have nv : (isNewS A L.live z).val = up := by
    have := nw.1
    cases up with
    | true => exact this.2 st.lo_not
    | false => exact Bool.eq_false_iff.2 fun c => this.1 c st.mem
  have lv := ((K.dom (L.env.n + 1)).2 _ _ s.live).1 z.1 z.2 (if up then 1 else -1) (by unfold Fit; omega) (by unfold Fit; omega)
  obtain ⟨r1, r2, r3, r4⟩ := strips_ok e st up pz s.strips
  have lg := log_ok e up s.log r3
  have len := r3.length_eq
  simp only [toggleS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_mapL, cost_mapL, nv]
  refine ⟨⟨e, (old_grid st up).2, fun w hw => ?_, count_step st up ▸ lv.1, r1, lg.1⟩, trivial, r2, by rw [List.length_map, ← len], ?_, ?_⟩
  · cases up with
    | true => exact (em (w = z)).elim (· ▸ pz) fun ne => s.past w (st.eq ▸ (List.mem_erase_of_ne ne).2 hw)
    | false => exact s.past w (List.erase_subset (st.eq ▸ hw))
  · intro i p o hp ho j h1 h2
    rw [List.getElem?_map, Option.map_eq_some_iff] at ho
    obtain ⟨q, hq, rfl⟩ := ho
    have sp := List.forall₂_iff_get.1 r3
    obtain ⟨i1, e1⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨i2, e2⟩ := List.getElem?_eq_some_iff.1 hq
    have g := (sp.2 i i1 i2).2
    simp only [List.get_eq_getElem, e1, e2] at g
    have bp := e.box p (mem_of_get hp)
    have tv := top_vertex (X := L.env.X) (Y := L.env.Y) (j := j) e.hX (by omega) h2
    have := g (j - L.env.X) (by unfold IsV; omega) (by rw [tv]; exact ⟨bp.2.1, h1⟩)
    rw [tv] at this
    rw [this]
    congr 1
    refine if_congr ?_ rfl rfl
    cases q with
    | none => simp [toKeys]
    | some I => simp only [toKeys, Option.mem_some_iff, exists_eq_left']; omega
  · have c1 := nw.2
    have c2 := lv.2
    have c3 := lg.2
    rw [← len]
    unfold Kit.zc
    generalize K.pD.unit (L.env.n + 1) 0 = u at *
    generalize L.env.src.length = k at *
    generalize L.rest.length = m at *
    have c4 : 1 + (1 + 4 * u + (u + (((K.xc L.env.n + rc L.env.n + 2) * (k + 1) * m + K.yc L.env.n * (h + k + 1) + rc L.env.n + 2) +
        (((1 + 4 * u + 1) * k + 1) + (k + 1 + 0))))) ≤
        (K.xc L.env.n + rc L.env.n + K.yc L.env.n + 10 * u + 20) * ((k + 1) * (m + 1) + h) := by
      generalize K.xc L.env.n = a1
      generalize rc L.env.n = a2
      generalize K.yc L.env.n = a3
      have q1 : (a1 + a2 + a3 + 10 * u + 20) * ((k + 1) * (m + 1) + h) = (a1 + a2 + 2) * (k + 1) * m + (a3 + 10 * u + 18) * (k + 1) * m +
        (a1 + a2 + a3 + 10 * u + 20) * (k + 1) + (a1 + a2 + a3 + 10 * u + 20) * h := by ring
      have q2 : (a1 + a2 + a3 + 10 * u + 20) * (k + 1) = a3 * (k + 1) + a1 * (k + 1) + a2 * k + a2 + 10 * (u * k) + 10 * u + 20 * k + 20 := by ring
      have q3 : (a1 + a2 + a3 + 10 * u + 20) * h = a3 * h + (a1 + a2 + 10 * u + 20) * h := by ring
      have q4 : a3 * (h + k + 1) = a3 * h + a3 * (k + 1) := by ring
      have q5 : (1 + 4 * u + 1) * k = 2 * k + 4 * (u * k) := by ring
      rw [q1, q2, q3, q4, q5]
      omega
    refine le_trans ?_ c4
    exact Nat.add_le_add_left (Nat.add_le_add c1 (Nat.add_le_add c2 (Nat.add_le_add r4 (Nat.add_le_add_right c3 _)))) _

end DynLIS.CubeBlock.K8
