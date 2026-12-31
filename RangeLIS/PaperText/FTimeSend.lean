import RangeLIS.PaperText.FTimeStep
import RangeLIS.PaperText.FReplayMain

/-!
# States for artificial inputs as programs (a section of an earlier version of the text): waves and tickets

"A *state* of the forward route for an input `ω` at a given date consists of one version of the input of each piece `1,…,g`.  In piece `1` the input is `ω`, and in every later piece it is
the output of the piece before."  `TState` has these versions (the last piece first, as in `FTimeDefs.lean`), and a version of the output behind the last piece.
`sendT`: "A *wave* of `±1` on an interval … goes through the pieces as long as its interval is not empty."
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame thru)
open RangeLIS.BelowHalf (strip)
open RouteData (meets)

variable {ρ γ τ ν : Type}

structure TState (ρ γ ν : Type) where
  cells : List (TCell ρ γ ν)
  out : ρ

/-- A change of the input of the first piece, sent through all pieces; also the change behind the last one. -/
def sendT (K : Kit ρ γ τ ν) (w : Wave) : List (TCell ρ γ ν) → Steps (List (TCell ρ γ ν) × Wave)
  | [] => do tick; return ([], w)
  | c :: cs => do
    tick
    let r ← sendT K w cs
    if r.2.lo ≤ r.2.hi then
      let v ← K.fix c.inp r.2
      let y ← K.shift c.ver c.name r.2
      return (⟨c.a, c.b, c.ver, v, y.1⟩ :: r.1, y.2)
    else return (c :: r.1, r.2)

/-- "send the change of `ω_x` as a wave through `Σ`". -/
def waveT (K : Kit ρ γ τ ν) (w : Wave) (s : TState ρ γ ν) : Steps (TState ρ γ ν) := do
  let r ← sendT K w s.cells
  let o ← K.fix s.out r.2
  return ⟨r.1, o⟩

/-- "apply the ticket to the input of its piece `j` in `Σ`; `I` := the interval on which the output changes; send this change as a wave through the pieces `j+1,…,g` of `Σ`". -/
def pointT (K : Kit ρ γ τ ν) (x : ℤ) (ts : List (TTick γ τ)) (s : TState ρ γ ν) : Steps (TState ρ γ ν) := do
  let r ← passT K x ts s.cells
  let o ← K.fix s.out r.2
  return ⟨r.1, o⟩

variable {r n κ : ℕ} {P : Finset Pt} {D : RouteData r} {V : KitInv ρ γ τ ν} {K : Kit ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop} {vs vs' : ℤ × ℤ → γ} {tk : ℤ × ℤ → τ}
  {l : ℤ} {ω : ℤ → ℤ} {e : Ev}

/-- The cells are a state for the input `ω` with starts from `l` on, for the points `P` and the versions `vs` of the pieces; `o` is the output behind the last piece. -/
inductive ArtSim (D : RouteData r) (V : KitInv ρ γ τ ν) (P : Finset Pt) (vs : ℤ × ℤ → γ) (l : ℤ) (ω : ℤ → ℤ) : List (ℤ × ℤ) → List (TCell ρ γ ν) → (ℤ → ℤ) → Prop
  | nil {o : ℤ → ℤ} (h : ∀ j, l ≤ j → j ≤ D.xp → o j = ω j) : ArtSim D V P vs l ω [] [] o
  | cons {L : ℤ × ℤ} {Ls : List (ℤ × ℤ)} {c : TCell ρ γ ν} {cs : List (TCell ρ γ ν)} {w o : ℤ → ℤ} (h : ArtSim D V P vs l ω Ls cs w) (slab : c.a = L.1 ∧ c.b = L.2) (ver : c.ver = vs L)
      (inp : V.vec c.inp l D.xp w) (name : V.name (vs L) (D.lst L P) c.name l w) (out : ∀ j, l ≤ j → j ≤ D.xp → o j = thru (strip (D.lst L P) L.1 L.2) l w j) :
      ArtSim D V P vs l ω (L :: Ls) (c :: cs) o

theorem ArtSim.congr {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)} {o o' : ℤ → ℤ} (h : ArtSim D V P vs l ω Ls cs o) (ho : ∀ j, l ≤ j → j ≤ D.xp → o' j = o j) : ArtSim D V P vs l ω Ls cs o' := by
  cases h with
  | nil h => exact .nil fun j a b => (ho j a b).trans (h j a b)
  | cons h a b c d f => exact .cons h a b c d fun j j1 j2 => (ho j j1 j2).trans (f j j1 j2)

/-- The input of the first piece may be any function with the same values from `l` on. -/
theorem ArtSim.input {ω' : ℤ → ℤ} {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)} {o : ℤ → ℤ} (h : ArtSim D V P vs l ω Ls cs o) (hw : ∀ j, l ≤ j → j ≤ D.xp → ω' j = ω j) : ArtSim D V P vs l ω' Ls cs o := by
  induction h with
  | nil h => exact .nil fun j a b => (h j a b).trans (hw j a b).symm
  | cons _ a b c d f ih => exact .cons ih a b c d f

/-- Other points and versions, if they are the same in the pieces. -/
theorem ArtSim.moved {P' : Finset Pt} {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)} {o : ℤ → ℤ} (h : ArtSim D V P vs l ω Ls cs o) (hv : ∀ L ∈ Ls, vs' L = vs L ∧ D.lst L P' = D.lst L P) :
    ArtSim D V P' vs' l ω Ls cs o := by
  induction h with
  | nil h => exact .nil h
  | cons _ a b c d f ih =>
    obtain ⟨h1, h2⟩ := hv _ List.mem_cons_self
    exact .cons (ih fun L hL => hv L (List.mem_cons_of_mem _ hL)) a (b.trans h1.symm) c (by rw [h1, h2]; exact d) (by rw [h2]; exact f)

/-- **A wave.**  "This takes `Õ(g)` time and makes new versions, and the old state still exists." -/
theorem sendT_spec (G : K.Good V cov n D.S κ) (w : Wave) {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)} {o : ℤ → ℤ} (h : ArtSim D V P vs l ω Ls cs o)
    (hg : ∀ L ∈ Ls, ∃ k, V.geo (vs L) (D.frame L) (D.lst L P) k) : let q := sendT K w cs
    ArtSim D V P vs l (fun t => ω t + w.at t) Ls q.val.1 (fun t => o t + q.val.2.at t) ∧ q.cost ≤ (2 * κ + 1) * Ls.length + 1 := by
  induction h with
  | nil h => exact ⟨.nil fun j a b => by simp only [sendT, val_bind, val_pure]; rw [h j a b], by simp [sendT]⟩
  | @cons L Ls c cs v o h a b c1 d f ih =>
    obtain ⟨g1, g2⟩ := ih fun L hL => hg L (List.mem_cons_of_mem _ hL)
    obtain ⟨k, hk⟩ := hg L List.mem_cons_self
    set q := sendT K w cs with hq
    intro r
    rw [List.length_cons, Nat.mul_succ]
    by_cases hne : q.val.2.lo ≤ q.val.2.hi
    · obtain ⟨u1, u2⟩ := G.fix q.val.2 c1
      obtain ⟨⟨w1, w2⟩, w3⟩ := G.shift q.val.2 hk d
      rw [← b] at w1 w2 w3
      have ev : r.val = (⟨c.a, c.b, c.ver, (K.fix c.inp q.val.2).val, (K.shift c.ver c.name q.val.2).val.1⟩ :: q.val.1, (K.shift c.ver c.name q.val.2).val.2) := by
        simp only [r, sendT, val_bind, val_ite, ← hq, ite_eq_left hne, val_pure]
      have ec : r.cost ≤ q.cost + 1 + 2 * κ := by
        simp only [r, sendT, cost_bind, cost_ite, ← hq, ite_eq_left hne, cost_tick, cost_pure]; omega
      rw [ev]
      refine ⟨.cons g1 a b u1 (by rw [← b]; exact w1) fun j j1 j2 => ?_, by omega⟩
      have := w2 j j1 j2
      simp only [RouteData.frame] at this
      simp only
      rw [this, f j j1 j2]
    · have ev : r.val = (c :: q.val.1, q.val.2) := by simp only [r, sendT, val_bind, val_ite, ← hq, ite_eq_right hne, val_pure]
      have ec : r.cost = q.cost + 1 := by simp only [r, sendT, cost_bind, cost_ite, ← hq, ite_eq_right hne, cost_tick, cost_pure]; omega
      have e1 : ∀ t, l ≤ t → t ≤ D.xp → v t = v t + q.val.2.at t := fun t _ _ => by rw [wave_at_none hne, add_zero]
      rw [ev]
      refine ⟨.cons g1 a b (G.vec_congr c1 e1) (G.name_congr hk d e1) fun j j1 j2 => ?_, by omega⟩
      simp only
      rw [wave_at_none hne, add_zero, f j j1 j2]
      exact BelowHalf.Route.OfPiece.thru_congr' _ e1 j2

/-- **A ticket.**  "Then the point appears or disappears in piece `j`.  The input of this piece does not change in this step, and all earlier pieces stay as they are. … so the ticket can be
applied to it, and we get the interval on which its output changes.  The last wave passes this change on." -/
theorem passArt_spec (G : K.Good V cov n D.S κ) (he : e.Ok P) {v : ℤ} {Ms : List (ℤ × ℤ)} {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)} {o : ℤ → ℤ} (h : ArtSim D V P vs l ω Ls cs o) :
    ∀ {b : ℤ}, Back v b Ls → v < e.c.1 → e.c.1 ≤ b → (∀ L ∈ Ls, Moved D V P e vs vs' tk L ∧ (meets e L → L ∈ Ms)) →
    let q := passT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) cs
    ArtSim D V (e.app P) vs' l ω Ls q.val.1 (fun t => o t + q.val.2.at t) ∧ q.cost ≤ (2 * κ + 1) * Ls.length + Ms.length + 1 := by
  induction h with
  | nil h => intro b hb h1 h2; exact absurd (h1.trans_le h2) (by rw [show v = b from hb]; exact lt_irrefl _)
  | @cons L Ls c cs w o h a b' c1 d f ih =>
    intro b hb h1 h2 hM
    obtain ⟨rfl, hL, hb⟩ := hb
    obtain ⟨hm, hMs⟩ := hM L List.mem_cons_self
    obtain ⟨k, hk⟩ := hm.old
    rw [List.length_cons, Nat.mul_succ]
    intro r
    by_cases hx : L.1 < e.c.1
    · -- the piece of the ticket
      have me : meets e L := ⟨hx, h2⟩
      obtain ⟨⟨k', hk'⟩, ht⟩ := hm.new me
      obtain ⟨f1, f2⟩ := findT_spec (vs' := vs') (tk := tk) Ms (hMs me)
      obtain ⟨⟨a1, a2⟩, a3⟩ := G.apply hk hk' ht d
      have er : r = passT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) (c :: cs) := rfl
      simp only [passT, a.1, a.2, ite_eq_left hx] at er
      have ev : r.val = (⟨L.1, L.2, vs' L, c.inp, (K.apply (tk L) c.name).val.1⟩ :: cs, (K.apply (tk L) c.name).val.2) := by
        rw [er]; simp only [val_bind, f1, val_pure]
      have ec : r.cost ≤ Ms.length + 2 + κ := by
        rw [er]; simp only [val_bind, cost_bind, f1, cost_tick, cost_pure]; omega
      rw [ev]
      refine ⟨.cons (h.moved fun M hM' => ?_) ⟨rfl, rfl⟩ rfl c1 a1 fun j j1 j2 => ?_, by omega⟩
      · have := back_right hb M hM'
        have nm : ¬ meets e M := fun k => by have := k.2; omega
        exact ⟨(hM M (List.mem_cons_of_mem _ hM')).1.off nm, RouteData.lst_off he fun k => nm k.1⟩
      · have := a2 j j1 j2
        simp only [RouteData.frame] at this
        simp only
        rw [this, f j j1 j2]
    · -- behind it
      have nm : ¬ meets e L := fun k => hx k.1
      obtain ⟨g1, g3⟩ := ih hb h1 (not_lt.1 hx) fun M hM' => hM M (List.mem_cons_of_mem _ hM')
      have er : r = passT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) (c :: cs) := rfl
      simp only [passT, a.1, ite_eq_right hx] at er
      set q := passT K e.c.1 (Ms.map fun M => (⟨M.1, M.2, vs' M, tk M⟩ : TTick γ τ)) cs with hq
      have ln : D.lst L (e.app P) = D.lst L P := RouteData.lst_off he fun k => nm k.1
      have vn := hm.off nm
      by_cases hne : q.val.2.lo ≤ q.val.2.hi
      · obtain ⟨u1, u2⟩ := G.fix q.val.2 c1
        obtain ⟨⟨w1, w2⟩, w3⟩ := G.shift q.val.2 hk d
        rw [← b'] at w1 w2 w3
        have ev : r.val = (⟨L.1, c.b, c.ver, (K.fix c.inp q.val.2).val, (K.shift c.ver c.name q.val.2).val.1⟩ :: q.val.1, (K.shift c.ver c.name q.val.2).val.2) := by
          rw [er]; simp only [val_bind, val_ite, ite_eq_left hne, val_pure]
        have ec : r.cost ≤ q.cost + 1 + 2 * κ := by
          rw [er]; simp only [val_bind, cost_bind, cost_ite, ite_eq_left hne, cost_tick, cost_pure]; omega
        rw [ev]
        refine ⟨.cons g1 ⟨rfl, a.2⟩ (b'.trans vn.symm) u1 (by rw [vn, ln, ← b']; exact w1) fun j j1 j2 => ?_, by omega⟩
        have := w2 j j1 j2
        simp only [RouteData.frame] at this
        simp only
        rw [ln, this, f j j1 j2]
      · have ev : r.val = (c :: q.val.1, q.val.2) := by rw [er]; simp only [val_bind, val_ite, ite_eq_right hne, val_pure]
        have ec : r.cost = q.cost + 1 := by rw [er]; simp only [val_bind, cost_bind, cost_ite, ite_eq_right hne, cost_tick, cost_pure]; omega
        have e1 : ∀ t, l ≤ t → t ≤ D.xp → w t = w t + q.val.2.at t := fun t _ _ => by rw [wave_at_none hne, add_zero]
        rw [ev]
        refine ⟨.cons g1 a (b'.trans vn.symm) (G.vec_congr c1 e1) (by rw [vn, ln]; exact G.name_congr hk d e1) fun j j1 j2 => ?_, by omega⟩
        simp only
        rw [wave_at_none hne, add_zero, f j j1 j2, ln]
        exact BelowHalf.Route.OfPiece.thru_congr' _ e1 j2

/-! ### Whole states -/

/-- `s` is a state for the input `ω`. -/
def StateSim (D : RouteData r) (V : KitInv ρ γ τ ν) (P : Finset Pt) (vs : ℤ × ℤ → γ) (l : ℤ) (ω : ℤ → ℤ) (Ls : List (ℤ × ℤ)) (s : TState ρ γ ν) : Prop :=
  ∃ o, ArtSim D V P vs l ω Ls s.cells o ∧ V.vec s.out l D.xp o

theorem waveT_spec (G : K.Good V cov n D.S κ) (w : Wave) {Ls : List (ℤ × ℤ)} {s : TState ρ γ ν} (h : StateSim D V P vs l ω Ls s)
    (hg : ∀ L ∈ Ls, ∃ k, V.geo (vs L) (D.frame L) (D.lst L P) k) :
    StateSim D V P vs l (fun t => ω t + w.at t) Ls (waveT K w s).val ∧ (waveT K w s).cost ≤ (2 * κ + 1) * Ls.length + 1 + κ := by
  obtain ⟨o, h1, h2⟩ := h
  obtain ⟨a, b⟩ := sendT_spec G w h1 hg
  obtain ⟨c, d⟩ := G.fix (sendT K w s.cells).val.2 h2
  exact ⟨⟨_, a, c⟩, by simp only [waveT, cost_bind, cost_pure]; omega⟩

theorem pointT_spec (G : K.Good V cov n D.S κ) (he : e.Ok P) {v b : ℤ} {Ms : List (ℤ × ℤ)} {Ls : List (ℤ × ℤ)} {s : TState ρ γ ν} (h : StateSim D V P vs l ω Ls s)
    (hb : Back v b Ls) (h1 : v < e.c.1) (h2 : e.c.1 ≤ b) (hM : ∀ L ∈ Ls, Moved D V P e vs vs' tk L ∧ (meets e L → L ∈ Ms)) :
    let q := pointT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) s
    StateSim D V (e.app P) vs' l ω Ls q.val ∧ q.cost ≤ (2 * κ + 1) * Ls.length + Ms.length + 1 + κ := by
  obtain ⟨o, h3, h4⟩ := h
  obtain ⟨a, b⟩ := passArt_spec G he h3 hb h1 h2 hM
  obtain ⟨c, d⟩ := G.fix (passT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) s.cells).val.2 h4
  exact ⟨⟨_, a, c⟩, by simp only [pointT, cost_bind, cost_pure]; omega⟩

/-! ### The output behind the last piece -/

theorem thru_outF (hP : OneEach P) {L : ℤ × ℤ} (h3 : D.xm ≤ l) {w : ℤ → ℤ} {j : ℤ} (j1 : l ≤ j) (j2 : j ≤ D.xp) : thru (strip (D.lst L P) L.1 L.2) l w j = outF P L.1 L.2 l w j := by
  have a := BelowHalf.Route.OfPiece.out_thru ((D.piece (fun _ => ∅) L).spot 0 0 (fun _ : Fin 0 => 0)) (D.lst L P) w j1
  have b := (Piece.out_iff (pc := D.piece (fun _ => ∅) L) (χ := fun _ : Fin 0 => 0) (n := 0) (K := 0) hP h3 j2 _).1 a
  exact WithBot.coe_inj.1 (b.symm.trans (out_coe j1))

/-- "By (route), used at every cut, a chain of pieces gives the same output as one slab, for any input." -/
theorem ArtSim.value (hP : OneEach P) (h3 : D.xm ≤ l) {v : ℤ} {Ls : List (ℤ × ℤ)} {cs : List (TCell ρ γ ν)} {o : ℤ → ℤ} (h : ArtSim D V P vs l ω Ls cs o) :
    ∀ {b : ℤ}, Back v b Ls → Ls ≠ [] → ∀ j, l ≤ j → j ≤ D.xp → o j = outF P v b l ω j := by
  induction h with
  | nil h => intro b _ hne; exact absurd rfl hne
  | @cons L Ls c cs w o h a b' c1 d f ih =>
    intro b hb _ j j1 j2
    obtain ⟨rfl, hL, hb⟩ := hb
    rw [f j j1 j2, thru_outF hP h3 j1 j2]
    rcases Ls with _ | ⟨M, Ls⟩
    · cases h with
      | nil h =>
        have : v = L.1 := hb
        rw [this]
        exact out_congr fun s s1 s2 => by rw [h s s1 (s2.trans j2)]
    · rw [out_congr (φ' := outF P v L.1 l ω) (P' := P) fun s s1 s2 => by rw [ih hb (List.cons_ne_nil _ _) s s1 (s2.trans j2)]]
      exact outF_comp hP (back_le hb) hL.le j1

end RangeLIS.PaperText.Below
