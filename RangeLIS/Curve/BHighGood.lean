import RangeLIS.Curve.BHighLeg
import RangeLIS.Curve.THValues

/-!
# B4, a high cell: standing in the sense of T2

**Paper:** `lem:small`, `lem:small-lists`, `lem:adoptions`, `lem:edges`.

**`high_good`**: a high cell in the state `HighIs` is `High.Good`: T2 can use it, with `H = P_C = 1` and two flags for one event.
* `stand_reads`: the direct entries of a layer at every date, for `Site.reads`: every read searches the version and walks to the layer (`seek_val`, `seek_cost`).  `stand_vals`: its value is that of the state.
* `lay_short`: at most one pivot for each height.
* "keep duplicates and count empty layers": here an empty draw is a copy of another one, so no more layers miss a pair than the sample says.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf (Term band layersS layersS_spec sorted_band)
open RangeLIS.BelowHalf.Piece (Turns Keep mark mark_of mark_mem score_band)
open RangeLIS.BelowHalf.Meet (Mat Shape)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now last : ℕ} {c : High σl} {l : Lay} {k κ : ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)}

theorem Adopted.Good.mono' {E : Adopted} {S : Shape} {M : ℕ → Mat} {ev at_ : ℕ → ℕ} {n κ κ' φ Pa H : ℕ} (h : E.Good S M ev at_ n κ φ Pa H) (hκ : κ ≤ κ') : E.Good S M ev at_ n κ' φ Pa H where
  dates := h.dates
  find s a b := let ⟨p, q, r⟩ := h.find s a b; ⟨p, q, r.trans hκ⟩
  date i a := let ⟨p, q⟩ := h.date i a; ⟨p, q.trans hκ⟩
  index i a := let ⟨p, q⟩ := h.index i a; ⟨p, fun b hb => ⟨(q b hb).1, (q b hb).2.trans hκ⟩⟩
  now_ s a b L x y := let ⟨p, q⟩ := h.now_ s a b L x y; ⟨p, q.trans (Nat.mul_le_mul_right _ hκ)⟩
  near i u t a b d e L x y := let ⟨p, q, r⟩ := h.near i u t a b d e L x y; ⟨p, q, r.trans (Nat.mul_le_mul_right _ hκ)⟩
  short := h.short
  allow := h.allow
  path := h.path

/-- At most one pivot for each height. -/
theorem lay_short {t : Term} {Z₀ : List Point} (h : LayIs q t Z₀ k l κ) (ht : t.l ≤ t.w) : (l.ps.size : ℤ) ≤ t.w - t.l := by
  have n : (l.ps.toList.map Prod.snd).Nodup := List.pairwise_map.2 (h.strict.imp fun a => ne_of_lt a.2)
  have s : (l.ps.toList.map Prod.snd).toFinset ⊆ Finset.Ioc t.l t.w := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact Finset.mem_Ioc.2 (h.points p hp).2
  have e := Finset.card_le_card s
  rw [List.toFinset_card_of_nodup n, List.length_map, Int.card_Ioc, Array.length_toList] at e
  omega

theorem lt_scale (n : ℕ) : n < 2 ^ lg n := by
  have : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  change n < 2 ^ (Nat.log 2 (n + 2) + 1)
  omega

/-- What a reader of a standing layer pays: the search for the version, the walk to the layer, and the read. -/
def Site.reads (q : Site) (PL : Price) : ℕ := PL.unit q.n 0 + 2 * (Log.price₂.1).unit q.n 0 + q.ws.length + 2

/-- The version of a layer as of a date. -/
theorem HighIs.ver_at (h : HighIs K V q c Z act s₀ now k κ date ver) (hs : Story q Z act s₀ last) (hl : now ≤ last) {γ : ℕ} (hγ : c.lays[γ]? = some l) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) :
    ∃ v, c.ver s γ = some v ∧ VerIs K V q c.t k l (Z s) (evs (evT c.t act) s₀ s) v := by
  have le : evs (evT c.t act) s₀ s ≤ c.log.size := h.track.size ▸ evs_mono _ h1 h2
  obtain ⟨v, v1, v2⟩ := layer_at (h.state _ le) hγ
  obtain ⟨-, L⟩ := (Log.price₂.2 (List (LayVer σl)) q.n)
  obtain ⟨-, -, -, fnd, -⟩ := L c.log date ver h.track.is
  obtain ⟨⟨-, f2⟩, -, f3, -⟩ := fnd s (by rw [h.track.zero]; exact h1)
  rw [h.track.find h1 h2] at f2
  refine ⟨v, ?_, ?_⟩
  · change ((c.log.at_ s).val).bind _ = _
    rw [f3, f2]; exact v1
  · exact ⟨by rw [h.quiet hs hl h1 h2]; exact v2.legs, v2.trees⟩

theorem High.seek_val (c : High σl) (s γ : ℕ) : (c.seekT s γ).val = c.ver s γ := by
  simp only [High.seekT, High.verT, High.ver, Log.peek, Log.at_, val_bind, val_pure]
  cases (c.log.get (c.log.find s).val).val with
  | none => rfl
  | some v => exact (nth_spec v.2 γ).1

theorem HighIs.seek_cost (h : HighIs K V q c Z act s₀ now k κ date ver) {s : ℕ} (h1 : s₀ ≤ s) (γ : ℕ) : (c.seekT s γ).cost ≤ 2 * (Log.price₂.1).unit q.n 0 + q.ws.length + 1 := by
  obtain ⟨-, get, -, fnd, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 c.log date ver h.track.is
  obtain ⟨⟨f1, -⟩, f3, -⟩ := fnd s (by rw [h.track.zero]; exact h1)
  obtain ⟨g1, g2⟩ := get _ f1
  have n2 := (nth_spec (ver (c.log.find s).val) γ).2
  rw [← (h.state _ f1).length_eq, h.count] at n2
  simp only [High.seekT, High.verT, cost_bind, g1]
  omega

/-- The entries of a standing layer have the values of the state. -/
theorem stand_vals (K : Kit σs σl) (q : Site) (c : High σl) (l : Lay) {γ s : ℕ} {v : LayVer σl} (hv : c.ver s γ = some v) :
    (∀ x p, ((c.stand K q γ l).rA s x p).val = (readA K q l v.st x p).val ∧ ((c.stand K q γ l).rA s x p).cost = (c.seekT s γ).cost + (readA K q l v.st x p).cost) ∧
      ∀ p j, ((c.stand K q γ l).rC s p j).val = (readC K q l v.st p j).val ∧ ((c.stand K q γ l).rC s p j).cost = (c.seekT s γ).cost + (readC K q l v.st p j).cost := by
  constructor <;> intro x p <;> simp only [High.stand, val_bind, cost_bind, High.seek_val, hv, and_self]

/-- **The direct entries of a layer at every date.** -/
theorem stand_reads (hK : Quick K V PL PS) (hq : q.Good) (h : HighIs K V q c Z act s₀ now k κ date ver) (hs : Story q Z act s₀ last) (hl : now ≤ last) {γ : ℕ} (hγ : c.lays[γ]? = some l) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) :
    ((c.stand K q γ l).rA s).Reads (full c.t.l c.t.h 0 l.last) (l.one q c.t (Z s)) (q.reads PL) ∧ ((c.stand K q γ l).rC s).Reads (full 0 l.last c.t.v c.t.w) (l.two q c.t (Z s)) (q.reads PL) := by
  obtain ⟨v, v1, ⟨b, -, v2⟩, -⟩ := h.ver_at hs hl hγ h1 h2
  have hr := (h.lays l (List.mem_of_getElem? hγ)).rim
  have sk := h.seek_cost h1 γ
  obtain ⟨a, b⟩ := stand_vals K q c l v1
  have r1 := read_one hK hq hr v2
  have r2 := read_two hK hq hr v2
  unfold Site.reads
  exact ⟨fun x p f => ⟨(a x p).1.trans (r1 x p f).1, by have := (r1 x p f).2; rw [(a x p).2]; omega⟩, fun p j f => ⟨(b p j).1.trans (r2 p j f).1, by have := (r2 p j f).2; rw [(b p j).2]; omega⟩⟩

/-- The price of a standing cell. -/
def standPrice (PL B : Price) : {P : Price // ∀ n, (∃ A : Price, PL.unit n 0 + 1 ≤ A.unit n 0 ∧ (legPrice A B).1.unit n 0 ≤ P.unit n 0) ∧ PL.unit n 0 + 2 * (Log.price₂.1).unit n 0 + 2 ≤ P.unit n 0 ∧ B.unit n 0 ≤ P.unit n 0 ∧ 8 ≤ P.unit n 0} := by
  obtain ⟨A, hA⟩ : Cheap fun n _ => PL.unit n 0 + 1 := by cheap
  obtain ⟨Q, hQ⟩ : Cheap fun n _ => (legPrice A B).1.unit n 0 + (PL.unit n 0 + 2 * (Log.price₂.1).unit n 0 + 2) + B.unit n 0 + 8 := by cheap
  exact ⟨Q, fun n => by have := hQ n 0; beta_reduce at this; exact ⟨⟨A, hA n 0, by omega⟩, by omega, by omega, by omega⟩⟩

theorem Site.reads_le (q : Site) (hq : q.Good) (PL B : Price) : q.reads PL ≤ q.unit (standPrice PL B).1 1 := by
  obtain ⟨-, p2, -⟩ := (standPrice PL B).2 q.n
  have M1 := hq.bins.1
  unfold Site.reads Site.unit
  rw [pow_one]
  calc _ ≤ (PL.unit q.n 0 + 2 * (Log.price₂.1).unit q.n 0 + 2) * (q.ws.length + 1) := by nlinarith [Nat.zero_le ((PL.unit q.n 0 + 2 * (Log.price₂.1).unit q.n 0 + 1) * q.ws.length)]
    _ ≤ _ := Nat.mul_le_mul p2 (Nat.le_mul_of_pos_left _ (by omega))

/-- Both legs of a layer. -/
theorem legs_good (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) {B : Price} (ht : q.spot.Takes c.t) (h : HighIs K V q c Z act s₀ now k (B.unit q.n 0) date ver) (hl : now ≤ last) (far : ∀ i, c.log.size < i → now < date i) {γ : ℕ} (hγ : c.lays[γ]? = some l) :
    (c.leg K q γ l false).Good (full c.t.l c.t.h 0 l.last) (fun s => l.one q c.t (Z s)) (evT c.t act) date now (q.unit (standPrice PL B).1 1) 2 1 1 ∧
      (c.leg K q γ l true).Good (full 0 l.last c.t.v c.t.w) (fun s => l.two q c.t (Z s)) (evT c.t act) date now (q.unit (standPrice PL B).1 1) 2 1 1 := by
  have hq := hG.site
  have hs := hG.story
  have L := h.lays l (List.mem_of_getElem? hγ)
  obtain ⟨⟨A, p1, p2⟩, -⟩ := (standPrice PL B).2 q.n
  have q1 := ht.low; have q2 : c.t.w ≤ q.n := ht.top; have q3 := ht.right; have q4 := ht.left; have q5 := ht.mark; have q6 := ht.site
  have la : 0 ≤ l.last ∧ l.last - 0 ≤ q.n := by have := L.some; have := L.few; unfold Lay.last; omega
  have qu : ∀ s, s₀ ≤ s → s ≤ now → l.one q c.t (Z s) = l.one q c.t (Z (date (evs (evT c.t act) s₀ s))) ∧ l.two q c.t (Z s) = l.two q c.t (Z (date (evs (evT c.t act) s₀ s))) := fun s a b => by
    unfold Lay.one Lay.two; rw [h.quiet hs hl a b]; exact ⟨rfl, rfl⟩
  have pa : ∀ u t, s₀ ≤ u → u ≤ t → t ≤ now → _ := fun u t a b d => legs_path (t := c.t) hs hq L.rim a b (d.trans hl)
  have rd : ∀ i ≤ c.log.size, ∃ v, (ver i)[γ]? = some v ∧ (readA K q l v.st).Reads (full c.t.l c.t.h 0 l.last) (l.one q c.t (Z (date i))) (PL.unit q.n 0 + 1) ∧ (readC K q l v.st).Reads (full 0 l.last c.t.v c.t.w) (l.two q c.t (Z (date i))) (PL.unit q.n 0 + 1) := fun i hi => by
    obtain ⟨v, v1, ⟨b, -, v2⟩, -⟩ := layer_at (h.state i hi) hγ
    exact ⟨v, v1, read_one hK hq L.rim v2, read_two hK hq L.rim v2⟩
  have mv : ∀ i < c.log.size, ∃ v I J, (ver (i + 1))[γ]? = some v ∧ (v.A = some I ∧ Exact I.testT (full c.t.l c.t.h 0 l.last) (fun x p => l.one q c.t (Z (date (i + 1))) x p - l.one q c.t (Z (date i)) x p) (B.unit q.n 0)) ∧
      v.C = some J ∧ Exact J.testT (full 0 l.last c.t.v c.t.w) (fun x p => l.two q c.t (Z (date (i + 1))) x p - l.two q c.t (Z (date i)) x p) (B.unit q.n 0) := fun i hi => by
    obtain ⟨cur, a, m⟩ := h.move i hi
    obtain ⟨v, v1, v2⟩ := layer_at m.step hγ
    obtain ⟨⟨I, i1, i2⟩, J, j1, j2⟩ := v2.index
    have e : l.one q c.t (Z cur) = l.one q c.t (Z (date i)) ∧ l.two q c.t (Z cur) = l.two q c.t (Z (date i)) := by unfold Lay.one Lay.two; rw [m.same]; exact ⟨rfl, rfl⟩
    rw [m.date.1]
    rw [e.1] at i2; rw [e.2] at j2
    exact ⟨v, I, J, v1, ⟨i1, i2⟩, j1, j2⟩
  have up : q.unit (legPrice A B).1 1 ≤ q.unit (standPrice PL B).1 1 := Nat.mul_le_mul_right _ p2
  refine ⟨Adopted.Good.mono' (leg_good (A := A) (B := B) hq h far false ⟨q6, by omega⟩ la (fun s a b => (qu s a b).1) (fun i hi => ?_) (fun i hi => ?_) fun u t a b d => (pa u t a b d).1) up,
    Adopted.Good.mono' (leg_good (A := A) (B := B) hq h far true la ⟨q5, by omega⟩ (fun s a b => (qu s a b).2) (fun i hi => ?_) (fun i hi => ?_) fun u t a b d => (pa u t a b d).2) up⟩
  · obtain ⟨v, v1, v2, -⟩ := rd i hi
    exact ⟨v, v1, fun x p f => ⟨(v2 x p f).1, (v2 x p f).2.trans p1⟩⟩
  · obtain ⟨v, I, J, v1, v2, -⟩ := mv i hi
    exact ⟨v, I, v1, v2⟩
  · obtain ⟨v, v1, -, v2⟩ := rd i hi
    exact ⟨v, v1, fun x p f => ⟨(v2 x p f).1, (v2 x p f).2.trans p1⟩⟩
  · obtain ⟨v, I, J, v1, -, v2⟩ := mv i hi
    exact ⟨v, J, v1, v2⟩

end RangeLIS.Curve.Little
