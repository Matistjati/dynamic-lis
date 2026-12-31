import RangeLIS.Curve.QNetPrice
import RangeLIS.Curve.PAt
import RangeLIS.Curve.PTrace
import RangeLIS.PaperText.FRanks

/-!
# P6 with P5: the screen of a layer or of a starting tree between two dates of one period

**Paper:** `lem:row-screen`, `cor:row-long`, `lem:sources`.

`Net.NetScreenGood` asks for flat roles with right operations.  Here they come from the trees of P5 (`netGood`, `traceGood`, `atGood`), so only this is left to assume:

| text | here |
|---|---|
| "assume the services of the groups" | `Nest.Served` at both dates |
| "Apply T5 once per such list, so that it receives its **own** event count" | `raw`: the raw test of every touched role, `X (c + 1)` with the number `c` of its own events, and its allowance `PR` once |
| "event logs" | `log`: a program that lists the slots of the events between the dates |
| the scores at the start of the period | `old` |

**`nestScreenGood`** is (17), second row, for boxes: at most `≲ a` flags, a member of the full list for `≲ 1`, and `≲ (1 + g + F) (D + 1) + Σ P'_G + Σ_touched PR` once.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Low (scores)
open DynLIS.CubeOuter (Price lg)
open Steps

/-- The same period at a later date, after the events `es`. -/
def Field.later (W : Field) (es : List Ev) : Field := ⟨W.d, W.e, W.p, W.P, W.es ++ es⟩

/-- The two dates of a comparison. -/
def Field.at_ (W : Field) (es : List Ev) (s : Bool) : Field := if s then W.later es else W

/-- The slots of the events between the dates, in the slots `(w, y]` and on the labels: "event logs". -/
def Field.slots (W : Field) (es : List Ev) (w y : ℤ) : List ℤ := (es.filter fun e => decide (Ev.InBox w y W.d W.e e)).map fun e => e.c.1

/-- The number of events between the dates on the role `r`. -/
def Field.own (W : Field) (es : List Ev) (r : Role) : ℕ := es.countP fun e => decide (Ev.InBox r.x r.y W.d W.e e)

/-- The programs of P5 at the two dates, for P6. -/
def nestTools {ν : Type} [Inhabited ν] (T : Bool → Tools ν) (old : ℤ → ℤ → Steps ℤ) (log : Steps (List ℤ)) (raw : Role → List (Case ν) → Steps (List Bool)) (b h f : ℕ) {m : ℕ} (N : Nest m) : Net.Tools ν :=
  ⟨fun s => N.tracesT (T s) old b h, (T false).low, log, N.atT f, raw⟩

/-- **(17), second row, for boxes**, for a tree of P5.  `D`: all events of the period on this tree until the later date; `a`: those between the two dates. -/
def NestScreenGood (Q : Price) : Prop := ∀ (ν : Type) [Inhabited ν] (W : Field) (es : List Ev) (T : Bool → Tools ν) (Note : Bool → Role → ℤ → ℤ → ν → Prop) (PG PR : Role → ℕ) (old : ℤ → ℤ → Steps ℤ) (log : Steps (List ℤ))
    (raw : Role → List (Case ν) → Steps (List Bool)) (κ φ X n b h f m F : ℕ) (N : Nest m) (w y lo hi : ℤ),
  (1 ≤ F ∧ 1 ≤ m ∧ 1 ≤ X) → (W.later es).Good lo hi → N.Ok W w y lo hi → N.Below F → (N.roles.map Role.id).Nodup → lo ≤ hi →
  (∀ s, (T s).Good W lo hi κ) → (∀ s, N.Served (W.at_ es s) (Note s) κ φ (T s).desk PG) →
  (W.e - W.d < 2 ^ b ∧ b ≤ lg n + 1) → ((hi + W.e) - (lo + W.d) + 1 < 2 ^ h ∧ h ≤ lg n + 1) → (N.width < 2 ^ f ∧ F ≤ 2 ^ f ∧ f ≤ lg n + 1) →
  (∀ i j, lo ≤ i → i ≤ hi → (W.p i).2 ≤ j → j ≤ W.e → (old i j).val = scores W.P W.p y i j ∧ (old i j).cost ≤ κ) →
  (log.val = W.slots es w y ∧ log.cost ≤ κ * (log.val.length + 1)) → m * log.val.length ≤ n →
  let S := N.net W y lo hi
  let P := fun s => (W.at_ es s).now
  let R := S.touched log.val
  (∀ r ∈ R, TestGood (fun _ => S.slabOf P r) (fun _ s => Note s r) 0 (raw r) (X * W.own es r) ((κ + 1) * X) ((κ + 1) * (X * (W.own es r + 1) + PR r))) →
  let a := log.val.length
  let D := (W.later es).count w y
  let U := Q.unit n κ
  let Y := levels n m * (φ + 1) * X
  let ρ := 40 * U ^ 2 * Y ^ 2 * m * ((1 + N.width + m * F) * (D + 1)) + U ^ 2 * (Y * N.allow PG + (R.map PR).sum)
  a ≤ D ∧ (Net.netScreenT (nestTools T old log raw b h f N) h (h + 1)).Good (rect S.shape W.d) (wide S.shape (gap fun s => scores (P s) W.p y)) U (5 * Y * (m * a)) ρ ∧
    (Net.netScreenT (nestTools T old log raw b h f N) h (h + 1)).Good S.shape (gap fun s => scores (P s) W.p y) U (5 * Y * (m * a)) ρ

/-! ### The two dates -/

variable {W : Field} {es : List Ev}

theorem ok_same {W W' : Field} (e : W'.p = W.p) : ∀ {h : ℕ} {N : Nest h} {w y lo hi : ℤ}, N.Ok W w y lo hi → N.Ok W' w y lo hi
  | _, .zero, _, _, _, _, h => by obtain ⟨h1, h2, h3⟩ := h; exact ⟨h1, h2, fun q => by rw [e]; exact h3 q⟩
  | _, .row _ _ _ _ _ _ _, _, _, _, _, h => by
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, fun k hk => ok_same e (h3 k hk)⟩

theorem Field.at_same (W : Field) (es : List Ev) (s : Bool) : (W.at_ es s).p = W.p ∧ (W.at_ es s).d = W.d ∧ (W.at_ es s).e = W.e ∧ (W.at_ es s).P = W.P := by
  cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem Field.at_good {lo hi : ℤ} (h : (W.later es).Good lo hi) (s : Bool) : (W.at_ es s).Good lo hi := by
  cases s
  · exact ⟨h.one, (okRun_append.1 (show OkRun W.P (W.es ++ es) from h.run)).1, h.order, h.labels⟩
  · exact h

theorem Tools.Good.at_ {ν : Type} {T : Tools ν} {lo hi : ℤ} {κ : ℕ} (h : T.Good W lo hi κ) (s : Bool) : T.Good (W.at_ es s) lo hi κ := by
  cases s <;> exact ⟨h.ends, h.low⟩

theorem Field.count_at (s : Bool) (w y : ℤ) : (W.at_ es s).count w y ≤ (W.later es).count w y := by
  cases s
  · show W.es.countP _ ≤ (W.es ++ es).countP _
    rw [List.countP_append]; exact Nat.le_add_right _ _
  · exact le_rfl

theorem Field.now_later (W : Field) (es : List Ev) : (W.later es).now = runEv W.now es := by
  show runEv W.P (W.es ++ es) = _
  unfold Field.now runEv; rw [List.foldl_append]

theorem slots_length (w y : ℤ) : (W.slots es w y).length = es.countP fun e => decide (Ev.InBox w y W.d W.e e) := by
  rw [Field.slots, List.length_map, List.countP_eq_length_filter]

/-- "So that it receives its own event count": the slots of the log in the slab of a role are its events. -/
theorem slots_own {w y : ℤ} {r : Role} (h1 : w ≤ r.x) (h2 : r.y ≤ y) : (W.slots es w y).countP (fun c => decide (r.Holds c)) = W.own es r := by
  rw [Field.slots, List.countP_map, Field.own, List.countP_filter]
  refine List.countP_congr fun e _ => ?_
  have a : decide (r.Holds e.c.1) = true ↔ r.x < e.c.1 ∧ e.c.1 ≤ r.y := decide_eq_true_iff
  have b : ∀ x z, decide (Ev.InBox x z W.d W.e e) = true ↔ x < e.c.1 ∧ e.c.1 ≤ z ∧ W.d < e.c.2 ∧ e.c.2 ≤ W.e := fun x z => decide_eq_true_iff
  show (decide (r.Holds e.c.1) && decide (Ev.InBox w y W.d W.e e)) = true ↔ _
  rw [Bool.and_eq_true, a, b, b]
  constructor
  · rintro ⟨⟨a, b⟩, -, -, c, d⟩; exact ⟨a, b, c, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b⟩, by omega, by omega, c, d⟩

theorem slots_quiet {w y c z : ℤ} (h1 : w < c) (h2 : c ≤ y) (h3 : W.d < z) (h4 : z ≤ W.e) (h : c ∉ W.slots es w y) : (c, z) ∈ W.now ↔ (c, z) ∈ (W.later es).now := by
  rw [Field.now_later]
  by_contra hn
  obtain ⟨e, he, ec⟩ := runEv_diff es W.now (c, z) (by tauto)
  refine h (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, by rw [ec]⟩)
  rw [decide_eq_true_eq, Ev.InBox, ec]; exact ⟨h1, h2, h3, h4⟩

end RangeLIS.Curve.Pass
