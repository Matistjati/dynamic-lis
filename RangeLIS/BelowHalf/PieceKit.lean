module

public import RangeLIS.BelowHalf.PieceKitRead

/-!
# Range LIS with both operations below `√n`, parts 8 and 9: a small piece is a `Kit`

**`pieceKit`**: from the contract `PieceGood` of a small piece, and from nothing else, the contract `Kit.Good` that the routes and the
replay use. The only other hypothesis is that of the statement itself, `Vecs.Good` for the vectors at the cuts.

**Price.** Let `u = P.unit n κ₀ (|ws| + 1)²`. One unit of the piece is at most `2 u` (`unit_le`). An installation has at most `2 T²` points, so an edit costs at most
`2 u (T + 2 T)` and a pair without a name `2 u (2 T + 1)`: at most `6 u T`. An installation with its names costs at most `(4 u + 4) (m + T)`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open DynLIS.CubeOuter (Price)
open Piece (Spot PieceOps PieceInv PieceGood Ink Setup Covered Turns shifted)

namespace OfPiece

variable {ι γ τ ν ρ : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {P : Price} {U : Vecs ρ} {vec : ρ → ℤ → ℤ → (ℤ → ℤ) → Prop} {κ₀ n T : ℕ} {ws : List ℕ}

/-! ### The first names -/

/-- If every state is right and costs at most `u`, all are, for the names from `k` on. -/
theorem names_spec {β : Type} (q : Spot) (I : Ink) (s : ι) (u : ℕ) (R : Nm ν → β → Prop) : ∀ (ins : List (ℤ × ρ)) (ls : List β) (k : ℕ), ins.length = ls.length →
    (∀ i p, ls[i]? = some p → R ⟨((k + i : ℕ) : ℤ), (O.name q I s ((k + i : ℕ) : ℤ)).val⟩ p ∧ (O.name q I s ((k + i : ℕ) : ℤ)).cost ≤ u) →
    Match R (names O q I s k ins).val ls ∧ (names O q I s k ins).cost ≤ ins.length * (u + 1) + 1
  | [], [], k, _, _ => ⟨.nil, by simp [names]⟩
  | [], _ :: _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, h, _ => absurd h (by simp)
  | x :: ins, p :: ls, k, h, H => by
    obtain ⟨h1, h2⟩ := H 0 p rfl
    obtain ⟨r1, r2⟩ := names_spec q I s u R ins ls (k + 1) (by simpa using h) fun i p' hp => by
      have := H (i + 1) p' (by simpa using hp)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    simp only [Nat.add_zero] at h1 h2
    refine ⟨.cons h1 r1, ?_⟩
    simp only [names, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.succ_mul]
    omega

/-! ### The operations -/

/-- The price of a unit, for a version of the frame. -/
theorem Geo.price {g : Ver ι γ ρ} {F : Frame} {Z : List Point} {k : ℕ} (G : Geo V U n T ws κ₀ g F Z k) (P : Price) :
    g.q.unit P (κ₀ + 1) ≤ 2 * (P.unit n κ₀ * (ws.length + 1) ^ 2) := by
  have := unit_le P g.q κ₀
  rw [G.spot] at this ⊢
  exact this

theorem Geo.axes {g : Ver ι γ ρ} {F : Frame} {Z : List Point} {k : ℕ} (G : Geo V U n T ws κ₀ g F Z k) :
    (g.q.x₀ = F.x₀ ∧ g.q.x₁ = F.x₁) ∧ (g.q.a = F.a ∧ g.q.b = F.b) ∧ g.q.T = T := by
  rw [G.spot]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

theorem build_spec (hP : PieceGood O V P) (hU : U.Good vec κ₀) (hT : 1 ≤ T) (hn : T ≤ n) {F : Frame} {Z : List Point} {ins : List (ℤ × ρ)} {ls : List (ℤ × (ℤ → ℤ))}
    (hF : F.Good n Z) (hm : Z.length ≤ 2 * T ^ 2) (hk : ins.length ≤ T) (hc : Covered (spotOf n T ws F 0) Z Z) (hL : Feeds F ls) (H : Stand vec F.b ins ls) :
    let r := build O U (spotOf n T ws F 0) ins Z
    (Geo V U n T ws κ₀ r.val.1 F Z 0 ∧ r.val.1.Z₀ = Z ∧ Match (fun x p => Right V U κ₀ r.val.1 Z x p.1 p.2) r.val.2 ls) ∧
      r.cost ≤ 8 * (P.unit n κ₀ * (ws.length + 1) ^ 2 + κ₀ + 1) * (Z.length + T) := by
  intro r
  have good : (r.val.1.setup U κ₀).Good := setup_good hU hT hn hF hk hL H _ _
  have hu := unit_le P (spotOf n T ws F ins.toArray.size) κ₀
  obtain ⟨⟨b1, b2⟩, b3⟩ := hP _ good
  have G : Geo V U n T ws κ₀ r.val.1 F Z 0 := ⟨rfl, good, hm, hc, b1⟩
  have nm := (b3 r.val.1.s r.val.1.g Z 0 b1).1
  have len := H.length_eq
  obtain ⟨n1, n2⟩ := names_spec (O := O) (spotOf n T ws F ins.toArray.size) (ink U ins.toArray) r.val.1.s ((spotOf n T ws F ins.toArray.size).unit P (κ₀ + 1))
    (fun x p => Right V U κ₀ r.val.1 Z x p.1 p.2) ins ls 0 len fun i p hp => by
      have hi := (List.getElem?_eq_some_iff.1 hp).1
      have sz : ins.toArray.size = ins.length := by simp
      have i1 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
      have i2 : (i : ℤ) ≤ (ins.toArray.size : ℤ) - 1 := by omega
      obtain ⟨m1, m2⟩ := nm i i1 i2
      obtain ⟨r1, r2⟩ := read_at hU H hp
      rw [Nat.zero_add]
      exact ⟨⟨⟨i1, i2⟩, r1.1, _, fun t h1 h2 => (r2 t h1 h2).1, m1⟩, m2⟩
  refine ⟨⟨G, rfl, n1⟩, ?_⟩
  have c : r.cost = ins.length + 1 + ((O.build (spotOf n T ws F ins.toArray.size) (ink U ins.toArray) Z).cost +
      (names O (spotOf n T ws F ins.toArray.size) (ink U ins.toArray) r.val.1.s 0 ins).cost) := rfl
  rw [c]
  change (O.build (spotOf n T ws F ins.toArray.size) (ink U ins.toArray) Z).cost ≤ (spotOf n T ws F ins.toArray.size).unit P (κ₀ + 1) * (Z.length + T) at b2
  change (spotOf n T ws F ins.toArray.size).unit P (κ₀ + 1) ≤ 2 * (P.unit n κ₀ * (ws.length + 1) ^ 2) at hu
  generalize (spotOf n T ws F ins.toArray.size).unit P (κ₀ + 1) = v at *
  generalize P.unit n κ₀ * (ws.length + 1) ^ 2 = u at *
  have e1 : ins.length * (v + 1) ≤ T * (2 * u + 1) := Nat.mul_le_mul hk (by omega)
  have e2 : v * (Z.length + T) ≤ 2 * u * (Z.length + T) := Nat.mul_le_mul_right _ hu
  nlinarith [Nat.zero_le (u * Z.length), Nat.zero_le (u * T), Nat.zero_le (κ₀ * (Z.length + T))]

theorem raw_spec (hP : PieceGood O V P) (hT : 1 ≤ T) {g : Ver ι γ ρ} {F : Frame} {Z : List Point} {k : ℕ} {i j : ℤ} (G : Geo V U n T ws κ₀ g F Z k) (h1 : F.a ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ F.b) : (O.raw g.q g.s g.g i j).val = strip Z F.x₀ F.x₁ i j ∧ (O.raw g.q g.s g.g i j).cost ≤ 8 * (P.unit n κ₀ * (ws.length + 1) ^ 2 + κ₀ + 1) * T := by
  obtain ⟨⟨x0, x1⟩, ⟨a, b⟩, t⟩ := G.axes
  obtain ⟨r1, r2⟩ := ((hP _ G.good).2 g.s g.g Z k G.geo).2.1 G.sure i j (a.le.trans h1) h2 (h3.trans b.ge)
  have hu := G.price P
  have hd := div_le hT G.small
  change (O.raw g.q g.s g.g i j).val = strip Z g.q.x₀ g.q.x₁ i j at r1
  change (O.raw g.q g.s g.g i j).cost ≤ g.q.unit P (κ₀ + 1) * (g.Z₀.length / g.q.T + 1) at r2
  rw [x0, x1] at r1
  rw [t] at r2
  refine ⟨r1, r2.trans ((Nat.mul_le_mul hu (show _ ≤ 3 * T by omega)).trans ?_)⟩
  nlinarith [Nat.zero_le (P.unit n κ₀ * (ws.length + 1) ^ 2 * T), Nat.zero_le (κ₀ * T)]

theorem edit_spec (hP : PieceGood O V P) (hT : 1 ≤ T) {g : Ver ι γ ρ} {F : Frame} {Z Z' : List Point} {k : ℕ} (z : Point) (up : Bool) (G : Geo V U n T ws κ₀ g F Z k) (hk : k < T)
    (ht : Turns up z Z Z') (hF : F.Good n Z') (hc : Covered (spotOf n T ws F 0) g.Z₀ Z') : let r := edit O g z up
    (Geo V U n T ws κ₀ r.val.1 F Z' (k + 1) ∧ r.val.1.Z₀ = g.Z₀ ∧ Leads V U κ₀ r.val.2 g Z r.val.1 Z') ∧ r.cost ≤ 8 * (P.unit n κ₀ * (ws.length + 1) ^ 2 + κ₀ + 1) * T := by
  intro r
  obtain ⟨-, -, t⟩ := G.axes
  have hq : g.q.Holds Z' := by rw [G.spot]; exact holds_of hF
  have hs : Covered g.q g.Z₀ Z' := by rw [G.spot]; exact hc
  obtain ⟨r1, r2, r3⟩ := ((hP _ G.good).2 g.s g.g Z k G.geo).2.2.1 z up Z' (hk.trans_eq t.symm) ht hq
  have hu := G.price P
  have hd := div_le hT G.small
  have c : r.cost = (O.edit g.q g.s g.g z up).cost := rfl
  change (O.edit g.q g.s g.g z up).cost ≤ g.q.unit P (κ₀ + 1) * (g.q.T + g.Z₀.length / g.q.T) at r3
  rw [t] at r3
  refine ⟨⟨⟨G.spot, G.good, G.small, hs, r1⟩, rfl, rfl, rfl, r2⟩, ?_⟩
  rw [c]
  refine r3.trans ((Nat.mul_le_mul hu (show _ ≤ 3 * T by omega)).trans ?_)
  nlinarith [Nat.zero_le (P.unit n κ₀ * (ws.length + 1) ^ 2 * T), Nat.zero_le (κ₀ * T)]

theorem shift_spec (hP : PieceGood O V P) {g : Ver ι γ ρ} {F : Frame} {Z : List Point} {k : ℕ} {x : Nm ν} {l : ℤ} {w : ℤ → ℤ} (e : Wave) (G : Geo V U n T ws κ₀ g F Z k)
    (N : Right V U κ₀ g Z x l w) : let r := shift O U g x e
    (Right V U κ₀ g Z r.val.1 l (fun t => w t + e.at t) ∧
      ∀ j, l ≤ j → j ≤ F.b → thru (strip Z F.x₀ F.x₁) l (fun t => w t + e.at t) j = thru (strip Z F.x₀ F.x₁) l w j + r.val.2.at j) ∧
      r.cost ≤ 8 * (P.unit n κ₀ * (ws.length + 1) ^ 2 + κ₀ + 1) := by
  intro r
  obtain ⟨⟨x0, x1⟩, ⟨-, b⟩, -⟩ := G.axes
  obtain ⟨num, start, β, hβ, name⟩ := N
  obtain ⟨⟨r1, r2⟩, r3⟩ := (((hP _ G.good).2 g.s g.g Z k G.geo).2.2.2 x.i β x.v num.1 num.2 name G.sure).2.1 e.up e.lo e.hi
  have hβ' : ∀ t, l ≤ t → t ≤ g.q.b → shifted e.up e.lo e.hi β t = w t + e.at t := fun t h1 h2 => by rw [← hβ t h1 h2]; rfl
  change g.q.Moves (lowS g.roots x.i).val _ _ _ _ _ _ at r2
  rw [start] at r2
  refine ⟨⟨⟨num, start, _, hβ', r1⟩, fun j h1 h2 => ?_⟩, ?_⟩
  · rw [← x0, ← x1]
    exact moves_thru r2 hβ hβ' h1 (h2.trans b.ge)
  · have hu := G.price P
    have c : r.cost = (O.shift g.q (ink U g.roots) g.s g.g x.v e.up e.lo e.hi).cost := rfl
    change (O.shift g.q (ink U g.roots) g.s g.g x.v e.up e.lo e.hi).cost ≤ g.q.unit P (κ₀ + 1) at r3
    omega

theorem apply_spec (hP : PieceGood O V P) {t : Tkt ι γ ρ τ} {g g' : Ver ι γ ρ} {F : Frame} {Z Z' : List Point} {k k' : ℕ} {x : Nm ν} {l : ℤ} {w : ℤ → ℤ}
    (G : Geo V U n T ws κ₀ g F Z k) (G' : Geo V U n T ws κ₀ g' F Z' k') (L : Leads V U κ₀ t g Z g' Z') (N : Right V U κ₀ g Z x l w) : let r := apply O U t x
    (Right V U κ₀ g' Z' r.val.1 l w ∧ ∀ j, l ≤ j → j ≤ F.b → thru (strip Z' F.x₀ F.x₁) l w j = thru (strip Z F.x₀ F.x₁) l w j + r.val.2.at j) ∧
      r.cost ≤ 8 * (P.unit n κ₀ * (ws.length + 1) ^ 2 + κ₀ + 1) := by
  intro r
  obtain ⟨⟨x0, x1⟩, ⟨-, b⟩, -⟩ := G.axes
  obtain ⟨old, new, tick⟩ := L
  have sure' : Covered g.q g.Z₀ Z' := by have := G'.sure; rw [new] at this; exact this
  obtain ⟨num, start, β, hβ, name⟩ := N
  obtain ⟨⟨r1, r2⟩, r3⟩ := (((hP _ G.good).2 g.s g.g Z k G.geo).2.2.2 x.i β x.v num.1 num.2 name G.sure).2.2 t.t t.up Z' tick sure'
  change g.q.Moves (lowS g.roots x.i).val _ _ _ _ _ _ at r2
  rw [start] at r2
  have e : r = apply O U ⟨g, t.t, t.up⟩ x := by rw [← old]
  rw [e, new]
  refine ⟨⟨⟨num, start, β, hβ, r1⟩, fun j h1 h2 => ?_⟩, ?_⟩
  · rw [← x0, ← x1]
    exact moves_thru r2 hβ hβ h1 (h2.trans b.ge)
  · have hu := G.price P
    have c : (apply O U ⟨g, t.t, t.up⟩ x).cost = (O.apply g.q (ink U g.roots) g.s t.t x.v).cost := rfl
    change (O.apply g.q (ink U g.roots) g.s t.t x.v).cost ≤ g.q.unit P (κ₀ + 1) at r3
    omega

/-! ### The contract -/

theorem kit_good (hP : PieceGood O V P) (hU : U.Good vec κ₀) (hT : 1 ≤ T) (hn : T ≤ n) :
    (kit O U n T ws).Good (inv V U vec n T ws κ₀) (fun F Z₀ Z => Covered (spotOf n T ws F 0) Z₀ Z) n T (8 * (P.unit n κ₀ * (ws.length + 1) ^ 2 + κ₀ + 1)) where
  pos := ⟨by omega, hT⟩
  vec_congr := hU.congr
  rd a b c := (hU.rd a b c).imp id (·.trans (by omega))
  fix e a := (hU.fix e a).imp id (·.trans (by omega))
  build a b c d e f := build_spec hP hU hT hn a b c d e f
  raw a b c d := raw_spec hP hT a b c d
  edit z up a b c d e := edit_spec hP hT z up a b c d e
  name_congr := fun G N h => by
    obtain ⟨num, start, β, hβ, name⟩ := N
    exact ⟨num, start, β, fun t h1 h2 => (hβ t h1 h2).trans (h t h1 (h2.trans_eq G.axes.2.1.2)), name⟩
  shift e a b := shift_spec hP e a b
  apply a b c d := apply_spec hP a b c d

end OfPiece

/-- **A small piece is a kit**, for all `n`, `T`, `ws`. The programs are `OfPiece.kit O U n T ws`. -/
theorem pieceKit {ι γ τ ν ρ : Type} (O : PieceOps ι γ τ ν) (V : PieceInv ι γ τ ν) (P : Price) (U : Vecs ρ) (vec : ℕ → ρ → ℤ → ℤ → (ℤ → ℤ) → Prop) (hP : PieceGood O V P)
    (n T κ₀ : ℕ) (ws : List ℕ) (hU : U.Good (vec n) κ₀) (hT : 1 ≤ T) (hn : T ≤ n) :
    (OfPiece.kit O U n T ws).Good (OfPiece.inv V U (vec n) n T ws κ₀) (fun F Z₀ Z => Covered (spotOf n T ws F 0) Z₀ Z) n T (8 * (P.unit n κ₀ * (ws.length + 1) ^ 2 + κ₀ + 1)) :=
  OfPiece.kit_good hP hU hT hn

end RangeLIS.BelowHalf.Route
