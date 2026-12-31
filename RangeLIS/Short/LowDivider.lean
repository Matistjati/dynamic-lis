import RangeLIS.Short.LowLife
import RangeLIS.Short.CrossTerm

/-!
# Short proof, low calculations, 2: the divider calculation

**Paper:** `lem:inputs`: "`d_τ` is a profile with a single source in the turned grid, so its helper is that of a leg calculation".

`divG`: what the divider calculation gets.  `div_sits`: it is a leg calculation of the kind that `LegClaims` speaks of.
`div_read`, `div_diff`: its side gives the divider profile at the last save, and the helper of its change, at the dates of the rectangle.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Screen full)
open RangeLIS.Curve.Ind (Truth Place)
open Pass (Term)

variable {W : Truth} {r : Life} {E : Env} {Dv : SMaker} {h k K ω : ℕ}

/-- The heights `(d, μ]`. -/
def divBox (G : Given) : Term := ⟨G.I.d, G.I.d, G.mid, G.mid⟩

def divG (G : Given) : Given := { fstG G (divBox G) [] with src := [((G.sd.X : ℤ) - G.I.b, (G.sd.n : ℤ) - G.mid)], i₀ := 0, mid := 0 }

theorem divG_val (G : Given) : (dividerGivenT G).val = divG G ∧ (dividerGivenT G).cost ≤ 2 * G.Z.length + 2 := by
  constructor
  · unfold dividerGivenT
    simp only [val_bind, val_pure, val_filterL, (Curve.Low.turnPts_spec _ _ _ _).1, List.append_nil]
    rfl
  · unfold dividerGivenT
    simp only [cost_bind, cost_pure, val_filterL, cost_filterL, (Curve.Low.turnPts_spec _ _ _ _).2]
    have := List.length_filter_le (fun c : PaperText.Below.Pt => decide (G.I.d < c.2 ∧ c.2 ≤ G.mid)) G.Z
    omega

/-- What a low rectangle has, for the parts. -/
structure Room (W : Truth) (E : Env) (h : ℕ) (r : Life) : Prop where
  ok : r.Ok W E
  mid : r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e
  unit : InUnit h W r

theorem Room.box (H : Room W E h r) : InUnitBox r (divBox r.G) := ⟨le_rfl, le_rfl, H.mid.1, le_rfl, H.mid.2⟩

theorem Room.sizes (H : Room W E h r) : 16 ≤ r.G.N.g ∧ 16 * r.G.N.g ≤ r.G.N.S ∧ r.G.N.S ≤ W.n := by
  have z := H.ok.nums.2
  have g := z.g16
  have M := Curve.Sample.bins_pos E.n
  have g2 : r.G.N.g ^ 2 ≤ r.G.N.S := (Nat.le_mul_of_pos_left _ M).trans z.bins
  have a : 16 * r.G.N.g ≤ r.G.N.S := le_trans (by nlinarith) g2
  exact ⟨g, a, by rw [H.ok.size]; exact le_trans (by nlinarith) z.root⟩

theorem div_fits (H : Room W E h r) : (divG r.G).Fits W r.G.I.D₀ r.G := by
  have b := H.box
  have F := fst_fits (ps := []) H.ok b (Nat.zero_le _) ⟨fun p h1 h2 => absurd (h1.trans h2) (by show ¬ (1 : ℤ) ≤ 0; omega), fun i j h1 h2 _ => absurd (h1.1.trans h1.2) (by show ¬ (1 : ℤ) ≤ 0; omega)⟩ List.Pairwise.nil (fun p hp => absurd hp List.not_mem_nil)
  refine { F with srcs := ⟨fun v hv => ?_, List.pairwise_singleton _ _⟩, few := ?_ }
  · obtain rfl := List.mem_singleton.1 hv
    have p := F.place.slab.2.1; have q := F.place.labels.2.1
    exact ⟨⟨le_rfl, p⟩, le_rfl, q⟩
  · have := H.sizes.2.1
    show 2 * r.G.N.g * 1 ≤ r.G.N.S
    omega

theorem div_own (H : Room W E h r) (u D : ℕ) : ((divG r.G).I.own W u D).length ≤ (r.G.I.own W u D).length :=
  (seen_turn (ps := []) H.ok H.box u D).trans_le (seen_le _ _ _ _ _)

theorem div_len (G : Given) : (divG G).Z.length ≤ G.Z.length := by
  show ((lowG G (divBox G)).Z.map _).reverse.length ≤ _
  rw [List.length_reverse, List.length_map]; exact List.length_filter_le _ _

theorem div_sits (H : Room W E h r) : Sits W E (InUnit h) r (divG r.G) := by
  refine ⟨H.ok, div_fits H, fun k hk => ⟨?_, ?_⟩⟩
  · obtain ⟨d1, d2, d3⟩ := H.ok.right.dates' hk
    show ((divG r.G).I.own W r.G.I.D₀ (r.date k)).length ≤ lifetime W.n r.G.N.S r.G.x
    exact ((div_own H _ _).trans (own_mono W _ (d1.trans d2) d3)).trans H.unit.1
  · show Cap r.G.N.g r.G.N.S h (((divG r.G).Z.length + r.G.N.g - 1) / r.G.N.g + lifetime W.n r.G.N.S r.G.x)
    have := div_len r.G
    exact cap_mono H.unit.2 (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _)

/-- The leg is the divider profile. -/
theorem div_leg (H : Room W E h r) (D : ℕ) {x : ℤ} (h1 : r.G.I.d ≤ x) (h2 : x ≤ r.G.mid) :
    legsAt W (divG r.G).I (divG r.G).src (divG r.G).i₀ D 0 (W.n - x) = dividerAt W r.G.I r.G.mid D x := by
  have e := turn_divider' (D := D) H.ok.truth H.ok.right.place H.mid x h1 h2
  rw [e]
  have sd := H.ok.right.seed
  have p : (divG r.G).I = (⟨r.G.I.g, r.G.I.a, r.G.I.b, r.G.I.d, r.G.mid, r.G.I.D₀⟩ : Place).turn W := fst_place (t := divBox r.G) (ps := []) H.ok
  have s : (divG r.G).src = [(((⟨r.G.I.g, r.G.I.a, r.G.I.b, r.G.I.d, r.G.mid, r.G.I.D₀⟩ : Place).turn W).a, ((⟨r.G.I.g, r.G.I.a, r.G.I.b, r.G.I.d, r.G.mid, r.G.I.D₀⟩ : Place).turn W).d)] := by
    unfold divG Place.turn; rw [sd]; rfl
  rw [p, s]; rfl

theorem div_shape (H : Room W E h r) : legShape (divG r.G).I (divG r.G).src (divG r.G).i₀ = full 0 0 (W.n - r.G.mid) (W.n - r.G.I.d) := by
  have sd := H.ok.right.seed
  unfold legShape divG fstG divBox; rw [sd]; rfl

section
variable (H : Room W E h r) (hD : LegClaims E ω K h Dv) (h1 : 1 ≤ ω) (hK : 1 ≤ K) (hk : k ≤ r.cs.length)
include H hD h1 hK hk

open Classical in
theorem div_side : (chairAt Dv W r (divG r.G) k).side.Good (full 0 0 (W.n - r.G.mid) (W.n - r.G.I.d)) (legsAt W (divG r.G).I (divG r.G).src (divG r.G).i₀ (r.saved k)) (legsAt W (divG r.G).I (divG r.G).src (divG r.G).i₀ (r.date k))
    ((divG r.G).I.own W (r.saved k) (r.date k)).length ω (if r.fin k then ω else K) ((if r.fin k then ω else K * r.G.N.g) * ((divG r.G).I.own W (r.saved k) (r.date k)).length)
      ((if r.fin k then ω else K * K * r.G.N.g ^ 2) * ((divG r.G).I.own W (r.saved k) (r.date k)).length) (r.fin k) := by
  have g := chair_good hD (fun u u' e => legs_flat e _ _) h1 hK (div_sits H) hk
  rw [← div_shape H]; exact g

/-- **The divider profile at the last save.** -/
theorem div_read {x : ℤ} (x1 : r.G.I.d ≤ x) (x2 : x ≤ r.G.mid) :
    (dividerRead W.n (chairAt Dv W r (divG r.G) k).side.old x).val = dividerAt W r.G.I r.G.mid (r.saved k) x ∧ (dividerRead W.n (chairAt Dv W r (divG r.G) k).side.old x).cost ≤ ω := by
  classical
  have g := (div_side H hD h1 hK hk).old 0 (W.n - x) (Curve.feas_full.2 (by omega))
  exact ⟨g.1.trans (div_leg H _ x1 x2), g.2⟩

/-- **The helper of its change.** -/
theorem div_diff (f : ¬ r.fin k) : (chairAt Dv W r (divG r.G) k).side.diff.Good (full 0 0 (W.n - r.G.mid) (W.n - r.G.I.d))
    (fun _ z => dividerAt W r.G.I r.G.mid (r.date k) (W.n - z) - dividerAt W r.G.I r.G.mid (r.saved k) (W.n - z)) K (K * r.G.N.g * (r.G.I.own W (r.saved k) (r.date k)).length) (K * K * r.G.N.g ^ 2 * (r.G.I.own W (r.saved k) (r.date k)).length) := by
  classical
  have g := (div_side H hD h1 hK hk).diff
  simp only [f, ite_false] at g
  refine Curve.Little.good_mono g (fun p z q => ?_) le_rfl (Nat.mul_le_mul_left _ (div_own H _ _)) (Nat.mul_le_mul_left _ (div_own H _ _))
  have q := Curve.feas_full.1 q
  obtain rfl : p = 0 := by omega
  have e := fun D => div_leg H D (x := W.n - z) (by omega) (by omega)
  have z' : (W.n : ℤ) - (W.n - z) = z := by ring
  simp only [z'] at e
  beta_reduce
  rw [e, e]
end

end RangeLIS.Short.LowT
