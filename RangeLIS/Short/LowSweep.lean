import RangeLIS.Short.LowCtx

/-!
# Short proof, low calculations, 7: the sweep at a save

**Paper:** `lem:sweep`; `sec:low-calculation`, line 7 of *Save*: "*Sweep* its low calculation, with the *new* terms, and *Finish* it".

* `sweep_now`: after any commands of the parts, the sweep gives the desk, the scores and the rectangles at the date of the last save of the parts;
* **`view_sum`**: `ψ ≤ K (t + (m + N) / S)` terms and pivots in all groups.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (full)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {Dv : SMaker} {K h k m b a₀ a a' : ℕ} {kit : LowKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop}

/-- The groups after `m` commands for the parts, as an array. -/
noncomputable abbrev seatsAt (A : GMaker) (W : Truth) (r : Life) (m : ℕ) : List (Seat A) := fan A W (early r) (lowCut W r).1 false m
noncomputable abbrev rawAt (A : GMaker) (W : Truth) (r : Life) (m : ℕ) : ℕ → GView := raw A W (early r) (lowCut W r).1 false m
abbrev fullAt (A : GMaker) (W : Truth) (r : Life) (m : ℕ) : ℕ → ℕ → Prop := full_ A W (early r) (lowCut W r).1 false m
abbrev divAt (Dv : SMaker) (W : Truth) (r : Life) (m : ℕ) : Chair Dv := chairAt Dv W (early r) (divG r.G) m
def lowS (r : Life) : Shape := full r.G.I.d (r.G.mid - 1) r.G.mid r.G.I.e

/-- The sweep with the parts after `m` commands. -/
noncomputable def sweepAt (kit : LowKit) (A : GMaker) (Dv : SMaker) (W : Truth) (r : Life) (m : ℕ) : Steps kit.St :=
  kit.sweep W.n (lowCut W r).1 r.G.I r.G.mid (dividerRead W.n (divAt Dv W r m).side.old) (viewAt (seatsAt A W r m).toArray)

theorem early_date (R : r.Right W) (hm : m ≤ (early r).cs.length) : r.G.I.D₀ ≤ (early r).saved m ∧ (early r).saved m ≤ (early r).date m ∧ (early r).date m ≤ r.now := by
  obtain ⟨d1, d2, d3⟩ := (early_right R).dates' hm
  exact ⟨d1, d2, d3.trans (Clock.date_now R le_rfl).2⟩

section
variable (Y : LowCtx kit Inv b a₀ a a' W r E A Dv K h) (hm : m ≤ (early r).cs.length)
include Y hm

theorem divider_now {x : ℤ} (x1 : r.G.I.d ≤ x) (x2 : x ≤ r.G.mid) :
    (dividerRead W.n (divAt Dv W r m).side.old x).val = dividerAt W r.G.I r.G.mid ((early r).saved m) x ∧ (dividerRead W.n (divAt Dv W r m).side.old x).cost ≤ L W.n ^ a :=
  div_read (r := early r) (early_room Y.room) Y.legs Y.X.w1 Y.X.K1 hm x1 x2

theorem sweep_now : let x := sweepAt kit A Dv W r m; let u := (early r).saved m
    Inv (lowQ W r) W u (rawAt A W r m) (fullAt A W r m) x.val ∧ (kit.read x.val).Reads (lowS r) (transAt W r.G.I u) (L W.n ^ a₀) ∧ Told r.G.I.d r.G.mid r.G.I.e (lowV W r) (kit.rects x.val) (transAt W r.G.I u) ∧
      x.cost ≤ L W.n ^ a' * (viewSum (lowQ W r) (viewAt (seatsAt A W r m).toArray) + (1 + (lowCut W r).1.t) * (1 + lowV W r)) := by
  intro x u
  obtain ⟨d1, d2, d3⟩ := early_date Y.room.ok.right hm
  obtain ⟨s1, s2, s3, s4⟩ := Y.laws.sweep W r.G.I (lowCut W r).1 r.G.mid u (lowV W r) (dividerRead W.n (divAt Dv W r m).side.old) (viewAt (seatsAt A W r m).toArray) Y.hW Y.big Y.few (calc_until Y.ok d1 (d2.trans d3)) Y.room.mid.1 Y.room.mid.2 Y.all d1
    (Y.X.view_reads (Q := lowQ W r) rfl rfl hm) (fun x x1 x2 => divider_now Y hm x1 x2) (Y.low u d1 (d2.trans d3))
  refine ⟨?_, s2, s3, s4⟩
  refine Y.laws.weak _ _ _ _ _ _ _ _ s1 (Here.view_unfollow (Q := lowQ W r) rfl (T := fullAt A W r m) fun f _ _ j _ τ q => ⟨τ, q, stays_refl τ⟩) fun f j ⟨h1, h2, h3⟩ => ?_
  exact (Here.view_names h1 h2 j).2 h3

/-- **Few terms and pivots.** -/
theorem view_sum : viewSum (lowQ W r) (viewAt (seatsAt A W r m).toArray) ≤ K * ((lowCut W r).1.t + (r.G.Z.length + (early r).events m) / r.G.N.S) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C, C = (lowCut W r).1 := ⟨_, rfl⟩
  have X := Y.X
  have R := X.R.right
  rw [← hC] at X ⊢
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℕ, z = fun f => ((C.slab r.G.I (f + 1)).pop W r.G.I.D₀).card + ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ ((early r).date m)).length := ⟨_, rfl⟩
  have one : ∀ f ∈ Finset.range C.t, ((viewAt (seatsAt A W r m).toArray (f + 1)).all.val.map fun j => ((((viewAt (seatsAt A W r m).toArray (f + 1)).term j).val.map TermView.count).getD 0)).sum ≤ K * (1 + z f / r.G.N.S) := fun f hf => by
    have hf := Finset.mem_range.1 hf
    have g := X.view_good hm (Nat.succ_pos f) hf
    rw [show viewAt (fan A W (early r) C false m).toArray f.succ = (fan1 A W (early r) C false m f).view from fan_view (Nat.succ_pos f) hf] at g
    have I := X.I f hf
    obtain ⟨Lf, cp⟩ := I.life hm
    have sz := X.A.size W _ Lf cp _ le_rfl
    have N : (partLife W (early r) (partG W (early r) C false f) m).G.N = r.G.N := I.fits.nums
    have vw : viewAt (seatsAt A W r m).toArray (f + 1) = (fan1 A W (early r) C false m f).view := by unfold seatsAt; rw [← hC]; exact fan_view (Nat.succ_pos f) hf
    have sq : (fan1 A W (early r) C false m f).s = (partLife W (early r) (partG W (early r) C false f) m).gplay A (partCs W (early r) (partG W (early r) C false f) m).length := seatAt_play.2
    have g' : ∀ j τ, ((fan1 A W (early r) C false m f).view.term j).val = some τ → τ.count ≤ τ.size := fun j τ q => (((g.term j).2.2 τ q).size).1
    rw [vw]
    have al : (fan1 A W (early r) C false m f).view.all = (A.view (fan1 A W (early r) C false m f).s).all := by unfold Seat.view; split_ifs <;> rfl
    rw [al]
    refine (List.sum_le_sum (g := fun j => (((A.view (fan1 A W (early r) C false m f).s).term j).val.map TermView.size).getD 0) fun j _ => ?_).trans ?_
    · cases q : ((fan1 A W (early r) C false m f).view.term j).val with
      | none => exact Nat.zero_le _
      | some τ =>
        obtain ⟨τ₀, q1, q2⟩ := seat_term q
        rw [q1]
        have := g' j τ q
        show τ.count ≤ τ₀.size
        rcases q2 with rfl | rfl <;> exact this
    · rw [sq]
      refine sz.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
      rw [N]
      refine Nat.div_le_div_right ?_
      rw [hz]
      refine Nat.add_le_add (le_of_eq ?_) ?_
      · show (partG W (early r) C false f).Z.length = _
        rw [partG_eq]; exact Clock.pts_len
      · refine (le_of_eq (events_own Lf.right (k := (partLife W (early r) (partG W (early r) C false f) m).cs.length) le_rfl)).trans ?_
        have pl := (part_place (W := W) (r := early r) (C := C) (leg := false) (Nat.succ_pos f)).1
        obtain ⟨d1, d2⟩ := Clock.date_now Lf.right (k := (partLife W (early r) (partG W (early r) C false f) m).cs.length) le_rfl
        have b : (partG W (early r) C false f).I = C.slab r.G.I (f + 1) := pl
        show ((partG W (early r) C false f).I.own W (partG W (early r) C false f).I.D₀ _).length ≤ _
        have d1 : (partG W (early r) C false f).I.D₀ ≤ _ := d1
        rw [b] at d1 ⊢
        exact own_mono W _ d1 d2
  have sh : ∀ φ : ℕ → ℕ, ∑ f ∈ Finset.Icc 1 C.t, φ f = ∑ f ∈ Finset.range C.t, φ (f + 1) := fun φ => by
    rw [Finset.sum_bij (fun f _ => f - 1) (t := Finset.range C.t) (g := fun f => φ (f + 1))]
    · intro f hf; have := Finset.mem_Icc.1 hf; exact Finset.mem_range.2 (by omega)
    · intro f hf f' hf' e; have := Finset.mem_Icc.1 hf; have := Finset.mem_Icc.1 hf'; omega
    · intro f hf; have := Finset.mem_range.1 hf; exact ⟨f + 1, Finset.mem_Icc.2 (by omega), by omega⟩
    · intro f hf; have := Finset.mem_Icc.1 hf; rw [Nat.sub_add_cancel this.1]
  have total : ∑ f ∈ Finset.range C.t, z f ≤ r.G.Z.length + (early r).events m := by
    rw [hz, Finset.sum_add_distrib]
    refine Nat.add_le_add ((pop_sum (r := early r) X.H.cuts _).trans (le_of_eq ?_)) ((own_sum (r := early r) X.H.cuts _).trans (le_of_eq (events_own R hm).symm))
    rw [Y.room.ok.right.list]; exact Clock.pts_len.symm
  have eC : (lowQ W r).t = C.t := by rw [hC]; rfl
  unfold viewSum
  rw [eC]
  refine (sh _).trans_le ((Finset.sum_le_sum one).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left ((div_sum _ _ _).trans (Nat.div_le_div_right total)) _)
end

end RangeLIS.Short.LowT
