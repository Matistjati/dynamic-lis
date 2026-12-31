import RangeLIS.Curve.DoorSizeLogsMain
import RangeLIS.Curve.DoorSizeDates

/-!
# The size of the stored numbers, part 10: the state of a group

**Paper:** `sec:formal`, "The size of the numbers".

`groupN` is the list of the numbers of `GroupSt`, by the pattern of its constructor; **names that begin with `_` are the parts without a condition**: the cells of the terms, the small triangle and the searches of a generation, and the contents of an opening.
**`group_sized`**: after every command of a legal script, all others are at most `101 X⁴`.  The tools are arbitrary, but the logs are `logTool`.

| field | from |
|---|---|
| `fx`, `logs` | `logs_sized` |
| `clock` | `Track.clock` |
| `Base`: `g`, `P`, `D`, `o`, `m` | `Track.all`, `Track.src`, `Inv.ok`, `Flat` |
| `fam`, `opens` (dates) | `play_dates` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Logs RangeLIS.Curve.Little

variable {W : Truth} {I : Ind.Place} {N : Ind.Num} {B K K₂ m now : ℕ} {Z : List Point} {mk : ℕ → List Gen} {X : ℤ}

/-- **The logs of a place.** -/
theorem logs_world (hW : W.Ok B) (hI : I.Ok W) (h0 : I.D₀ ≤ now) (hZ : (∀ c, c ∈ Z ↔ c ∈ I.pop W I.D₀) ∧ Z.Pairwise fun c c' => c.1 < c'.1) (hS : 256 * bits W.n ^ 6 ≤ N.S) (hm : m ≤ I.loc W now)
    (nm : Comp.Named N.S K mk (logTool.plans ⟨N, W.seed, bits W.n, I⟩ Z (I.dated W I.D₀ now) mk) m) (hX : (12 * W.n : ℤ) + m + 2 ≤ X) (hn : (now : ℤ) ≤ X) (hf : Sized X (fixN ⟨N, W.seed, bits W.n, I⟩)) :
    Sized (100 * X ^ 4) (logN (logTool.at ⟨N, W.seed, bits W.n, I⟩ Z (I.dated W I.D₀ now) mk m)) ∧ (∀ g ∈ upTo mk m, Sized (100 * X ^ 4) (genN g)) := by
  obtain rfl : Z = qW W I 0 := Logs.sorted_ext hZ.2 (listOf_sorted hW I _) fun c => by rw [hZ.1]; unfold qW; rw [mem_listOf, Ind.Place.date_birth, mem_pop]
  have M0 : 0 < 256 * bits W.n ^ 6 := by have : 0 < bits W.n := by have := seven_le_bits W.n; omega
                                         positivity
  have L := live_of hW hI h0 N
  have hQ := (Nat.one_le_div_iff M0).2 hS
  have hv : ∀ s < I.loc W now, (I.dated W I.D₀ now)[s]? = some (vW W I now s) := fun s hs => (step_at hW h0 hs).1
  have S1 : 1 ≤ N.S := by omega
  have k := logs_sized (S := N.S) L ⟨S1, rfl⟩ hQ rfl hv hm nm (X := X) (by push_cast; exact hX) hf fun s hs => by
    have a := (step_at hW h0 (show s < I.loc W now by omega)).2.1
    have b := (Ind.Place.date_spec (I := I) (W := W) h0 (show s + 1 ≤ I.loc W now by omega)).2.1
    rw [a]; omega
  refine ⟨k, fun g hg => ?_⟩
  obtain ⟨J, z, d⟩ := play (S := N.S) L ⟨S1, rfl⟩ hQ rfl hv m hm nm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have q := d i hi
  generalize logTool.at ⟨N, W.seed, bits W.n, I⟩ (qW W I 0) (I.dated W I.D₀ now) mk m = st at *
  have e : st.gens[i]? = some (st.gens[i]'(by rw [z]; exact hi)) := Array.getElem?_eq_getElem _
  unfold genOf at q; rw [e] at q; dsimp only at q
  rw [← q]
  have hr : st.gens[i]'(by rw [z]; exact hi) ∈ st.gens.toList := Array.mem_toList_iff.2 (Array.getElem_mem _)
  generalize st.gens[i]'(by rw [z]; exact hi) = r at *
  have c := (sized_append.1 k).2
  have c := (sized_append.1 (sized_append.1 (sized_append.1 (sized_append.1 (sized_append.1 (sized_cons.1 c).2).2).2).2).2).1
  exact (sized_append.1 (sized_flat.1 c r hr)).1

/-! ### The state -/

open RangeLIS.Curve.Ind.Comp

def baseN : Base → List ℤ
  | ⟨g, P, D, o, m⟩ => genN g ++ (planN P ++ [(D : ℤ), (o : ℤ), (m : ℤ)])

def genRecN {T : Tools} : GenRec T → List ℤ
  | ⟨b, _tri, _names⟩ => baseN b

variable {T₀ : Tools} {A A' : Maker}

/-- The tools with these logs. -/
abbrev withLogs (T₀ : Tools) : Tools := { T₀ with log := logTool }

def groupN : GroupSt (withLogs T₀) A A' → List ℤ
  | ⟨fx, clock, logs, gens, _cells, fam, opens⟩ => fixN fx ++ ((clock : ℤ) :: (logN logs ++ (gens.toList.flatMap genRecN ++ (fam.toList.map (fun f => (f.2 : ℤ)) ++ opens.toList.map fun o => (o.1 : ℤ)))))

/-- The state at the clock reading `m`, without the dates of the openings. -/
theorem track_sized (hW : W.Ok B) (hI : I.Ok W) (h0 : I.D₀ ≤ now) (hZ : (∀ c, c ∈ Z ↔ c ∈ I.pop W I.D₀) ∧ Z.Pairwise fun c c' => c.1 < c'.1) (hS : 256 * bits W.n ^ 6 ≤ N.S) (hm : m ≤ I.loc W now)
    {s : GroupSt (withLogs T₀) A A'} {H : ℕ → Option (Comp.Entry (withLogs T₀))} (t : Comp.Track (withLogs T₀) W I N now Z mk K m s H) (hd : DatesIn now s)
    (hX : (12 * W.n : ℤ) + m + 2 ≤ X) (hn : (now : ℤ) ≤ X) (hf : Sized X (fixN ⟨N, W.seed, bits W.n, I⟩)) : Sized (101 * X ^ 4) (groupN s) := by
  obtain ⟨k, gs⟩ := logs_world hW hI h0 hZ hS hm t.named hX hn hf
  have X2 : 2 ≤ X := by omega
  have X4 : X ≤ X ^ 4 := le_self_pow₀ (by omega) (by omega)
  have nat : ∀ {k : ℕ} {B : ℤ}, (k : ℤ) ≤ B → |(k : ℤ)| ≤ B := fun h => by rwa [abs_of_nonneg (by positivity)]
  have gb : ∀ b ∈ bases s, Sized (100 * X ^ 4) (genN b.g) := fun b hb => gs _ (by unfold upTo; rw [← t.all]; exact List.mem_map_of_mem hb)
  -- the number of the cells
  have cells : (s.cells.size : ℤ) ≤ 100 * X ^ 4 + 1 := by
    rcases hc : s.cells.size with _ | c
    · push_cast; omega
    · have F := t.flat
      have : c ∈ ((bases s).flatMap fun b => b.g.terms).map Term.name := by rw [F, hc]; exact List.mem_range.2 (Nat.lt_succ_self c)
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 this
      obtain ⟨b, hb, hC⟩ := List.mem_flatMap.1 hC
      have g := gb b hb
      obtain ⟨⟨name, dom, birth, terms⟩, P, D, o, m'⟩ := b
      obtain ⟨n', d'⟩ := C
      have := (sized_append.1 (sized_cons.1 (sized_cons.1 g).2).2).2
      have := (sized_cons.1 (sized_flat.1 this _ hC)).1
      rw [abs_of_nonneg (by positivity)] at this
      have this : (n' : ℤ) ≤ 100 * X ^ 4 := this
      show ((n' + 1 : ℕ) : ℤ) ≤ _
      push_cast; omega
  have base : ∀ b ∈ bases s, Sized (101 * X ^ 4) (baseN b) := fun b hb => by
    obtain ⟨p, eD, hu⟩ := t.src b hb
    have g := gb b hb
    obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hb
    have e : (bases s)[i]? = some b := by rw [List.getElem?_eq_getElem hi, ei]
    rw [t.inv.base i] at e
    obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨⟨_, dm⟩, _, _, om⟩ := t.inv.ok i E hE
    have hu' : E.b.g.birth ≤ I.loc W now := hu.trans hm
    have dat := (Ind.Place.date_spec (I := I) (W := W) h0 hu').2.1
    have rc : E.b.P.p ≤ 12 * W.n + m := by
      have a : held (I.recs W now E.b.g.birth) E.b.P.dom ≤ (recOf (qW W I) (vW W I now) E.b.g.birth).card := by rw [recs_of h0 hu']; exact Finset.card_filter_le _ _
      have b : (recOf (qW W I) (vW W I now) E.b.g.birth).card ≤ (qW W I 0).length + E.b.g.birth := (Finset.card_union_le _ _).trans (Nat.add_le_add ((List.toFinset_card_le _).trans (by simp)) ((List.toFinset_card_le _).trans (by simp)))
      have c := ((live_of hW hI h0 N).pts 0 (Nat.zero_le _)).2
      rw [p.recs]; omega
    generalize E.b = b at *
    obtain ⟨⟨name, dom, birth, terms⟩, ⟨dom', p', pts⟩, D, o, m'⟩ := b
    dsimp only at dm eD om rc dat p
    subst dm
    have dn := (sized_append.1 (sized_cons.1 (sized_cons.1 g).2).2).1
    have pl := p.list.1
    have sa := hI.slab
    have Xn := hW.pos.2
    refine sized_append.2 ⟨g.mono (by omega), sized_append.2 ⟨sized_cons.2 ⟨nat (by omega), sized_append.2 ⟨dn.mono (by omega), sized_flat.2 fun c hc => ?_⟩⟩, sized_cons.2 ⟨nat (by omega), sized_cons.2 ⟨nat (by omega), sized_cons.2 ⟨nat (by omega), sized_nil⟩⟩⟩⟩⟩
    have q := (mem_pop.1 ((pl c).1 hc)).2
    have q1 : I.a < c.1 ∧ c.1 ≤ I.b := q.1
    obtain ⟨r₁, r₂, c₁, c₂⟩ := dom
    have q2 : r₁ < c.2 ∧ c.2 ≤ c₂ := q.2
    have d1 := (sized_cons.1 dn).1
    have d2 := (sized_cons.1 (sized_cons.1 (sized_cons.1 (sized_cons.1 dn).2).2).2).1
    rw [abs_le] at d1 d2
    exact sized_cons.2 ⟨by rw [abs_le]; omega, sized_cons.2 ⟨by rw [abs_le]; omega, sized_nil⟩⟩
  have fx := t.inv.nums
  have cl := t.clock
  have lg := t.logs
  obtain ⟨fx', clock, logs, gens, cells', fam, opens⟩ := s
  dsimp only at fx cl lg
  subst fx cl lg
  refine sized_append.2 ⟨hf.mono (by omega), sized_cons.2 ⟨nat (by omega), sized_append.2 ⟨k.mono (by omega), sized_append.2 ⟨sized_flat.2 fun r hr => ?_, sized_append.2 ⟨fun x hx => ?_, fun x hx => ?_⟩⟩⟩⟩⟩
  · obtain ⟨b, tri, names⟩ := r
    exact base b (List.mem_map.2 ⟨_, hr, rfl⟩)
  · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hx
    have := hd.1 f (Option.mem_toList.1 hf')
    exact nat (by omega)
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    have := hd.2 o ho
    exact nat (by omega)

/-- **All numbers of the state of a group, without its tools, after every command.** -/
theorem group_sized {r : Script (composeMake (withLogs T₀) B N A A')} {Y : Spec (composeMake (withLogs T₀) B N A A')} {S κ₀ b : ℕ} (hW : W.Ok b) (hr : r.Right Y W S κ₀) (hF : Comp.Fresh (withLogs T₀) A A' W r.I N r.now K)
    (hL : Comp.Logs (withLogs T₀) W r.I N r.now r.Z (mkOf W r) K K₂) (hS : 256 * bits W.n ^ 6 ≤ N.S) (hX : (12 * W.n : ℤ) + r.I.loc W r.now + 2 ≤ X) (hn : (r.now : ℤ) ≤ X)
    (hf : Sized X (fixN ⟨N, W.seed, bits W.n, r.I⟩)) : ∀ k ≤ r.cs.length, Sized (101 * X ^ 4) (groupN (T₀ := T₀) (A := A) (A' := A') (r.play W.seed k)) := fun k hk => by
  obtain ⟨H, t⟩ := track_run hr hF hL k hk
  have hm : clockAt r k ≤ r.I.loc W r.now := by
    rw [← Comp.dated_len hr.span.1, ← hr.events]
    exact ((List.take_sublist k r.cs).filterMap _).length_le
  exact track_sized hW hr.place hr.span.1 hr.list hS hm t (play_dates r W.seed (fun c hc => (hr.inside c hc).2) k) (by omega) hn hf

end RangeLIS.Curve.Size
