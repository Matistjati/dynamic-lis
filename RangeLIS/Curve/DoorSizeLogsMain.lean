import RangeLIS.Curve.DoorSizeLogsAll

/-!
# The size of the stored numbers, part 8: the logs, all fields

**Paper:** `sec:formal`, "The size of the numbers".

`logs_sized`; the table of the fields is in `DoorSizeLogsAll.lean`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Logs

variable {n N S Qs K m : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {vs : List (ℕ × Ev)} {mk : ℕ → List Gen} {st : LogSt}

/-- The number of generations until now. -/
theorem gens_few (L : Live n N fx Q v) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : 1 ≤ Qs) (hq : Qs = S / (256 * fx.b ^ 6)) (hv : ∀ s < N, vs[s]? = some (v s)) (hm : m ≤ N) (nm : Comp.Named S K mk (logTool.plans fx (Q 0) vs mk) m) :
    (upTo mk m).length ≤ (m + 1) * (2 * n + 1) := by
  have one : ∀ s ∈ List.range (m + 1), (mk s).length ≤ 2 * n + 1 := fun s hs => by
    have hs : s ≤ m := by have := List.mem_range.1 hs; omega
    have nm' : Comp.Named S K mk (logTool.plans fx (Q 0) vs mk) s := by
      induction m, hs using Nat.le_induction with
      | base => exact nm
      | succ m h ih => exact ih (by omega) (named_mono nm (Nat.le_succ m)) (by simp; omega)
    obtain ⟨I, _, _⟩ := play L hS hQ hq hv s (hs.trans hm) nm'
    have b := born_of nm' le_rfl
    have nd : (mk s).Nodup := by
      refine List.nodup_iff_injective_get.2 fun i j e => Fin.ext ?_
      have a := (b.each i (by rw [b.len]; exact i.2) i.2).2.2
      have a' := (b.each j (by rw [b.len]; exact j.2) j.2).2.2
      simp only [List.get_eq_getElem] at e
      rw [e, a'] at a; omega
    have sub : mk s ⊆ LogSt.V (logTool.at fx (Q 0) vs mk s) s := fun g hg => ((play_new L hS hQ hq hv (hs.trans hm) nm' g).2 hg).1
    have l := (nd.subperm sub).length_le
    unfold LogSt.V at l
    rw [List.length_map] at l
    have f := dyad_len (I.fits s le_rfl).1
    have := L.labels.2.1
    omega
  unfold upTo
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 * n + 1) fun x hx => ?_).trans (by simp)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  exact one s hs

/-- **All numbers of the logs.** -/
theorem logs_sized (L : Live n N fx Q v) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : 1 ≤ Qs) (hq : Qs = S / (256 * fx.b ^ 6)) (hv : ∀ s < N, vs[s]? = some (v s)) (hm : m ≤ N) (nm : Comp.Named S K mk (logTool.plans fx (Q 0) vs mk) m)
    {X : ℤ} (hX : (n : ℤ) + m + 2 ≤ X) (hf : Sized X (fixN fx)) (hd : ∀ s < m, ((v s).1 : ℤ) ≤ X) : Sized (100 * X ^ 4) (logN (logTool.at fx (Q 0) vs mk m)) := by
  obtain ⟨I, z, gen⟩ := play L hS hQ hq hv m hm nm
  have few := gens_few L hS hQ hq hv hm nm
  have X2 : 2 ≤ X := by omega
  have p2 : X * 2 ≤ X ^ 2 := by nlinarith
  have p4 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ (by omega) (by omega)
  have p5 : X * 16 ≤ 2 * X ^ 4 := by nlinarith [pow_le_pow_right₀ (show (1 : ℤ) ≤ X by omega) (show 2 ≤ 3 by omega), mul_le_mul_of_nonneg_left X2 (show 0 ≤ X ^ 3 by positivity), mul_le_mul_of_nonneg_left X2 (show 0 ≤ X ^ 2 by positivity)]
  have up : ∀ {l : List ℤ}, Sized X l → Sized (100 * X ^ 4) l := fun h => h.mono (by omega)
  have hS' : (S : ℤ) ≤ X := by
    have := hf (fx.N.S : ℤ) (by obtain ⟨⟨S, F, V, G, L, D, hi, lo, save, q⟩, sd, b, ⟨g, a, b', d, e, D₀⟩⟩ := fx; simp [fixN])
    rw [abs_of_nonneg (by positivity), hS.2] at this; exact this
  have hI : (|fx.I.a| ≤ X ∧ |fx.I.b| ≤ X) ∧ fx.I.e ≤ X := by
    obtain ⟨⟨S, F, V, G, L, D, hi, lo, save, q⟩, sd, b, ⟨g, a, b', d, e, D₀⟩⟩ := fx
    exact ⟨⟨hf a (by simp [fixN]), hf b' (by simp [fixN])⟩, (le_abs_self _).trans (hf e (by simp [fixN]))⟩
  have ex := extra_at L hS hQ hq hv hI m hm nm
  have lb := L.labels
  have hdl : |fx.I.d| ≤ X := by rw [abs_of_nonneg lb.1.1]; omega
  have hel : |fx.I.e| ≤ X := by rw [abs_of_nonneg (by omega)]; exact hI.2
  -- the numbers of generations and of terms
  have G2 : ((upTo mk m).length : ℤ) ≤ 2 * X ^ 2 := by
    have : ((upTo mk m).length : ℤ) ≤ (m + 1) * (2 * n + 1) := by exact_mod_cast few
    nlinarith [mul_le_mul (show (m : ℤ) + 1 ≤ X by omega) (show 2 * (n : ℤ) + 1 ≤ 2 * X by omega) (by positivity) (by omega)]
  have nat : ∀ {k : ℕ} {B : ℤ}, (k : ℤ) ≤ B → |(k : ℤ)| ≤ B := fun h => by rwa [abs_of_nonneg (by positivity)]
  generalize hst : logTool.at fx (Q 0) vs mk m = st at *
  -- one generation of the list
  have mem : ∀ (i : ℕ) r, st.gens[i]? = some r → i < (upTo mk m).length ∧ r.g ∈ upTo mk m := fun i r e => by
    have hi := (Array.getElem?_eq_some_iff.1 e).1
    rw [z] at hi
    refine ⟨hi, ?_⟩
    have := gen i hi
    unfold genOf at this
    rw [e] at this
    dsimp only at this
    rw [this]; exact List.getElem_mem hi
  have tl : ∀ g ∈ upTo mk m, g.terms.length ≤ (n + 1) ^ 2 := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have e : st.gens[i]? = some (st.gens[i]'(by rw [z]; exact hi)) := Array.getElem?_eq_getElem _
    have l := (I.logs i _ e).1
    have q := gen i hi
    unfold genOf at q; rw [e] at q; dsimp only at q
    rw [← q]
    exact terms_few l.dom l.cut (by have := lb.2.1; push_cast; omega)
  have n1 : ((n : ℤ) + 1) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) (by omega) 2
  have T4 : (((upTo mk m).flatMap Gen.terms).length : ℤ) ≤ 2 * X ^ 4 := by
    have a : ((upTo mk m).flatMap Gen.terms).length ≤ (upTo mk m).length * (n + 1) ^ 2 := by
      rw [List.length_flatMap]
      refine (List.sum_le_length_nsmul _ ((n + 1) ^ 2) fun x hx => ?_).trans (by simp)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact tl g hg
    have a' : (((upTo mk m).flatMap Gen.terms).length : ℤ) ≤ (upTo mk m).length * ((n : ℤ) + 1) ^ 2 := by exact_mod_cast a
    calc _ ≤ _ := a'
      _ ≤ (2 * X ^ 2) * X ^ 2 := mul_le_mul G2 n1 (by positivity) (by positivity)
      _ = 2 * X ^ 4 := by ring
  have names : ∀ g ∈ upTo mk m, ∀ C ∈ g.terms, (C.name : ℤ) ≤ 2 * X ^ 4 := fun g hg C hC => by
    have h : C.name ∈ ((upTo mk m).flatMap Gen.terms).map Term.name := List.mem_map_of_mem (List.mem_flatMap.2 ⟨g, hg, hC⟩)
    rw [show ((upTo mk m).flatMap Gen.terms).map Term.name = _ from nm.terms] at h
    have := List.mem_range.1 h
    change C.name < ((upTo mk m).flatMap Gen.terms).length at this
    omega
  have card : ((recOf Q v m).card : ℤ) ≤ X := by
    have a : (recOf Q v m).card ≤ (Q 0).length + m := (Finset.card_union_le _ _).trans (Nat.add_le_add ((List.toFinset_card_le _).trans (by simp)) ((List.toFinset_card_le _).trans (by simp)))
    have := (L.pts 0 (Nat.zero_le _)).2
    omega
  -- the parts of one log
  have each : ∀ r ∈ st.gens.toList, Sized (100 * X ^ 4) (genLogN r) := fun r hr => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
    have e : st.gens[i]? = some r := by rw [← Array.getElem?_toList, List.getElem?_eq_getElem hi, e]
    obtain ⟨hi, hg⟩ := mem i r e
    obtain ⟨l, life⟩ := I.logs i r e
    obtain ⟨x1, x2⟩ := ex.logs i r e
    have tb := term_in l.dom l.cut
    have terms : Sized (100 * X ^ 4) (r.g.terms.flatMap termN) := sized_flat.2 fun C hC =>
      sized_cons.2 ⟨nat ((names _ hg C hC).trans (by omega)), up ((tb C hC).sized lb.1.1 hI.2)⟩
    have tln : (r.g.terms.length : ℤ) ≤ X ^ 2 := by have : (r.g.terms.length : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by exact_mod_cast tl _ hg
                                                    omega
    have db := dom_in l.dom
    have rect : ∀ s ≤ N, (∀ q ∈ (triangleT (ptsOf r.g.dom (Q s)) fx.I.b r.g.dom.r₁ r.g.dom.c₂).val.2, RectIn r.g.dom.r₁ r.g.dom.c₂ X q) ∧ ((triangleT (ptsOf r.g.dom (Q s)) fx.I.b r.g.dom.r₁ r.g.dom.c₂).val.2.length : ℤ) ≤ 2 * X := fun s hs => by
      have len : (ptsOf r.g.dom (Q s)).length ≤ n := (List.length_filter_le _ _).trans (L.pts s hs).2
      have o : r.g.dom.r₁ ≤ r.g.dom.c₂ := by have := l.dom.1; unfold Box.Proper at this; omega
      refine ⟨fun q hq => ?_, ?_⟩
      · obtain ⟨a, b, c⟩ := triangle_in (L.span hs r.g.dom) L.slab.1 o q hq
        exact ⟨a, b, c.trans (by omega)⟩
      · have := (triangleGood.2 n _ _ _ _ _ (L.span hs r.g.dom) L.slab.1 o (by unfold BoxIn at db; have := lb.2.1; omega) len).2.2.1
        omega
    have bir : r.g.birth ≤ N := l.birth.trans hm
    have base : Sized (100 * X ^ 4) (r.base.flatMap rectN) := by
      rw [l.base]
      refine sized_flat.2 fun q hq => ?_
      have a := (rect _ bir).1 q hq
      refine sized_cons.2 ⟨a.has.trans (by omega), up (BoxIn.sized (d := fx.I.d) (e := fx.I.e) ?_ lb.1.1 hI.2)⟩
      have := a.row; have := a.col
      unfold BoxIn at db ⊢; omega
    have quota : (r.quota : ℤ) ≤ X := by
      rw [l.quota]
      split_ifs
      · have : Qs ≤ S := by rw [hq]; exact Nat.div_le_self _ _
        omega
      · have a : held (recOf Q v r.g.birth) r.g.dom / S ≤ (recOf Q v r.g.birth).card := (Nat.div_le_self _ _).trans (Finset.card_filter_le _ _)
        have b : (recOf Q v r.g.birth).card ≤ (Q 0).length + r.g.birth := (Finset.card_union_le _ _).trans (Nat.add_le_add ((List.toFinset_card_le _).trans (by simp)) ((List.toFinset_card_le _).trans (by simp)))
        have := (L.pts 0 (Nat.zero_le _)).2
        have := l.birth
        omega
    have ends : (∀ w ∈ r.stop, w ≤ m) ∧ ∀ A ∈ r.index, Sized (100 * X ^ 4) (indexN A) := by
      rcases life with ⟨A, _⟩ | ⟨w, D, _⟩
      · rw [A.stop, A.index]; exact ⟨by simp, by simp⟩
      · rw [D.stop, D.index]
        refine ⟨fun w' h => by cases h; exact D.dates.2, fun A h => ?_⟩
        cases h
        obtain ⟨a1, a2⟩ := rect w (D.dates.2.trans hm)
        obtain ⟨b1, b2⟩ := rect _ bir
        rw [l.base]
        have b := db
        unfold BoxIn at b
        have k : ∀ x : ℤ, fx.I.d ≤ x → x ≤ fx.I.e → |x| ≤ X := fun x a b => by rw [abs_of_nonneg (by omega)]; omega
        refine (change_in (k _ b.1.1.1 b.1.1.2) (k _ b.2.2.1 b.2.2.2) (fun q hq => (a1 q hq).has) fun q hq => (b1 q hq).has).mono ?_
        nlinarith [mul_le_mul_of_nonneg_right (add_le_add a2 b2) (show 0 ≤ 4 * X + 8 by omega)]
    obtain ⟨g, quota', seen, shelf, base', terms', hits, exits, stop, index⟩ := r
    obtain ⟨name, dom, birth, tms⟩ := g
    have t1 := l.tabs
    dsimp only at t1 terms base quota ends x1 x2 db tln
    have nam : (name : ℤ) ≤ 2 * X ^ 2 := by have := l.name; dsimp only at this; omega
    have bi : birth ≤ m := l.birth
    refine sized_append.2 ⟨sized_cons.2 ⟨nat (by omega), sized_cons.2 ⟨nat (by omega), sized_append.2 ⟨up (db.sized lb.1.1 hI.2), terms⟩⟩⟩, sized_append.2 ⟨sized_cons.2 ⟨nat (by omega), sized_cons.2 ⟨nat (by omega), sized_nil⟩⟩, sized_append.2 ⟨x1.sized.mono (by omega),
      sized_append.2 ⟨base, sized_append.2 ⟨by rw [t1.1]; simpa using terms, sized_append.2 ⟨?_, sized_append.2 ⟨?_, sized_append.2 ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩
    · rw [t1.2.1]; exact stab_in _ _ _ _ _ (by push_cast; omega) sized_nil
    · rw [t1.2.2]; exact stab_in _ _ _ _ _ (by push_cast; omega) sized_nil
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      have := ends.1 w (Option.mem_toList.1 hw)
      exact nat (by omega)
    · exact sized_flat.2 fun A hA => ends.2 A (Option.mem_toList.1 hA)
  have tree : ∀ T ∈ st.trees.toList, Sized (100 * X ^ 4) (dyadN T) := fun T hT => by
    obtain ⟨s, hs, e⟩ := List.getElem_of_mem hT
    have hs' : s ≤ m := by have := I.trees; rw [Array.length_toList] at hs; omega
    have eT : st.tree s = T := by
      unfold LogSt.tree
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hs, e]; rfl
    intro x hx
    obtain ⟨i, hi, rfl⟩ := dyad_mem T x hx
    have := (I.fits s hs').2.2 i (by rw [eT]; exact hi)
    exact nat (by omega)
  have hQs : Qs ≤ S := by rw [hq]; exact Nat.div_le_self _ _
  have hy : ∀ s ≤ m, |yOf fx.I.d v s| ≤ X := fun s hs => by
    unfold yOf
    split_ifs
    · exact hdl
    · have := (L.turn (s - 1) (by omega)).2.2
      rw [abs_of_nonneg (by omega)]; omega
  obtain ⟨fx', Qs', ys, dates, trees, recs, gens, wait⟩ := st
  obtain ⟨rfl, rfl, rfl⟩ := I.fix
  have iy := I.ys
  have idt := I.dates
  dsimp only at iy idt each tree ⊢
  refine sized_append.2 ⟨up hf, sized_cons.2 ⟨nat ?_, sized_append.2 ⟨?_, sized_append.2 ⟨?_, sized_append.2 ⟨sized_flat.2 tree, sized_append.2 ⟨(tally_in card I.recs ex.recs).mono (by omega), sized_append.2 ⟨sized_flat.2 each, sized_nil⟩⟩⟩⟩⟩⟩⟩
  · exact (Int.ofNat_le.2 hQs).trans (hS'.trans (by omega))
  · rw [iy]
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have hs := List.mem_range.1 hs
    exact (hy s (by omega)).trans (by omega)
  · rw [idt]
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have := hd s (List.mem_range.1 hs)
    exact nat (by omega)

end RangeLIS.Curve.Size
