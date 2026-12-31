import RangeLIS.Machine.SafeAskPoints

/-!
# Word-size conditions of a query (7): whole profiles

`profGo_safe`: halving the starts of the undecided boxes: sums of two starts (`2 n`), and differences of two scores (`6 n`). `profilesWith_safe`: `profiles` is safe for ordered requests with
values at most `n`. Here the values of the runs that `profGo` returns are needed, not only the numbers that it makes: the change of a best score is at most `n` (`dg_small`), because it is so
for every end; the change of weights is at most `3 n` (`fullRuns_safe`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n c : ℕ} {C : Type} {S : Block C → Alg.View → Prop} {V : Lvl C} {d₀ : Block C → Bool → List Mid → Prop} {d₁ : Block C → Bool → Ask → Prop}
  {d₂ : Block C → Bool → List (List ℕ × List ℕ) → Prop} {d₃ : Block C → Bool → List Box → Prop} {scr : Block C → Bool → List Box → Steps (List (Option ℤ))}
  {b : Block C} {v : Alg.View} {rev : Bool}

/-! ### The size of the answers -/

/-- Best values of functions that differ by at most `K`. -/
theorem opt_near {f g : ℕ → ℤ} {lo hi : ℕ} {K : ℤ} (h : ∀ z, |f z - g z| ≤ K) (hK : 0 ≤ K) : |opt f lo hi - opt g lo hi| ≤ K := by
  unfold opt
  split_ifs with hne
  · have key : ∀ {f g : ℕ → ℤ}, (∀ z, |f z - g z| ≤ K) → (Finset.Icc lo hi).sup' hne f ≤ (Finset.Icc lo hi).sup' hne g + K := fun {f g} h =>
      Finset.sup'_le _ _ fun z hz => by
        have h1 := (abs_le.1 (h z)).2
        have h2 := Finset.le_sup' g hz
        omega
    have h1 := key h
    have h2 := key (f := g) (g := f) fun z => by rw [abs_sub_comm]; exact h z
    rw [abs_le]; constructor <;> omega
  · simpa using hK

/-- The change of the best score. -/
theorem dg_small (F : Frame n b v) (rev : Bool) (q : Req) (x : ℕ) : |V6.dg n v rev q x| ≤ (n : ℤ) := by
  obtain ⟨L, L'⟩ := F.lengths rev
  refine opt_near (fun z => ?_) (Int.natCast_nonneg _)
  have t1 := T_between (dirW n rev v.new) x z
  have t2 := T_between (dirW n rev v.old) x z
  have l1 : ((dirW n rev v.old).length : ℤ) ≤ n := by exact_mod_cast (Nat.le_add_right _ _).trans L
  have l2 : ((dirW n rev v.new).length : ℤ) ≤ n := by exact_mod_cast L'
  rw [add_sub_add_right_eq_sub]
  change |T (dirW n rev v.new) x z - T (dirW n rev v.old) x z| ≤ _
  rw [abs_le]; constructor <;> omega

theorem mem_fill {α : Type} (x : α) : ∀ (o : List (Option α)) (s : List α), ∀ y ∈ (fill x o s).val, y = x ∨ some y ∈ o ∨ y ∈ s
  | [], _, y, h => absurd h List.not_mem_nil
  | some a :: l, s, y, h => by
    simp only [fill, val_bind, val_pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr (.inl List.mem_cons_self)
    · rcases mem_fill x l s y h with h | h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · exact .inr (.inr h)
  | none :: l, a :: s, y, h => by
    simp only [fill, val_bind, val_pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr (.inr List.mem_cons_self)
    · rcases mem_fill x l s y h with h | h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · exact .inr (.inr (List.mem_cons_of_mem _ h))
  | none :: l, [], y, h => by
    simp only [fill, val_bind, val_pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl rfl
    · rcases mem_fill x l [] y h with h | h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · exact .inr (.inr h)

/-! ### Halving -/

theorem partHalves_safe (hB : Ample σ n c) {l : List (Alg.Part × Option (List Run))} (h : ∀ t ∈ l, t.1.lo ≤ n ∧ t.1.hi ≤ n) : partHalves.Safe σ l := by
  refine ⟨fun l => ∀ t ∈ l, t.1.lo ≤ n ∧ t.1.hi ≤ n, h, fun l h => ⟨?_, ?_, ?_⟩⟩ <;> rintro _ l rfl p o rfl
  · exact fun t ht => h t (List.mem_cons_of_mem _ ht)
  · have := h _ List.mem_cons_self
    exact hB.nat (by dsimp only at this; omega)
  · rintro _ rfl _
    have := h _ List.mem_cons_self
    exact hB.nat (by dsimp only at this; omega)

theorem part_hi {p : Alg.Part} (h : V6.PartOK n b rev p) : p.lo ≤ n ∧ p.hi ≤ n := by
  obtain ⟨⟨g, z1, z2, -⟩, -, -, h4, h5⟩ := h
  have := g.2.2.2
  constructor <;> omega

theorem profGo_safe (hB : Ample σ n c) (hV : LvlGood n S V) (H : LvlSafe n c S V d₀ d₁ d₂) (hb : S b v) {fuel : ℕ} {qs : List Alg.Part}
    (h1 : ∀ p ∈ qs, V6.PartOK n b rev p ∧ Light n p.job.runs) (h2 : qs.Pairwise V6.PLe) (hc : (profGo V b rev fuel qs).cost ≤ c) :
    profGo.Safe σ C V b rev fuel qs d₀ d₁ d₂ := by
  have F := hV.frame b v hb
  have hP := bisectStmt factsStmt C n S V hV
  refine ⟨fun b' rev' fuel qs => b' = b ∧ rev' = rev ∧ (∀ p ∈ qs, V6.PartOK n b rev p ∧ Light n p.job.runs) ∧ qs.Pairwise V6.PLe ∧ (profGo V b rev fuel qs).cost ≤ c,
    ⟨rfl, rfl, h1, h2, hc⟩, ?_⟩
  clear h1 h2 hc
  rintro b' rev' fuel qs ⟨rfl, rfl, h1, h2, hc⟩
  have a1 : ∀ a ∈ qs.map V6.ends, AskOK n b' rev' a.1 ∧ AskOK n b' rev' a.2 := fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact V6.ends_ok (h1 p hp).1
  have a2 : (V5.flat2 (qs.map V6.ends)).Pairwise Ask.Le := V6.ends_pairwise (fun p hp => (h1 p hp).1) h2
  have a3 : ∀ a ∈ V5.flat2 (qs.map V6.ends), AskOK n b' rev' a ∧ Light n a.job.runs := fun a ha => by
    obtain ⟨e, he, h⟩ := V5.mem_flat2.1 ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    rcases h with rfl | rfl
    · exact ⟨(a1 _ he).1, (h1 p hp).2⟩
    · exact ⟨(a1 _ he).2, (h1 p hp).2⟩
  have e : (partAsks qs).val = V5.flat2 (qs.map V6.ends) := V6.val_partAsks qs
  have hp := V5.panes_spec hV hP hb a1 a2
  obtain ⟨g1, -⟩ := V6.part_step factsStmt canonOptStmt (agreeStmt factsStmt) hV hP hb rev' (fun p hp => (h1 p hp).1) h2
  have ce : ∀ k, fuel = k + 1 → ¬qs.isEmpty = true → (panes V b' rev' (partAsks qs).val).cost ≤ c ∧ (agree V b' rev' (panes V b' rev' (partAsks qs).val).val).cost ≤ c ∧
      (profGo V b' rev' k (partHalves (zipL qs (mapL partVal (zipL qs (zipL (panes V b' rev' (partAsks qs).val).val
        (agree V b' rev' (panes V b' rev' (partAsks qs).val).val).val).val).val).val).val).val).cost ≤ c := by
    rintro k rfl h
    simp only [profGo, h, cost_bind, cost_tick, Bool.false_eq_true, ite_false] at hc
    refine ⟨?_, ?_, ?_⟩ <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro k rfl h _ rfl
    have := (ce k rfl h).1
    rw [e] at this ⊢
    exact panes_safe hB hV H hb (fun a ha => (a3 a ha).1) a2 (fun a ha => (a3 a ha).2) this
  · rintro k rfl h _ rfl _ rfl
    have := (ce k rfl h).2.1
    rw [e] at this ⊢
    exact agree_safe hB hV H hb a1 a2 (fun a ha => (a3 a ha).2) hp this
  · rintro k rfl h _ rfl _ rfl _ rfl _ rfl _ rfl
    refine mapL_safe σ fun t ht => ⟨fun _ => ?_, fun _ => fun _ _ => trivial⟩
    rw [V6.val_zipL, V6.val_zipL, e] at ht
    have ht' := (List.of_mem_zip (show (t.1, t.2) ∈ _ from ht)).2
    obtain ⟨a, ha, p1, -, p3, -⟩ := V5.mem_right_of_forall₂ hp (List.of_mem_zip (show (t.2.1, t.2.2) ∈ _ from ht')).1
    have l1 := (a3 a.1 (V5.mem_flat2.2 ⟨a, ha, .inl rfl⟩)).2
    exact hB.sub (now_score_small F (a1 a ha).1 l1 p1) (old_score_small F (a1 a ha).1 l1 p3)
  · rintro k rfl h _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    refine partHalves_safe hB fun t ht => ?_
    rw [V6.val_zipL] at ht
    exact part_hi (h1 t.1 (List.of_mem_zip (show (t.1, t.2) ∈ _ from ht)).1).1
  · rintro k rfl h _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    have hk := (ce k rfl h).2.2
    generalize (agree V b' rev' (panes V b' rev' (partAsks qs).val).val).val = vs at g1 hk ⊢
    generalize (panes V b' rev' (partAsks qs).val).val = ps at g1 hk ⊢
    have en : (partHalves (zipL qs (mapL partVal (zipL qs (zipL ps vs).val).val).val).val).val =
        ((qs.zip (ps.zip vs)).filter fun t => (partVal t).isNone).flatMap fun t => [V6.halfL t.1, V6.halfR t.1] := by
      rw [V6.val_zipL, V6.val_zipL, V6.val_zipL, val_mapL, V6.zip_zip_map, V6.val_partHalves, List.filter_map, List.flatMap_map]; rfl
    refine ⟨rfl, rfl, ?_, ?_, hk⟩
    all_goals rw [en]
    · intro p hp
      obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨m1, m2⟩ := List.mem_filter.1 ht
      have q := h1 t.1 (List.of_mem_zip (show (t.1, t.2) ∈ _ from m1)).1
      have r := V6.half_ok (f := t.1.hi + 1) q.1 (by have := Nat.lt_two_pow_self (n := t.1.hi + 1); rw [pow_succ]; omega) (V6.partVal_none (Option.isNone_iff_eq_none.1 m2))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨r.1.1, q.2⟩
      · exact ⟨r.2.1, q.2⟩
    · refine V6.halves_pairwise (n := n) (b := b') (rev := rev') (fun t ht => ?_) (List.Pairwise.sublist List.filter_sublist ?_)
      · obtain ⟨m1, m2⟩ := List.mem_filter.1 ht
        exact ⟨(h1 t.1 (List.of_mem_zip (show (t.1, t.2) ∈ _ from m1)).1).1, V6.partVal_none (Option.isNone_iff_eq_none.1 m2)⟩
      · rw [← List.pairwise_map, List.map_fst_zip g1.le]; exact h2

/-! ### Whole profiles -/

/-- **`profiles` is safe** under its contract. -/
theorem profilesWith_safe (hB : Ample σ n c) (hV : LvlGood n S V) (H : LvlSafe n c S V d₀ d₁ d₂) (hS : ScreenGood n S scr) (hs : ScreenSafe n c S scr d₃) (hb : S b v)
    {qs : List Req} (h1 : ∀ q ∈ qs, ReqOK n q) (h2 : (qs.map Req.box).Pairwise Box.Before) (h3 : ∀ q ∈ qs, Light n q.runs) (hc : (profilesWith V scr n b rev qs).cost ≤ c) :
    profilesWith.Safe σ C V scr n b rev qs d₀ d₁ d₂ d₃ := by
  have F := hV.frame b v hb
  have G := frame_selGood F rev
  have hn := hB.num
  obtain ⟨jobs, ej⟩ : ∃ l, l = (traverseL (mkJob (b.selD rev)) qs).val := ⟨_, rfl⟩
  have ej' : jobs = qs.map fun q => (mkJob (b.selD rev) q).val := by rw [ej, val_traverseL]
  have a1 : ∀ j ∈ jobs, ReqOK n j.toReq ∧ j = (mkJob (b.selD rev) j.toReq).val ∧ Words.weighted n n j := fun j hj => by
    rw [ej'] at hj
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
    exact ⟨h1 q hq, rfl, mkJob_small (req_small (h1 q hq) (h3 q hq))⟩
  have a2 : jobs.Pairwise fun j j' => j.box.Before j'.box := by rw [ej', List.pairwise_map]; exact List.pairwise_map.1 h2
  have b1 : ∀ q ∈ jobs.map fun j => j.box, q.Good ∧ q.z1 ≤ n := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    exact box_ok (a1 j hj).1
  have b2 : (jobs.map fun j => j.box).Pairwise Box.Before := List.pairwise_map.2 a2
  have sc := screened_small (scr := scr) (rev := rev) F hS hb b1 b2
  simp only [profilesWith, cost_bind, cost_tick, val_mapL] at hc
  rw [← ej] at hc
  have lg : (log2S (n + 1)).val = Nat.log 2 (n + 1) := (SqrtAlg.log2S_spec _).1
  -- the undecided boxes
  have p1 : ∀ p ∈ (hardParts (zipL jobs (scr b rev (jobs.map fun j => j.box)).val).val).val, V6.PartOK n b rev p ∧ Light n p.job.runs ∧ p.lo = p.job.box.x0 ∧ p.hi = p.job.box.x1 := fun p hp => by
    rw [V6.val_hardParts, V6.val_zipL] at hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    obtain ⟨k1, k2, k3⟩ := a1 t.1 (List.of_mem_zip (show (t.1, t.2) ∈ _ from (List.mem_filter.1 ht).1)).1
    exact ⟨⟨k1, k2, le_rfl, k1.1.1, le_rfl⟩, req_light k3.1, rfl, rfl⟩
  have p2 : (hardParts (zipL jobs (scr b rev (jobs.map fun j => j.box)).val).val).val.Pairwise V6.PLe := by
    rw [V6.val_hardParts, V6.val_zipL, List.pairwise_map]
    have := (a2.sublist ((List.filter_sublist (p := fun t : Job × Option ℤ => t.2.isNone)).map Prod.fst |>.trans (fst_zip_sub jobs (scr b rev (jobs.map fun j => j.box)).val)))
    exact (List.pairwise_map.1 this).imp fun h => .inr h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine traverseL_safe σ fun q hq => mkJob_safe G hB (req_small (h1 q hq) (h3 q hq)) ?_
    have := cost_mem (mkJob (b.selD rev)) hq
    omega
  · intros; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl
    rw [← ej]; exact hs b v hb rev (jobs.map fun j => j.box) b1 b2 (by omega)
  · intros; exact mapL_safe σ fun _ _ => fun _ _ => trivial
  · exact hB.nat (by omega)
  · exact log2S_safe (by omega)
  · rintro _ rfl
    rw [lg]
    have := Nat.log_le_self 2 (n + 1)
    exact hB.nat (by omega)
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [← ej]
    exact profGo_safe hB hV H hb (fun p hp => ⟨(p1 p hp).1, (p1 p hp).2.1⟩) p2 (by simp only [val_mapL]; omega)
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [← ej]
    refine traverseL_safe σ fun t ht => ?_
    rw [V6.val_zipL] at ht
    obtain ⟨m1, m2⟩ := List.of_mem_zip (show (t.1, t.2) ∈ _ from ht)
    refine fullRuns_safe G hB (a1 t.1 m1).2.2 (?_ : Light (3 * n) t.2)
    have up : Light n t.2 → Light (3 * n) t.2 := fun h r hr => (h r hr).trans (by push_cast; omega)
    refine up ?_
    rcases mem_fill _ _ _ _ m2 with h | h | h
    · rw [h]; exact fun r hr => absurd hr List.not_mem_nil
    · rw [val_mapL] at h
      obtain ⟨w, hw, e⟩ := List.mem_map.1 h
      obtain ⟨e', he, e⟩ := Option.map_eq_some_iff.1 e
      rw [V6.val_zipL] at hw
      rw [← e]
      intro r hr
      rw [List.mem_singleton.1 hr]
      exact sc w.2 (List.of_mem_zip (show (w.1, w.2) ∈ _ from hw)).2 e' he
    · have hp := V6.profGo_spec factsStmt canonOptStmt (agreeStmt factsStmt) hV (bisectStmt factsStmt C n S V hV) hb rev ((log2S (n + 1)).val + 2) _ (fun p hp => ⟨(p1 p hp).1, ?_⟩) p2
      · obtain ⟨p, hp, sh⟩ := mem_forall₂ hp t.2 h
        exact fun r hr => (shows_small sh (dg_small F rev p.job.toReq) (part_hi (p1 p hp).1).2 r hr).2.2
      · obtain ⟨-, -, e1, e2⟩ := p1 p hp
        have h4 := part_hi (p1 p hp).1
        have a1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have a2 : 2 ^ (Nat.log 2 (n + 1) + 2) = 2 * 2 ^ (Nat.log 2 (n + 1) + 1) := by rw [pow_succ]; ring
        rw [lg]
        omega

end RangeLIS.Machine
