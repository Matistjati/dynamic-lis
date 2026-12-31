import RangeLIS.PaperText.QAccount

/-!
# An epoch from the outer terms, for free sizes

As `FrameEpoch.lean` of the library, for a `Run` (with the number `S`).  `EpochGood`: the contract of an epoch; **`epoch_good`**: terms with the contracts of `QSpec.lean` give it, with `Õ(S)` for an event on average, `Õ(R⁴ + √(n/S))` for a query, and `Õ(S E)` for the start of an epoch.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps WaveLIS
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (Env TermOps EpochOps unit joinT epochOps editAll listS listS_spec sum_update id_lt)
open RangeLIS.PivotAlg (lg)

variable {a c : ℕ}

/-- **The contract of an epoch**, for the frame. `u`: an event; `g`: the construction; `q`: a query; as functions of `n` and `S`. -/
structure EpochGood (O : EpochOps) (Inv : Run a c → ℕ → ℕ → O.State → ℕ → Prop) (u g q : ℕ → ℕ → ℕ) : Prop where
  opn : ∀ (C : Run a c) (s : ℕ), s ≤ C.zs.length → Inv C s s (O.opn C.par (C.pts s)).val 0 ∧ (O.opn C.par (C.pts s)).cost ≤ g C.n C.S
  push : ∀ (C : Run a c) (s t : ℕ) (x : O.State) (φ : ℕ), Inv C s t x φ → s ≤ t → t < s + sizeE C.n C.S → (h : t < C.zs.length) → let r := O.push C.par x C.zs[t].head C.zs[t].fill
    ∃ φ', Inv C s (t + 1) r.val φ' ∧ r.cost + φ' ≤ φ + u C.n C.S
  ask : ∀ (C : Run a c) (s t : ℕ) (x : O.State) (φ : ℕ), Inv C s t x φ → s ≤ t → t ≤ C.zs.length → ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ 2 * C.n → let r := O.ask C.par x i j
    r.val = C.H t i j ∧ r.cost ≤ q C.n C.S

/-! ### Three kinds as one -/

def joinInv {A B D : TermOps} (IA : Run a c → ℕ → ℕ → Entry → A.State → ℕ → Prop) (IB : Run a c → ℕ → ℕ → Entry → B.State → ℕ → Prop)
    (ID : Run a c → ℕ → ℕ → Entry → D.State → ℕ → Prop) : Run a c → ℕ → ℕ → Entry → (joinT A B D).State → ℕ → Prop := fun C s t en x φ => match x with
  | .leaf x => IA C s t en x φ
  | .low x => IB C s t en x φ
  | .high x => ID C s t en x φ

theorem join_good (P : Parts a c) (k : Kind) : TermGood (joinT P.leaf P.low P.high) (joinInv P.leafInv P.lowInv P.highInv) k P.K P.e where
  build C s en hs hb hk := by
    subst hk
    cases hk' : en.term.kind with
    | leaf => simpa only [joinT, joinInv, hk', val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero] using P.leafGood.build C s en hs hb hk'
    | low => simpa only [joinT, joinInv, hk', val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero] using P.lowGood.build C s en hs hb hk'
    | high => simpa only [joinT, joinInv, hk', val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero] using P.highGood.build C s en hs hb hk'
  keep C s t en x φ h := by
    cases x with
    | leaf x => exact P.leafGood.keep C s t en x φ h
    | low x => exact P.lowGood.keep C s t en x φ h
    | high x => exact P.highGood.keep C s t en x φ h
  edit C s t en x φ h h1 h2 h3 h4 := by
    cases x with
    | leaf x => simpa only [joinT, joinInv, val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero] using P.leafGood.edit C s t en x φ h h1 h2 h3 h4
    | low x => simpa only [joinT, joinInv, val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero] using P.lowGood.edit C s t en x φ h h1 h2 h3 h4
    | high x => simpa only [joinT, joinInv, val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero] using P.highGood.edit C s t en x φ h h1 h2 h3 h4
  ask C s t en x φ h h1 h2 i j hij := by
    cases x with
    | leaf x => exact P.leafGood.ask C s t en x φ h h1 h2 i j hij
    | low x => exact P.lowGood.ask C s t en x φ h h1 h2 i j hij
    | high x => exact P.highGood.ask C s t en x φ h h1 h2 i j hij

/-! ### Lists of terms -/

variable {O : TermOps} {Inv : Run a c → ℕ → ℕ → Entry → O.State → ℕ → Prop} {K e : ℕ}

/-- **An event at a list of terms that see it.** -/
theorem editAll_ok (good : ∀ k, TermGood O Inv k K e) (C : Run a c) {s t N : ℕ} (hs : s ≤ t) (hE : t < s + sizeE C.n C.S) (ht : t < C.zs.length) :
    ∀ (es : List Entry) (A : Array (Option O.State)) (φ : ℕ → ℕ), (es.map Entry.id).Nodup → A.size = N → (∀ en ∈ es, en.id < N ∧ en.term.Sees C.zs[t].head.2) →
      (∀ en ∈ es, ∃ x, A.getD en.id none = some x ∧ Inv C s t en x (φ en.id)) → let r := editAll O C.par C.zs[t].head C.zs[t].fill es A
      ∃ φ' : ℕ → ℕ, r.val.size = N ∧ (∀ en ∈ es, ∃ x, r.val.getD en.id none = some x ∧ Inv C s (t + 1) en x (φ' en.id)) ∧
        (∀ k, k ∉ es.map Entry.id → r.val.getD k none = A.getD k none ∧ φ' k = φ k) ∧
        r.cost + ∑ k ∈ Finset.range N, φ' k ≤ ∑ k ∈ Finset.range N, φ k + es.length * (unit K e C.n * C.S + 2) + 1
  | [], A, φ, _, hN, _, _ => ⟨φ, hN, by simp, fun k _ => ⟨rfl, rfl⟩, by simp only [editAll, cost_bind, cost_tick, cost_pure, List.length_nil]; omega⟩
  | en :: es, A, φ, nd, hN, hin, hx => by
    obtain ⟨x, hx1, hx2⟩ := hx en (by simp)
    obtain ⟨i1, i2⟩ := hin en (by simp)
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    obtain ⟨φ₁, g1, g2⟩ := (good .leaf).edit C s t en x _ hx2 hs hE ht i2
    set y := O.edit C.par x C.zs[t].head C.zs[t].fill
    have other : ∀ k, k ≠ en.id → (A.setIfInBounds en.id (some y.val)).getD k none = A.getD k none := fun k hk => by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_right (Ne.symm hk)]
    have same : (A.setIfInBounds en.id (some y.val)).getD en.id none = some y.val := by
      simp [Array.getD_eq_getD_getElem?, hN, i1]
    have away : ∀ en' ∈ es, en'.id ≠ en.id := fun en' h h' => n1 (h' ▸ List.mem_map_of_mem h)
    obtain ⟨φ', h1, h2, h3, h4⟩ := editAll_ok good C hs hE ht es (A.setIfInBounds en.id (some y.val)) (Function.update φ en.id φ₁) n2 (by simpa using hN)
      (fun en' h => hin en' (by simp [h])) fun en' h => by
        rw [other _ (away en' h), Function.update_of_ne (away en' h)]
        exact hx en' (by simp [h])
    have val : editAll O C.par C.zs[t].head C.zs[t].fill (en :: es) A = (do
        tick
        let s' ← O.edit C.par x C.zs[t].head C.zs[t].fill
        let a' ← writeA A en.id (some s')
        editAll O C.par C.zs[t].head C.zs[t].fill es a') := by rw [editAll, hx1]
    rw [val]
    simp only [val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, show O.edit C.par x C.zs[t].head C.zs[t].fill = y from rfl]
    refine ⟨φ', h1, fun en' h => ?_, fun k hk => ?_, ?_⟩
    · rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨a1, a2⟩ := h3 _ n1
        exact ⟨y.val, a1.trans same, by rw [a2, Function.update_self]; exact g1⟩
      · exact h2 en' h
    · simp only [List.map_cons, List.mem_cons, not_or] at hk
      obtain ⟨a1, a2⟩ := h3 k hk.2
      exact ⟨a1.trans (other k hk.1), by rw [a2, Function.update_of_ne hk.1]⟩
    · have := sum_update φ i1 φ₁
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-! ### The epoch -/

/-- The partition was right at the date `s`, every term has a state that is right now, and `φ` is the sum of their potentials. -/
def EpochInv (Inv : Run a c → ℕ → ℕ → Entry → O.State → ℕ → Prop) (C : Run a c) (s t : ℕ) (G : (epochOps O).State) (φ : ℕ) : Prop :=
  IsPart (C.pts s) 0 (wide C.f) 256 (sizeH C.n C.S) (C.S * C.S) (perNode 256 C.n) 0 (2 * C.n) G.part ∧
  G.part.entries.map Entry.id = List.range' 0 G.part.entries.length ∧ G.terms.size = G.part.entries.length ∧
  ∃ φs : ℕ → ℕ, φ = ∑ k ∈ Finset.range G.part.entries.length, φs k ∧ ∀ en ∈ G.part.entries, ∃ x, G.terms.getD en.id none = some x ∧ Inv C s t en x (φs en.id)

theorem open_ok (good : ∀ k, TermGood O Inv k K e) (C : Run a c) {s : ℕ} (hs : s ≤ C.zs.length) : let r := (epochOps O).opn C.par (C.pts s)
    EpochInv Inv C s s r.val 0 ∧ r.cost ≤ newTo K e C.n (C.S * sizeE C.n C.S) := by
  have Z := C.sized
  set H := sizeH C.n C.S with hH
  have sZ := C.sorted s
  have ins := C.inside s
  have full : band (C.pts s) 0 (2 * C.n) = C.pts s := List.filter_eq_self.2 fun z hz => decide_eq_true (ins z hz).2
  have wd : (0 : ℤ) ≤ wide C.f := by unfold wide; positivity
  have S0 : 0 < H := Z.H_pos
  have sp := partS_spec (B := 256) (S := H) (P := C.S * C.S) (by norm_num) S0 sZ wd (fun z hz => (ins z hz).1) (C.size s) (2 * C.n + 1) 0 (2 * C.n) 0 (by positivity) (by omega)
  have co := partS_cost (B := 256) (S := H) (P := C.S * C.S) (by norm_num) S0 sZ (fun z hz => (ins z hz).1) (C.size s) (2 * C.n + 1) 0 (2 * C.n) 0 (lg C.n + 1)
    (by positivity) (by omega) (Account.heights_lt C.n)
  have ids := (next_eq 256 H (C.S * C.S) (2 * C.n + 1) 0 (2 * C.n) 0 (band (C.pts s) 0 (2 * C.n))).1
  rw [full] at sp co ids
  have env1 : partS C.par.B C.par.S C.par.P (2 * C.par.n + 1) 0 (2 * C.par.n) 0 (C.pts s) = partS 256 H (C.S * C.S) (2 * C.n + 1) 0 (2 * C.n) 0 (C.pts s) := rfl
  simp only [epochOps, val_bind, cost_bind, cost_tick, val_pure, cost_pure, env1]
  generalize partS 256 H (C.S * C.S) (2 * C.n + 1) 0 (2 * C.n) 0 (C.pts s) = r at sp co ids ⊢
  obtain ⟨l1, l2⟩ := listS_spec r.val.1 []
  rw [List.append_nil] at l1
  simp only [l1, l2, val_traverseL, val_toArrayL, cost_toArrayL, List.length_map]
  set p := r.val.1
  obtain ⟨nd, lt⟩ := id_lt ids
  have born : ∀ en ∈ p.entries, Born C s en := fun en he => ⟨p, sp, he⟩
  have b := fun en (he : en ∈ p.entries) => (good en.term.kind).build C s en hs (born en he) rfl
  refine ⟨⟨sp, ids, by simp, fun _ => 0, by simp, fun en he => ⟨(O.build C.par en).val, ?_, (b en he).1⟩⟩, ?_⟩
  · -- the number of a term is its place
    obtain ⟨i, hi, e1⟩ := List.getElem_of_mem he
    have e2 : en.id = i := by
      have := congrArg (·[i]?) ids
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, e1] at this
      rw [List.getElem?_range' hi] at this
      simpa using this
    rw [e2, Array.getD_eq_getD_getElem?]
    simp [hi, e1]
  · have S1 : 1 ≤ C.S := by have := Z.S_two; omega
    have s1 := sp.splits_le (lg C.n + 1) (Account.heights_lt C.n)
    have s2 := sp.entries_le
    have s3 := sp.mass_le (Nat.le_add_left 1 _) (lg C.n + 1) (Account.heights_lt C.n)
    have s4 := extra_le S1 sp
    rw [full] at s1 s3
    have mM : (C.pts s).length ≤ C.S * sizeE C.n C.S := (C.size s).trans Z.epoch
    have s5 : C.S * C.S * p.splits ≤ (lg C.n + 1) * (C.S * sizeE C.n C.S) := s1.trans (Nat.mul_le_mul_left _ mM)
    have s6 : p.splits ≤ (lg C.n + 1) * (C.S * sizeE C.n C.S) := (Nat.le_mul_of_pos_left _ (Nat.mul_pos S1 S1)).trans s5
    have s7 := s4.trans (Nat.add_le_add (Nat.mul_le_mul_left _ s5) (Z.S_le.trans Z.epoch))
    have sum := open_sum (K := K) (e := e) mM (C.pos.trans Z.epoch) s6 s2 s3 s7
    have t1 : (traverseL (fun en => do let s ← O.build C.par en; return some s) p.entries).cost ≤
        K * lg C.n ^ e * ((p.entries.map fun en => en.pts.length).sum + (p.entries.map fun en => extra C.S en.term.kind).sum) + p.entries.length + 1 := by
      rw [cost_traverseL]
      have : ∀ l : List Entry, (∀ en ∈ l, en ∈ p.entries) → (l.map fun en => (do let s ← O.build C.par en; return some s : Steps (Option O.State)).cost).sum ≤
          K * lg C.n ^ e * ((l.map fun en => en.pts.length).sum + (l.map fun en => extra C.S en.term.kind).sum) := fun l => by
        induction l with
        | nil => intro _; simp
        | cons en l ih =>
          intro h
          have h1 := ih fun en' h' => h en' (by simp [h'])
          have h2 := (b en (h en (by simp))).2
          simp only [List.map_cons, List.sum_cons, cost_bind, cost_pure, Nat.add_zero] at h1 ⊢
          unfold unit at h2
          calc _ ≤ K * lg C.n ^ e * (en.pts.length + extra C.S en.term.kind) + K * lg C.n ^ e * ((l.map fun en => en.pts.length).sum + (l.map fun en => extra C.S en.term.kind).sum) :=
                Nat.add_le_add h2 h1
            _ = _ := by ring
      have := this p.entries fun _ h => h
      omega
    unfold newTo
    omega

/-- **An epoch from terms satisfies the contract of the frame.** -/
theorem epoch_good (good : ∀ k, TermGood O Inv k K e) : EpochGood (epochOps O) (EpochInv Inv) (fun n S => upTo K e n S) (fun n S => newTo K e n (S * sizeE n S)) (fun n S => upTo K e n (sizeA n S)) where
  opn C s hs := open_ok good C hs
  push C s t G φ h hs hE ht := by
    obtain ⟨sp, ids, sz, φs, rfl, st⟩ := h
    obtain ⟨nd, lt⟩ := id_lt ids
    obtain ⟨i1, i2, i3⟩ := incidentS_spec sp C.zs[t].head.2 (Account.heights_lt C.n)
    simp only [epochOps, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    rw [i1] at i2 ⊢
    set es := G.part.entries.filter fun e => decide (e.term.Sees C.zs[t].head.2)
    have sub : ∀ en ∈ es, en ∈ G.part.entries ∧ en.term.Sees C.zs[t].head.2 := fun en h => ⟨List.mem_of_mem_filter h, of_decide_eq_true (List.mem_filter.1 h).2⟩
    obtain ⟨φ', h1, h2, h3, h4⟩ := editAll_ok good C hs hE ht es G.terms φs (nd.sublist (List.filter_sublist.map _)) sz (fun en h => ⟨lt en (sub en h).1, (sub en h).2⟩)
      fun en h => st en (sub en h).1
    refine ⟨_, ⟨sp, ids, h1, φ', rfl, fun en he => ?_⟩, ?_⟩
    · by_cases see : en.term.Sees C.zs[t].head.2
      · exact h2 en (List.mem_filter.2 ⟨he, decide_eq_true see⟩)
      · have out : en.id ∉ es.map Entry.id := fun h => by
          obtain ⟨en', m, e1⟩ := List.mem_map.1 h
          have : en' = en := List.inj_on_of_nodup_map nd (sub en' m).1 he e1
          exact see (this ▸ (sub en' m).2)
        obtain ⟨a1, a2⟩ := h3 _ out
        obtain ⟨x, x1, x2⟩ := st en he
        exact ⟨x, a1.trans x1, by rw [a2]; exact (good .leaf).keep C s t en x _ x2 hs hE ht see⟩
    · have sum := push_sum (n := C.n) (K := K) (e := e) (T := C.S) (by have := C.sized.S_two; omega) i2
      unfold unit at h4
      unfold upTo
      dsimp only
      omega
  ask C s t G φ h hs ht i j hi hij hj := by
    obtain ⟨sp, ids, sz, φs, rfl, st⟩ := h
    obtain ⟨en, he, has, f1, f2⟩ := findS_spec sp hi hij hj (Account.heights_lt C.n)
    obtain ⟨x, x1, x2⟩ := st en he
    obtain ⟨a1, a2⟩ := (good .leaf).ask C s t en x _ x2 hs ht i j has
    have sum := ask_sum (n := C.n) (K := K) (e := e) (T := sizeA C.n C.S) (by have := C.sized.A_two; omega)
    unfold unit at a2
    unfold upTo
    simp only [epochOps, val_bind, cost_bind, cost_tick, f1, x1]
    exact ⟨a1, by omega⟩

end RangeLIS.PaperText.Below.Trade
