module

public import RangeLIS.CubeOuter.CalmProbe
public import RangeLIS.CubeOuter.CalmRow

/-!
# A change of the profile that enters: the rooms

The profile changes from `D` to `D'` on an interval. A room whose window contains neither end is right for `D'` as it is (clause of `PartGood`); the
others are among the rooms at the columns `first` and `stop`, because `Holds v` implies `Covers v v`. `shiftRooms_spec` keeps the invariant `Half`:
the rooms with a window in `done` are right for `D'`, the others are the old ones. `shift_spec`: afterwards the block is right for `D'`, in at most `6
lg M` changes of a room.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O5

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

variable {β π τ : Type} {M R : ℕ} {K : Kit β π τ M R} {half : π → ℕ → ℤ → Run ℤ} {long : π → Sit → Prop} {short : τ → Sit → Prop}
  {table : β → List (Room π τ) → Prop} {PC PL PV PS PT : Price} {T c n κ age : ℕ} {l r j : ℤ} {ω : Tape (Shared.Scale M) R}
  {Y X : Grid} {V : Finset ℤ} {D D' hi : ℤ → ℤ} {I : Jump} {dhi dnew : ℤ → Run ℤ} {ρ : Room π τ}

theorem holds_covers {w : Win} {v : ℤ} (h : w.Holds v) : w.Covers v v := ⟨fun a ha => (h.1 a ha).le, h.2⟩

/-- A room that contains neither end of the interval. -/
theorem room_skip (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hm : Moves D D' hi I)
    (h : RoomOk long short T c l r ω Y V D X age ρ) (h1 : ¬ ρ.win.Covers I.first I.first) (h2 : ∀ b ∈ I.stop, ¬ ρ.win.Covers b b) :
    RoomOk long short T c l r ω Y V D' X age ρ := by
  have a1 : ¬ ρ.win.Holds I.first := fun g => h1 (holds_covers g)
  have a2 : ∀ b ∈ I.stop, ¬ ρ.win.Holds b := fun b hb g => h2 b hb (holds_covers g)
  refine ⟨fun h0 => ?_, h.2.1, fun q s hs => ?_⟩
  · obtain ⟨s, hs, a, ha, g⟩ := h.1 h0
    exact ⟨s, hs, a, ha, (((hK.shortOk hT).2 s _ 0 g).2.2.1 D' hi I hm).1 a1 a2⟩
  · obtain ⟨ps, hl, a, ha, g⟩ := h.2.2 q s hs
    exact ⟨ps, hl, a, ha, (((hK.longOk.1 hT).2 s _ 0 g).2.2.1 D' hi I hm).1 a1 a2⟩

/-- A room that is changed. -/
theorem shiftRoom_spec (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hm : Moves D D' hi I) (h1 : Reads hi dhi κ)
    (h2 : Reads D' dnew κ) (h : RoomOk long short T c l r ω Y V D X age ρ) :
    (shiftRoom K dhi dnew I ρ).val.win = ρ.win ∧ RoomOk long short T c l r ω Y V D' X age (shiftRoom K dhi dnew I ρ).val ∧
      (shiftRoom K dhi dnew I ρ).cost ≤ (PL.unit n κ + 1) * R + 1 + PS.unit n κ := by
  have layer : ∀ (q : Fin R) s, ρ.layers[q.val]? = some s → ∃ ps, Listed ρ.win Y l r T c ω q ps ∧
      (∃ a ≤ age, long (K.long.shift dhi dnew I s).val ⟨ρ.win, V.filter fun v => ρ.win.Holds v, D', X, ps, a⟩) ∧
      (K.long.shift dhi dnew I s).cost ≤ PL.unit n κ := fun q s hs => by
    obtain ⟨ps, hl, a, ha, g⟩ := h.2.2 q s hs
    have := (((hK.longOk.1 hT).2 s _ κ g).2.2.1 D' hi I hm).2 dhi dnew h1 h2
    exact ⟨ps, hl, ⟨a, ha, this.1⟩, this.2⟩
  have cost : (traverseL (K.long.shift dhi dnew I) ρ.layers).cost ≤ (PL.unit n κ + 1) * R + 1 := by
    refine (cost_traverseL_le _ _ (PL.unit n κ) fun s hs => ?_).trans (by rw [h.2.1])
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hs
    exact (layer ⟨m, h.2.1 ▸ (List.getElem?_eq_some_iff.1 hm).1⟩ s hm).choose_spec.2.2
  have layers : ∀ (q : Fin R) s, (traverseL (K.long.shift dhi dnew I) ρ.layers).val[q.val]? = some s → ∃ ps, Listed ρ.win Y l r T c ω q ps ∧
      ∃ a ≤ age, long s ⟨ρ.win, V.filter fun v => ρ.win.Holds v, D', X, ps, a⟩ := fun q s hs => by
    rw [val_traverseL, List.getElem?_map, Option.map_eq_some_iff] at hs
    obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨ps, hl, g, -⟩ := layer q s₀ h₀
    exact ⟨ps, hl, g⟩
  have len : (traverseL (K.long.shift dhi dnew I) ρ.layers).val.length = R := by rw [val_traverseL, List.length_map, h.2.1]
  generalize e : traverseL (K.long.shift dhi dnew I) ρ.layers = t at cost layers len
  simp only [shiftRoom, e, val_bind, cost_bind, val_ite, cost_ite]
  split_ifs with h0
  · obtain ⟨s, hs, a, ha, g⟩ := h.1 h0
    rw [Option.mem_def] at hs
    rw [hs]
    have := (((hK.shortOk hT).2 s _ κ g).2.2.1 D' hi I hm).2 dhi dnew h1 h2
    refine ⟨rfl, ⟨fun _ => ⟨_, rfl, a, ha, this.1⟩, len, layers⟩, ?_⟩
    simp only [cost_bind, cost_pure]
    omega
  · exact ⟨rfl, ⟨fun h => absurd h h0, len, layers⟩, by simp only [cost_pure]; omega⟩

/-! ### All rooms -/

/-- In the middle of a change: the rooms with a window in `done` are right for `D'`, the others are the old ones. -/
structure Half (table : β → List (Room π τ) → Prop) (Good : Room π τ → Prop) (rs : List (Room π τ)) (done : Win → Prop) (s : β)
    (rs' : List (Room π τ)) : Prop where
  table : table s rs'
  wins : rs'.map Room.win = rs.map Room.win
  good : ∀ ρ ∈ rs', done ρ.win → Good ρ
  old : ∀ ρ ∈ rs', ¬ done ρ.win → ρ ∈ rs

theorem shiftRooms_spec (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hTM : T ≤ M) (lr : l ≤ r) (hM : (r - l).toNat ≤ M)
    (hY : Sorted Y) {rs : List (Room π τ)} (hn : (rs.map Room.win).Nodup) (hw : (rs.map Room.win).toFinset = winsOf T M Y l r)
    {Good : Room π τ → Prop} {C : ℕ} {skip : Option ℤ} : ∀ (xs : List (Room π τ)) (s : β) (rs' : List (Room π τ)) (done : Win → Prop),
    (∀ ρ ∈ xs, ρ ∈ rs ∧ (shiftRoom K dhi dnew I ρ).val.win = ρ.win ∧ Good (shiftRoom K dhi dnew I ρ).val ∧ (shiftRoom K dhi dnew I ρ).cost ≤ C ∧
      ((∃ j ∈ skip, ρ.win.Covers j j) → done ρ.win)) → Half table Good rs done s rs' →
    (∃ rs'', Half table Good rs (fun w => done w ∨ ∃ ρ ∈ xs, ρ.win = w) (shiftRooms K dhi dnew I skip xs s).val rs'') ∧
      (shiftRooms K dhi dnew I skip xs s).cost ≤ xs.length * (C + PT.unit M 0 + 1) + 1 := by
  intro xs
  induction xs with
  | nil =>
    intro s rs' done _ h
    exact ⟨⟨rs', h.table, h.wins, fun ρ hρ g => h.good ρ hρ (g.resolve_right (by simp)), fun ρ hρ g => h.old ρ hρ fun g' => g (Or.inl g')⟩,
      by simp [shiftRooms]⟩
  | cons ρ₀ xs ih =>
    intro s rs' done hx h
    obtain ⟨m₀, w₀, g₀, c₀, sk⟩ := hx ρ₀ List.mem_cons_self
    simp only [shiftRooms, val_bind, val_ite, cost_bind, cost_tick, cost_ite, List.length_cons, Nat.succ_mul]
    split_ifs with e
    · have d₀ : done ρ₀.win := sk (by
        cases skip with
        | none => simp [meetsO] at e
        | some j => exact ⟨j, rfl, meets_iff.1 e⟩)
      obtain ⟨⟨rs'', a1, a2, a3, a4⟩, b⟩ := ih s rs' done (fun ρ hρ => hx ρ (List.mem_cons_of_mem _ hρ)) h
      have same : ∀ w, (done w ∨ ∃ ρ ∈ xs, ρ.win = w) ↔ (done w ∨ ∃ ρ ∈ ρ₀ :: xs, ρ.win = w) := fun w => by
        rw [List.exists_mem_cons_iff]
        exact ⟨fun h => h.imp_right Or.inr, fun h => h.elim Or.inl fun h => h.elim (fun h => Or.inl (h ▸ d₀)) Or.inr⟩
      exact ⟨⟨rs'', a1, a2, fun ρ hρ g => a3 ρ hρ ((same _).2 g), fun ρ hρ g => a4 ρ hρ fun g' => g ((same _).1 g')⟩, by omega⟩
    · generalize hρ₁ : (shiftRoom K dhi dnew I ρ₀).val = ρ₁ at w₀ g₀
      have mem : ρ₁.win ∈ rs'.map Room.win := by rw [h.wins, w₀]; exact List.mem_map_of_mem m₀
      obtain ⟨p1, p2⟩ := ((hK.tableOk Y rs' hY hT hTM lr hM (h.wins ▸ hn) (h.wins ▸ hw)).2 s h.table).2 ρ₁ mem
      have step : Half table Good rs (fun w => done w ∨ ρ₀.win = w) (K.table.put s ρ₁).val (rs'.map (turn ρ₁)) := by
        refine ⟨p1, ?_, fun ρ hρ g => ?_, fun ρ hρ g => ?_⟩
        · rw [List.map_map, ← h.wins]; exact List.map_congr_left fun ρ _ => turn_win ρ₁ ρ
        · obtain ⟨ρ', h', rfl⟩ := List.mem_map.1 hρ
          rw [turn_win] at g
          unfold turn
          split_ifs with e'
          · exact g₀
          · exact h.good ρ' h' (g.resolve_right fun g => e' (by rw [w₀, g]))
        · obtain ⟨ρ', h', rfl⟩ := List.mem_map.1 hρ
          rw [turn_win] at g
          have ne : ρ'.win ≠ ρ₁.win := fun e' => g (Or.inr (by rw [e', w₀]))
          rw [turn, ite_eq_right ne]
          exact h.old ρ' h' fun g' => g (Or.inl g')
      obtain ⟨⟨rs'', a1, a2, a3, a4⟩, b⟩ := ih _ _ _ (fun ρ hρ => by
        obtain ⟨b1, b2, b3, b4, b5⟩ := hx ρ (List.mem_cons_of_mem _ hρ)
        exact ⟨b1, b2, b3, b4, fun g => Or.inl (b5 g)⟩) step
      have same : ∀ w, ((done w ∨ ρ₀.win = w) ∨ ∃ ρ ∈ xs, ρ.win = w) ↔ (done w ∨ ∃ ρ ∈ ρ₀ :: xs, ρ.win = w) := fun w => by
        rw [List.exists_mem_cons_iff, or_assoc]
      exact ⟨⟨rs'', a1, a2, fun ρ hρ g => a3 ρ hρ ((same _).2 g), fun ρ hρ g => a4 ρ hρ fun g' => g ((same _).1 g')⟩, by omega⟩

/-- The steps of a change. -/
def shiftCost (PL PS PT : Price) (M R n κ : ℕ) : ℕ :=
  2 * (PT.unit M 0 + 3 * lg M * ((PL.unit n κ + 1) * R + 1 + PS.unit n κ + PT.unit M 0 + 1) + 1)

/-- **The block after the change.** -/
theorem shift_spec (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hTM : T ≤ M) (lr : l ≤ r) (hM : (r - l).toNat ≤ M)
    {s : β} (hs : blockInv table long short T c l r ω s Y V D X age) (hm : Moves D D' hi I) (h1 : Reads hi dhi κ) (h2 : Reads D' dnew κ) :
    blockInv table long short T c l r ω (shift K s dhi dnew I).val Y V D' X age ∧ (shift K s dhi dnew I).cost ≤ shiftCost PL PS PT M R n κ := by
  obtain ⟨rs, ht, hr⟩ := hs
  obtain ⟨⟨hY, hX, hD, v1, v2⟩, hn, hw, hρ⟩ := rooms_iff.1 hr
  have near := fun j => ((hK.tableOk Y rs hY hT hTM lr hM hn hw).2 s ht).1 j
  have room := fun ρ (h : ρ ∈ rs) => shiftRoom_spec hK hT hm h1 h2 (hρ ρ h)
  have start : Half table (RoomOk long short T c l r ω Y V D' X age) rs (fun _ => False) s rs := ⟨ht, rfl, fun _ _ h => h.elim, fun _ h _ => h⟩
  obtain ⟨n1, n2, n3, n4⟩ := near I.first
  obtain ⟨⟨rs₁, a1⟩, b1⟩ := shiftRooms_spec (skip := none) hK hT hTM lr hM hY hn hw (K.table.near s I.first).val s rs (fun _ => False) (fun ρ h => by
    have := room ρ ((n2 ρ).1 h).1
    exact ⟨((n2 ρ).1 h).1, this.1, this.2.1, this.2.2, fun g => by simp at g⟩) start
  have bound : ∀ {m C : ℕ}, m ≤ 3 * lg M → m * C ≤ 3 * lg M * C := fun h => Nat.mul_le_mul_right _ h
  have b1' := bound (C := (PL.unit n κ + 1) * R + 1 + PS.unit n κ + PT.unit M 0 + 1) n3
  have finish : ∀ {s' rs'} {done : Win → Prop}, Half table (RoomOk long short T c l r ω Y V D' X age) rs done s' rs' →
      (∀ ρ ∈ rs, ¬ done ρ.win → ¬ ρ.win.Covers I.first I.first ∧ ∀ b ∈ I.stop, ¬ ρ.win.Covers b b) →
      blockInv table long short T c l r ω s' Y V D' X age := fun {s' rs' done} h g => by
    refine ⟨rs', h.table, rooms_iff.2 ⟨⟨hY, hX, hm.2.1, v1, v2⟩, h.wins ▸ hn, h.wins ▸ hw, fun ρ hρ' => ?_⟩⟩
    by_cases d : done ρ.win
    · exact h.good ρ hρ' d
    · have m := h.old ρ hρ' d
      exact room_skip hK hT hm (hρ ρ m) (g ρ m d).1 (g ρ m d).2
  simp only [shift, val_bind, cost_bind, shiftCost]
  cases e : I.stop with
  | none =>
    refine ⟨finish a1 fun ρ h d => ⟨fun g => d (Or.inr ⟨ρ, (n2 ρ).2 ⟨h, g⟩, rfl⟩), by simp [e]⟩, ?_⟩
    simp only [cost_pure]
    omega
  | some b =>
    obtain ⟨m1, m2, m3, m4⟩ := near b
    obtain ⟨⟨rs₂, a2⟩, b2⟩ := shiftRooms_spec (skip := some I.first) hK hT hTM lr hM hY hn hw (K.table.near s b).val _ rs₁ _ (fun ρ h => by
      have m := ((m2 ρ).1 h).1
      have := room ρ m
      refine ⟨m, this.1, this.2.1, this.2.2, fun ⟨j, hj, g⟩ => Or.inr ⟨ρ, (n2 ρ).2 ⟨m, ?_⟩, rfl⟩⟩
      obtain rfl := Option.some.inj hj
      exact g) a1
    have b2' := bound (C := (PL.unit n κ + 1) * R + 1 + PS.unit n κ + PT.unit M 0 + 1) m3
    refine ⟨finish a2 fun ρ h d => ⟨fun g => d (Or.inl (Or.inr ⟨ρ, (n2 ρ).2 ⟨h, g⟩, rfl⟩)), fun b' hb g => ?_⟩, ?_⟩
    · obtain rfl := Option.some.inj (e.symm.trans hb)
      exact d (Or.inr ⟨ρ, (m2 ρ).2 ⟨h, g⟩, rfl⟩)
    · simp only [cost_bind]
      omega

end DynLIS.CubeOuter.O5
