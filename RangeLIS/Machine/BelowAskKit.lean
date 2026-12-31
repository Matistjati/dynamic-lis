import RangeLIS.Machine.BelowAskSpace

/-!
# A query of the n^(4/9) structure fits into words (3): waves, tickets and the replay, for any kit

The routes use a small piece only through its seven operations (`Kit`). `KitSafe` says what they need: each operation is safe for states with at most `top` changes, what it reads is at most `V`, and
every wave that comes out has its ends within `b`. `P`, `N`, `G`, `T` are the properties of vectors, names, versions and tickets of `Meter` (`SizeRoute.lean`), with the number of changes.

* `wave_safe`, `editAt_safe`: one wave through the cells of a strand; one ticket, and its wave through the rest. Also used by an assignment.
* `replay_safe`: the log played on a private copy. `low_ask_safe`: the query of a low term. `high_ask_safe`: the query of a high term.

The domains `d2`, `d3`, `d6` (build, edit, raw) are not asked for anywhere, so they are arbitrary. That the kit of the program has `KitSafe` is `kit_safe` in `BelowAskTop.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Route RangeLIS.Steps
open BlocksSafe (Far Top far_top far_pos fit_far)
open C.RangeLIS.BelowHalf

variable {σ : Setting} {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {b V H : ℤ} {top r₀ m k : ℕ}
  {d0 : ρ → ℤ → Prop} {d1 : ρ → Wave → Prop} {d2 : Route.Frame → List (ℤ × ρ) → List WaveLIS.Point → Prop} {d3 : γ → WaveLIS.Point → Bool → Prop} {d4 : τ → ν → Prop} {d5 : γ → ν → Wave → Prop}
  {d6 : γ → ℤ → ℤ → Prop}

/-- **The operations of a kit are safe**, for at most `top` changes. -/
structure KitSafe (σ : Setting) (K : Kit ρ γ τ ν) (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (T : ℕ → τ → Prop) (b V : ℤ) (top : ℕ) (d0 : ρ → ℤ → Prop) (d1 : ρ → Wave → Prop)
    (d4 : τ → ν → Prop) (d5 : γ → ν → Wave → Prop) : Prop where
  rd : ∀ {k r t}, k ≤ top → P k r → |t| ≤ Far σ → d0 r t
  rdN : ∀ {k r} t, k ≤ top → P k r → |(K.rd r t).val| ≤ V
  fix : ∀ {k r e}, k ≤ top → P k r → e.Near b → d1 r e
  apply : ∀ {j k t v}, j ≤ top → k ≤ top → T j t → N k v → d4 t v
  shift : ∀ {j k g v e}, j ≤ top → k ≤ top → G j g → N k v → e.Near b → d5 g v e
  waves : ∀ {k}, k ≤ top → Waves K N G T b k
  room : 2 * b + 2 ≤ Far σ ∧ 2 * V ≤ Far σ

variable (A : KitSafe σ K P N G T b V top d0 d1 d4 d5)
include A

/-- **One wave.** -/
theorem wave_safe (hk : k ≤ top) {e : Wave} (he : e.Near b) {cs : List (Cell ρ γ ν)} {o : ρ} (h : StrandK P N G H k ⟨cs, o⟩) : Route.wave.Safe σ ρ γ τ ν K e cs o d0 d1 d2 d3 d4 d5 d6 := by
  refine ⟨fun e cs o => e.Near b ∧ StrandK P N G H k ⟨cs, o⟩, ⟨he, h⟩, ?_⟩
  rintro e cs o ⟨he, h⟩
  refine ⟨fun _ => A.fix hk h.2 he, ?_, ?_, ?_⟩ <;> rintro c cs rfl _
  · exact A.fix hk (h.1 c List.mem_cons_self).1 he
  · have := h.1 c List.mem_cons_self
    exact A.shift hk hk this.2.2.1 this.2.1 he
  · rintro _ rfl
    have := h.1 c List.mem_cons_self
    exact ⟨(A.waves hk).shift e this.2.2.1 this.2.1, fun c' h' => h.1 c' (List.mem_cons_of_mem _ h'), h.2⟩

/-- **One ticket**, and its wave. -/
theorem editAt_safe (hk : k ≤ top) {j : ℕ} (hj : j ≤ top) (x : ℤ) (g : γ) {t : τ} (ht : T j t) {cs : List (Cell ρ γ ν)} {o : ρ} (h : StrandK P N G H k ⟨cs, o⟩) :
    Route.editAt.Safe σ ρ γ τ ν K x g t cs o d0 d1 d2 d3 d4 d5 d6 := by
  refine ⟨fun _ _ t' cs o => t' = t ∧ StrandK P N G H k ⟨cs, o⟩, ⟨rfl, h⟩, ?_⟩
  rintro x g _ cs o ⟨rfl, h⟩
  refine ⟨?_, ?_, ?_⟩ <;> rintro c cs rfl _
  · exact ⟨rfl, fun c' h' => h.1 c' (List.mem_cons_of_mem _ h'), h.2⟩
  · exact A.apply hj hk ht (h.1 c List.mem_cons_self).2.1
  · rintro _ rfl
    exact wave_safe A hk ((A.waves hk).apply ht (h.1 c List.mem_cons_self).2.1) ⟨fun c' h' => h.1 c' (List.mem_cons_of_mem _ h'), h.2⟩

omit A in
theorem turned_near {l i : ℤ} (hb : 1 ≤ b) (hl : |l| ≤ b) {e : Wave} (he : e.Near (b - 1)) : (turned l i e).Near b := by
  obtain ⟨h1, h2⟩ := he
  rw [abs_le] at h1 h2
  unfold turned
  split_ifs
  · exact none_near hb
  · exact ⟨hl, by change |e.lo - 1| ≤ b; rw [abs_le]; omega⟩
  · exact ⟨by change |e.lo| ≤ b; rw [abs_le]; omega, by change |e.hi| ≤ b; rw [abs_le]; omega⟩

variable (M : Meter K P N G T H r₀ m)
include M

/-- **The replay** of a log, on a strand with `k` changes. -/
theorem replay_safe {l i : ℤ} (hl : |l| ≤ b) {Es : List (Entry γ τ)} (hE : ∀ E ∈ Es, (G k E.ver ∧ T k E.tkt) ∧ E.dq.Near (b - 1)) {s : Strand ρ γ ν} (h : StrandK P N G H k s) (ht : k + 2 * Es.length ≤ top) :
    Route.replay.Safe σ ρ γ τ ν K l i Es s d0 d1 d2 d3 d4 d5 d6 := by
  have hb := (A.waves (k := 0) (Nat.zero_le _)).pos
  refine ⟨fun l' i' Es s' => l' = l ∧ i' = i ∧ s' = s ∧ (∀ E ∈ Es, (G k E.ver ∧ T k E.tkt) ∧ E.dq.Near (b - 1)) ∧ k + 2 * Es.length ≤ top, ⟨rfl, rfl, rfl, hE, ht⟩, ?_⟩
  rintro l i Es s ⟨rfl, rfl, rfl, hE, ht⟩
  refine ⟨?_, ?_⟩
  · rintro E Es rfl
    exact ⟨rfl, rfl, rfl, fun E' h' => hE E' (List.mem_cons_of_mem _ h'), by rw [List.length_cons] at ht; omega⟩
  · rintro E Es rfl _ rfl
    rw [List.length_cons] at ht
    have hE0 := hE E List.mem_cons_self
    have st := replay_count M l i Es s (fun E' h' => (hE E' (List.mem_cons_of_mem _ h')).1) h
    have st' := wave_count M _ _ (turned l i E.dq) st
    refine ⟨fun _ _ => ?_, wave_safe A (by omega) (turned_near hb hl hE0.2) st, ?_⟩
    · have := abs_le.1 hE0.2.1
      have := A.room; have := far_pos (σ := σ)
      exact fit_far (by rw [abs_le]; omega)
    · rintro _ rfl
      exact editAt_safe A (by omega) (by omega) _ _ hE0.1.2 st'

/-- **The query of a low term.** `Y` is the greatest level of its first vector. -/
theorem low_ask_safe {Y : ℕ} {L : Low ρ γ τ ν} (h : LowK P N G T H r₀ Y m k L) (hk : k ≤ m) (ht : 3 * m + Y ≤ top) (hl : |L.l| ≤ b) (hY : |L.Y| ≤ b) (hE : ∀ E ∈ L.log, E.dq.Near (b - 1)) {i j : ℤ} (hi : |i| ≤ b)
    (hj : |j| ≤ b) : Route.Low.ask.Safe σ ρ γ τ ν K L i j d0 d1 d2 d3 d4 d5 d6 := by
  have p := far_pos (σ := σ)
  have a := A.room
  rw [abs_le] at hY hi hj
  have hl' := abs_le.1 hl
  have q : P m L.q₀ := h.q₀
  have m0 : m ≤ top := by omega
  have r := fun t => A.rdN t m0 q
  have log : ∀ E ∈ L.log, (G (m + Y) E.ver ∧ T (m + Y) E.tkt) ∧ E.dq.Near (b - 1) := fun E e => ⟨(h.log E e).imp (M.moreG (by omega)) (M.moreT (by omega)), hE E e⟩
  have len := h.len
  refine ⟨fit_far (by rw [abs_le]; omega), A.rd m0 q (by rw [abs_le]; omega), fit_far (by rw [abs_le]; omega), A.rd m0 q (by rw [abs_le]; omega), ?_, ?_, ?_⟩
  · rintro _ rfl _ rfl
    have h1 := abs_le.1 (r (L.Y - L.l)); have h2 := abs_le.1 (r (L.Y - i))
    exact fit_far (by rw [abs_le]; omega)
  · rintro _ rfl _ rfl s hs
    exact replay_safe A M hl log (h.saved _ s hs) (by omega)
  · rintro _ rfl _ rfl s hs _ rfl
    exact A.rd ht (ask_low M hk h i hs).2 (by rw [abs_le]; omega)

omit M in
theorem askLines_safe (hk : k ≤ top) {i i' j : ℤ} (hi : |i'| ≤ Far σ) (hj : |j| ≤ Far σ) {Fs Bs : List (Line ρ γ ν)} (hF : ∀ L ∈ Fs, LineK P N G H k L) (hB : ∀ L ∈ Bs, LineK P N G H k L) (x : ℤ) :
    Route.askLines.Safe σ ρ γ τ ν K i i' j Fs Bs x d0 d1 d2 d3 d4 d5 d6 := by
  refine ⟨fun _ i₁ j₁ Fs Bs _ => i₁ = i' ∧ j₁ = j ∧ (∀ L ∈ Fs, LineK P N G H k L) ∧ ∀ L ∈ Bs, LineK P N G H k L, ⟨rfl, rfl, hF, hB⟩, ?_⟩
  rintro i i' j Fs Bs x ⟨rfl, rfl, hF, hB⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro F Fs rfl B Bs rfl _
  · exact A.rd hk (hB B List.mem_cons_self).1.2 hi
  · exact A.rd hk (hF F List.mem_cons_self).1.2 hj
  · rintro _ rfl _ rfl
    exact ⟨rfl, rfl, fun L h => hF L (List.mem_cons_of_mem _ h), fun L h => hB L (List.mem_cons_of_mem _ h)⟩
  · rintro _ rfl _ rfl
    have h1 := abs_le.1 (A.rdN i' hk (hB B List.mem_cons_self).1.2); have h2 := abs_le.1 (A.rdN j hk (hF F List.mem_cons_self).1.2)
    have := A.room; have := far_pos (σ := σ)
    exact fit_far (by rw [abs_le]; omega)
  · exact ⟨rfl, rfl, fun L h => hF L (List.mem_cons_of_mem _ h), fun L h => hB L (List.mem_cons_of_mem _ h)⟩

omit A M in
theorem back_mem {α : Type} : ∀ (l acc : List α), ∀ x ∈ (back l acc).val, x ∈ l ∨ x ∈ acc
  | [], acc, x, h => Or.inr (by simpa [back] using h)
  | a :: l, acc, x, h => by
    simp only [back, val_bind] at h
    rcases back_mem l (a :: acc) x h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl List.mem_cons_self
      · exact Or.inr h

omit M in
/-- **The query of a high term.** -/
theorem high_ask_safe (hk : k ≤ top) {S : ℕ} {X Y : ℤ} {L : High ρ γ ν} (h : HighK P N G H r₀ k S X Y L) (hY : 2 * |Y| ≤ Far σ) {i j : ℤ} (hi : 2 * |i| ≤ Far σ) (hj : |j| ≤ Far σ) :
    Route.High.ask.Safe σ ρ γ τ ν K L i j d0 d1 d2 d3 d4 d5 d6 := by
  have p := far_pos (σ := σ)
  have e : |L.Y - i| ≤ Far σ := by rw [h.Y]; have := abs_sub Y i; omega
  refine ⟨fun Y' i' j' Ls _ => Y' = L.Y ∧ i' = i ∧ j' = j ∧ ∀ L ∈ Ls, DuoK P N G H r₀ k S L.fwd ∧ DuoK P N G H r₀ k S L.rot, ⟨rfl, rfl, rfl, h.layers⟩, ?_⟩
  rintro Y' i j Ls x ⟨rfl, rfl, rfl, hL⟩
  refine ⟨?_, ?_, ?_⟩ <;> rintro D Ls rfl
  · exact fit_far (by omega)
  · rintro _ rfl
    obtain ⟨f, r⟩ := hL D List.mem_cons_self
    exact askLines_safe A hk e hj f.main.lines (fun L h => (back_mem _ _ L h).elim (r.main.lines L) fun h => by simp at h) x
  · rintro _ rfl _ rfl
    exact ⟨rfl, rfl, rfl, fun D' h' => hL D' (List.mem_cons_of_mem _ h')⟩

end RangeLIS.Machine.Below.Ask
