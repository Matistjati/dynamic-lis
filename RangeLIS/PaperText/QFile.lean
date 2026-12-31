import RangeLIS.PaperText.QReach
import RangeLIS.PaperText.QRight
import RangeLIS.PaperText.GFileService

/-!
# The file with the index, for free sizes

* `Costs V St Λ S T A`: on **every** tape: preprocessing `Λ n`; in every prefix of every run an assignment `Λ S` on average, each query `Λ T`; `Λ n` words.
* `FileQ srv St`: what the frame needs of a file `srv`: these costs for the index of any epochs `O`, right or wrong, and right answers with high probability if the index is right on good words.
* **`libFileQ`**: the library's file `service` has this, with `StoresQ`.  **`textFileQ`**: the file of the text `serviceT` ("a separate copy of the slot contents in which the events are carried out one at a time") has it too, with `StoresTQ`, by the transfer lemmas of `GFileService.lean`.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (EpochOps Frame Ledger goF pushF)
open RangeLIS.BelowHalf.Odds (tapes numBits RightIfGood)
open RangeLIS.BelowHalf.Account (bigC)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.Below.TextFile (serviceT assignT assignT_eq thin cells_thin start_slower play_slower reach_slower steps_slower exact_same prob_up_on)
open RangeLIS.PivotAlg (lg)

structure Costs (V : Service (List Bool)) (St : Stored) (Λ S T : ℕ) (A : List ℤ) : Prop where
  setup : ∀ bits, (V.start bits A).cost ≤ Λ * A.length
  run : ∀ (bits : List Bool) (π : Policy), π.Valid A.length → ∀ s : ℕ, Within (Λ * S) (Λ * T) (V.play bits A π s) ∧ St bits A π s (Λ * A.length)

/-- The factor of all bounds: constant times a power of the logarithm. -/
def lam (K e a c n : ℕ) : ℕ := bigC K e a c * lg n ^ (e + 2)

/-- What the frame needs of a file.  `St` is a parameter: what it says about memory has to be read in its definition, for the file of the text in `StoresTQ` (below). -/
structure FileQ (srv : Index (List Bool) → Service (List Bool)) (St : EpochOps → StoredQ) : Prop where
  costs : ∀ (O : EpochOps) (K e a c S : ℕ) (A : List ℤ), 2 ^ 28 ≤ K → Fit A.length S → Costs (srv (indexQ O K e a c S)) (St O K e a c S) (5 * lam K e a c A.length) S (sizeA A.length S) A
  right : ∀ (O : EpochOps) (K e a c S : ℕ) (A : List ℤ), RightIfGood (service (indexQ O K e a c S)) A a c → ∀ π : Policy, π.Valid A.length →
    1 - 1 / (64 * ((A.length : ℝ) + 2)) ^ (c + 1) ≤ prob (tapes (numBits a c A.length)) fun bits => ∀ s ≤ A.length ^ a, Exact A π s ((srv (indexQ O K e a c S)).play bits A π s)

/-! ### The library's file -/

/-- **The memory** after `s` requests, for the library's file: as `Headline.Stores`. -/
def StoresQ (O : EpochOps) (K e a c S : ℕ) (bits : List Bool) (A : List ℤ) (π : Policy) (s M : ℕ) : Prop :=
  let V := service (indexQ O K e a c S)
  let r := V.reach π s (V.start bits A).val []
  ∃ g, RemembersQ O K e a c S bits A r.1 r.2 (buildS A).val (startQ O K e a c S bits A.length (buildS A).val.own) g M

/-- For any epochs, right or wrong, on every tape. -/
theorem costsQ (O : EpochOps) {K : ℕ} (hK : 2 ^ 28 ≤ K) (e a c S : ℕ) (A : List ℤ) (fit : Fit A.length S) :
    Costs (service (indexQ O K e a c S)) (StoresQ O K e a c S) (lam K e a c A.length) S (sizeA A.length S) A := by
  have Z := sized fit
  have hA : 0 < A.length := by have := Z.S_two; have := Z.S_le; omega
  have m : (buildS A).val.own.size ≤ 12 * A.length := by
    have := (buildS_spec A).1.length_slots
    rw [← Array.length_toList]
    exact this.trans_le (Gap.slotN_le' hA)
  have st := fun bits => start_bound hA m Z.epoch' (startQ_le O K e a c S bits A.length (buildS A).val.own)
  refine ⟨fun bits => ?_, fun bits π hπ s => ⟨?_, ?_⟩⟩
  · have e : ((service (indexQ O K e a c S)).start bits A).cost = (buildS A).cost + (startQ O K e a c S bits A.length (buildS A).val.own).cost := by
      simp only [service, cost_bind, cost_pure, size_keys, Nat.add_zero]; rfl
    rw [e]
    exact Account.setup_bound hA (buildS_spec A).2.2 (st bits)
  · have w := service_within _ bits A (indexQ_cheap O K e a c S bits A.length) π hπ s
    exact ⟨fun i => (w.1 i).trans (Nat.mul_le_mul_left _ (phase_bound hK (by have := Z.S_two; omega))), fun x hx => (w.2 x hx).trans (query_bound hK (by have := Z.A_two; omega))⟩
  · obtain ⟨g, h⟩ := remembersQ_ok O K e a c S bits A hA Z hπ s
    have b := space_bound hA hK Z (st bits)
    exact ⟨g, { h with size := h.size.trans b, during := h.during.mono b }⟩

theorem within_mono {U U' Q Q' : ℕ} {L : List Event} (h : Within U Q L) (hU : U ≤ U') (hQ : Q ≤ Q') : Within U' Q' L :=
  ⟨fun i => (h.1 i).trans (Nat.mul_le_mul_left _ hU), fun x hx => (h.2 x hx).trans hQ⟩

theorem libFileQ : FileQ service StoresQ where
  costs O K e a c S A hK fit := by
    obtain ⟨h1, h2⟩ := costsQ O hK e a c S A fit
    have up : ∀ x, lam K e a c A.length * x ≤ 5 * lam K e a c A.length * x := fun x => Nat.mul_le_mul_right _ (by omega)
    refine ⟨fun bits => (h1 bits).trans (up _), fun bits π hπ s => ?_⟩
    obtain ⟨b1, g, b2⟩ := h2 bits π hπ s
    exact ⟨within_mono b1 (up _) (up _), g, { b2 with size := b2.size.trans (up _), during := b2.during.mono (up _) }⟩
  right O K e a c S A h π hπ := Odds.policy_grid _ A h hπ

/-! ### The file of the text -/

/-- **The memory** of the file of the text after `s` requests: as `TextFile.StoresT`. -/
def StoresTQ (O : EpochOps) (K e a c S : ℕ) (bits : List Bool) (A : List ℤ) (π : Policy) (s M : ℕ) : Prop :=
  let V := serviceT (indexQ O K e a c S)
  let r := V.reach π s (V.start bits A).val []
  let words := fun (f : Frame O.State) => r.1.1.cells + f.mirror.size + f.env.ws.length
  ∃ (F : File) (g : Frame O.State × Ledger), r.1.1 = thin F ∧ RemembersQ O K e a c S bits A (F, r.1.2) r.2 (buildS A).val (startQ O K e a c S bits A.length (buildS A).val.own) g M ∧
    words r.1.2 + (g.2.now + g.2.last) ≤ M ∧ (∀ l m, words r.1.2 + (g.2.now + g.2.last) + (V.ask r.1 l m).cost ≤ M) ∧
    ∀ p v, p < A.length → words r.1.2 + (g.2.now + g.2.last) + (assignT r.1.1 p v).cost ≤ M ∧
      ∀ zs z, zs ++ [z] <+: (assignT r.1.1 p v).val.2 → let h := goF O zs r.1.2 g.2
        words h.1 + (h.2.now + h.2.last) + (assignT r.1.1 p v).cost + (pushF O h.1 z).cost ≤ M

theorem storesTQ (O : EpochOps) (K e a c S : ℕ) (bits : List Bool) (A : List ℤ) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) {M : ℕ} (h : StoresQ O K e a c S bits A π s M) : StoresTQ O K e a c S bits A π s (5 * M) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨re, inv⟩ := reach_slower (indexQ O K e a c S) bits A hπ s
  unfold StoresTQ
  dsimp only at re inv ⊢
  rw [re]
  set r := (service (indexQ O K e a c S)).reach π s ((service (indexQ O K e a c S)).start bits A).val [] with hr
  have cl := cells_thin r.1.1
  have size := hg.size
  have during := hg.during
  have up : M ≤ 5 * M := by omega
  have w : ∀ f : Frame O.State, (thin r.1.1).cells + f.mirror.size + f.env.ws.length ≤ Frame.arrays r.1.1 f := fun f => by unfold Frame.arrays; omega
  refine ⟨r.1.1, g, rfl, { hg with size := size.trans up, during := during.mono up }, ?_, fun l m => ?_, fun p v hp => ?_⟩
  · have := w r.1.2
    dsimp only; omega
  · have h1 := during.ask l m
    have h2 := w r.1.2
    have h3 : (serviceT (indexQ O K e a c S)).ask (thin r.1.1, r.1.2) l m = (service (indexQ O K e a c S)).ask r.1 l m := rfl
    dsimp only
    rw [h3]; omega
  · have hl : (arrayRun A r.2).length = A.length := length_arrayRun A r.2
    obtain ⟨a1, a2⟩ := assignT_eq inv (by rw [hl]; exact hp) v
    refine ⟨?_, fun zs z hz => ?_⟩
    · have h1 := during.file p v hp
      have h2 := w r.1.2
      dsimp only; omega
    · dsimp only at hz
      rw [a1] at hz
      have h1 := during.phase p v hp zs z hz
      dsimp only at h1 ⊢
      have h2 := w (goF O zs r.1.2 g.2).1
      omega

theorem textFileQ : FileQ serviceT StoresTQ where
  costs O K e a c S A hK fit := by
    obtain ⟨h1, h2⟩ := costsQ O hK e a c S A fit
    have up : ∀ x, 5 * lam K e a c A.length * x = 5 * (lam K e a c A.length * x) := fun x => Nat.mul_assoc ..
    refine ⟨fun bits => ?_, fun bits π hπ s => ?_⟩
    · rw [up]; exact (start_slower _ bits A).2.trans (Nat.mul_le_mul_left 5 (h1 bits))
    · obtain ⟨b1, b2⟩ := h2 bits π hπ s
      have sl := play_slower (indexQ O K e a c S) bits A hπ s
      refine ⟨⟨fun i => ?_, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨s1, s2, -⟩ := steps_slower (List.forall₂_take i sl)
        rw [s2, up, Nat.mul_left_comm]
        exact s1.trans (Nat.mul_le_mul_left 5 (b1.1 i))
      · obtain ⟨y, hy, le⟩ := (steps_slower sl).2.2 x hx
        rw [up]; exact le.trans (Nat.mul_le_mul_left 5 (b1.2 y hy))
      · rw [up]; exact storesTQ O K e a c S bits A hπ s b2
  right O K e a c S A h π hπ := (Odds.policy_grid _ A h hπ).trans (prob_up_on _ fun bits _ ok s hs => (exact_same (play_slower _ bits A hπ s) A π s).2 (ok s hs))

end RangeLIS.PaperText.Below.Trade
