import RangeLIS.Machine.BelowRoomInit

/-!
# The whole run: `Final.Play` with one bound for the memory

`mem_of_stores`: the counted theorem (`Headline/BelowHalf.lean`, "the memory is never more than `Λ n`") for each sequence of assignments. **`room_play`**: preprocessing and any number of operations, on the machine of
`Statement.lean`, against any policy, on any tape: the events are those of the counted run, with `opT` steps, and at every moment at most `roomS` pairs are in use.

Not proved here: `StartFit`, `Fit` (all numbers fit into words, and all counts can be made).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open V Space Sim CubeRoom
open RangeLIS.BelowHalf (buildS fileRun filePhases Policy Req Reply Service)
open RangeLIS.BelowHalf.Frame (rangeLisS Remembers)
open RangeLIS.BelowHalf.Frame.Layers (GFrame startG E)
open RangeLIS.BelowHalf.Odds (numBits numDraws)
open RangeLIS.Headline (Stores)
open Final (Heap Within listOf cell Op Tree Play)
open Final.Word

variable {σ : Setting} {K e a c B L Λ : ℕ} {bits : List Bool} {A : List ℤ}

/-! ### The counted memory -/

/-- The policy that makes these assignments and stops. -/
def play₀ (as : List (ℕ × ℤ)) : Policy := fun seen => (as[seen.length]?).map fun x => .assign x.1 x.2

theorem reach_play {τ : Type} (S : Service τ) (as : List (ℕ × ℤ)) : ∀ (rest pre : List (ℕ × ℤ)) (st : S.State) (seen : List Reply), as = pre ++ rest → seen.length = pre.length →
    (S.reach (play₀ as) rest.length st seen).2 = rest
  | [], _, _, _, _, _ => rfl
  | x :: rest, pre, st, seen, e, l => by
    have h : play₀ as seen = some (.assign x.1 x.2) := by
      unfold play₀
      rw [e, l, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    rw [List.length_cons, BelowHalf.reach_some S h, reach_play S as rest (pre ++ [x]) _ _ (by rw [e, List.append_assoc]; rfl) (by rw [List.length_cons, l, List.length_append]; rfl)]
    rfl

theorem mem_of_stores (h : ∀ π : Policy, π.Valid A.length → ∀ s, Stores E K e a c bits A π s Λ) : Mem K e a c bits A Λ := fun as good => by
  have valid : (play₀ as).Valid A.length := fun seen q hq => by
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact good x (List.mem_of_getElem? h1)
  obtain ⟨g, r⟩ := h _ valid as.length
  have h2 := reach_play (BelowHalf.service (BelowHalf.Frame.index E K e a c)) as as [] ((BelowHalf.service (BelowHalf.Frame.index E K e a c)).start bits A).val [] rfl rfl
  change Remembers E K e a c bits A _ _ _ _ g Λ at r
  rw [h2] at r
  have h3 : g = ledgerAt K e a c bits A as := r.led
  have h4 : ((BelowHalf.service (BelowHalf.Frame.index E K e a c)).reach (play₀ as) as.length ((BelowHalf.service (BelowHalf.Frame.index E K e a c)).start bits A).val []).1 = stateAt K e a c bits A as :=
    Prod.ext r.file (r.frame.trans (congrArg Prod.fst h3))
  rw [h4, h3] at r
  exact r

/-! ### The run -/

theorem tree_pairs : ∀ t : Tree, t.val.pairs = t.pairs
  | .num _ => rfl
  | .pair a b => by simp only [Tree.val, V.pairs, Tree.pairs, tree_pairs a, tree_pairs b]

theorem words_length : envS (frame₀ K e a c bits A).val = numDraws a c A.length + 7 := by
  unfold envS frame₀
  rw [BelowHalf.Frame.start_val]
  change (BelowHalf.Odds.drawS a c A.length bits).val.length + 7 = _
  rw [BelowHalf.Odds.drawS_val, BelowHalf.Odds.length_words]

theorem sw_le {F : BelowHalf.File × GFrame} {S S' : ℕ} {h : Heap} {d : Final.Word} (i : (Sw σ F S).P h d) (l : S ≤ S') : (Sw σ F S').P h d :=
  ⟨i.1, pair_mono (fun _ _ => id) (fun _ _ r => fr_le r l) i.2⟩

theorem input_pairs : ∀ A : List ℤ, (listOf ((A.map some).map cell)).pairs ≤ 2 * A.length
  | [] => le_rfl
  | v :: A => by
    have h := input_pairs A
    simp only [List.map_cons, listOf, Tree.pairs, List.length_cons, cell] at h ⊢
    omega

/-- What the epoch may reach besides what the ledger counts: programs, input, preprocessing, mirror. -/
def baseS (I P : Tree) (n Λ t₀ : ℕ) : ℕ := I.pairs + P.pairs + 2 * n + 3 * t₀ + 4 * Λ + 3
/-- **Pairs in use at any moment.** `t₀`: the steps of preprocessing. -/
noncomputable def roomS (σ : Setting) (I P : Tree) (d n Λ t₀ : ℕ) : ℕ := P.pairs + stepS σ (baseS I P n Λ t₀) (d + 7) Λ

theorem room_play {I P : Tree} (hI : I.val = initV K e a c) (hP : P.val = progV K e a c) (fI : I.Fits L) (fP : P.Fits L) (fB : B < 2 ^ L)
    (ag : Matches σ ⟨L, []⟩) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room (opQ K e a c + C.RangeLIS.BelowHalf.Frame.Layers.startG.room)) (hA : ∀ y ∈ A, |y| ≤ B)
    (start : StartFit σ K e a c bits A) (fit : Fit K e a c (bits.take (numBits a c A.length)) A σ B) (mem : Mem K e a c (bits.take (numBits a c A.length)) A Λ)
    {policy : List ℤ → Op} (fair : Fair A.length B policy) (s : ℕ) :
    let bits₀ := bits.take (numBits a c A.length); let t₀ := initT σ (headN a c A) (startG K e a c bits₀ A).cost
    Play L (bits.map Bool.toNat) [] I P (.num B) (A.map some) policy t₀ (roomS σ I P (numDraws a c A.length) A.length Λ t₀) s (((rangeLisS K e a c).play bits₀ A (polOf policy) s).map (toEv σ)) := by
  intro bits₀ t₀
  obtain ⟨r1, e1, _⟩ := load_spec I #[]
  obtain ⟨r2, e2, _⟩ := load_spec P (I.load #[]).1
  obtain ⟨r3, e3, _⟩ := load_spec (Tree.pair (listOf ((A.map some).map cell)) (.num B)) (P.load (I.load #[]).1).1
  have w0 : Within #[] [] 0 := within_iff.2 ⟨∅, by simp, by simp, fun a ha => by simp at ha⟩
  have w := within_load (Tree.pair (listOf ((A.map some).map cell)) (.num B)) (within_load P (within_load I w0))
  have fA : ∀ y ∈ A, σ.fits y := fun y hy => fit.input y (by have := hA y hy; rw [Int.abs_eq_natAbs] at this; have : y.natAbs ≤ B := (by exact_mod_cast this); omega)
  obtain ⟨h', d, k1, k2, k3⟩ := init_run (B := B) (N := 0 + I.pairs + P.pairs + (Tree.pair (listOf ((A.map some).map cell)) (.num B)).pairs) ag whole slow room fA start (hI ▸ r1.mono (e2.trans e3)) r3
    (w.mono (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto) le_rfl)
  have ip := input_pairs A
  have np : (Tree.pair (listOf ((A.map some).map cell)) (.num B)).pairs ≤ 2 * A.length + 1 := by simp only [Tree.pairs]; omega
  have b0 := (mem [] (by simp)).size
  have m0 : mirS (frame₀ K e a c bits₀ A).val ≤ baseS I P A.length Λ t₀ := by
    have : (frame₀ K e a c bits₀ A).val.mirror.size ≤ Λ := by
      change _ + (frame₀ K e a c bits₀ A).val.mirror.size + _ + _ ≤ Λ at b0
      omega
    unfold mirS baseS; omega
  have sS : baseS I P A.length Λ t₀ ≤ roomS σ I P (numDraws a c A.length) A.length Λ t₀ := by unfold roomS stepS; omega
  have fz : (Tree.num (B : ℤ)).Fits L := (Int.natAbs_natCast B).le.trans_lt fB
  refine ⟨fI, fP, fz, h', d, runs_mono k1 (le_trans ?_ sS), ?_⟩
  · change _ + 3 * t₀ ≤ _
    unfold baseS; omega
  · have rp : Rep h' (P.load (I.load #[]).1).2 (progV K e a c) := hP ▸ r2.mono (e3.trans k2)
    have hd : (Sw σ (stateAt K e a c bits₀ A []) (baseS I P A.length Λ t₀ + gain σ (envS (frame₀ K e a c bits₀ A).val) * (ledgerAt K e a c bits₀ A []).2.now)).P h' d := by
      refine sw_le k3 (le_trans ?_ (Nat.le_add_right _ _))
      change _ + 3 * t₀ ≤ _
      unfold baseS; omega
    have pp : (progV K e a c).pairs = P.pairs := by rw [← hP]; exact tree_pairs P
    have same : (rangeLisS K e a c).play bits₀ A (polOf policy) s = (rangeLisS K e a c).run (polOf policy) s (stateAt K e a c bits₀ A []) [] := by
      rw [← start_state, BelowHalf.Frame.Layers.startG_eq]; rfl
    have run := run_space (S₀ := baseS I P A.length Λ t₀) (D := numDraws a c A.length + 7) ag whole slow (room.mono (Nat.le_add_right _ _)) mem fit words_length.le m0 fair s [] [] h' d
      (fun x hx => absurd hx List.not_mem_nil) rp hd
    rw [pp] at run
    rw [same]
    exact run

end RangeLIS.Machine.BelowRoom
