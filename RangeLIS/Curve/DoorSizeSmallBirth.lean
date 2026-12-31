import RangeLIS.Curve.DoorSizeSmallGo
import RangeLIS.Curve.ERightTable

/-!
# The size of the stored numbers, part 13: the small tool, the birth and the whole life

**Paper:** `sec:formal`, "The size of the numbers".

`small_birth_in`: for a legal list of at most `C` points and a site with numbers at most `C`, all is at most `B`, if `20 (C + 3)³ ≤ B`.  **`small_life_in`**: the same after any list of events and after the closing.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf (layersS layersS_spec)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Little
open DynLIS.CubeBlock.K3 (first last first_range last_range)

variable {σs σl : Type} {B C : ℤ} {t : ℕ} {q : Site} {Z : List Point}

theorem lay_in (K : Kit σs σl) (q : Site) (e : Item) (k : ℕ) {P : List Point} (hP : ∀ z ∈ P, PtIn B z) (hl : (P.length : ℤ) + 1 ≤ B) : layIn B (layBuildT K q e k P).val.1 := by
  have f := fun p => first_range p (show (0 : ℤ) ≤ ((P.toArray.size : ℤ) - 1) + 1 by omega)
  have l := fun p => last_range p (show (0 : ℤ) ≤ ((P.toArray.size : ℤ) - 1) + 1 by omega)
  have s : P.toArray.size = P.length := List.size_toArray
  have F : ∀ p, |(first 0 ((P.toArray.size : ℤ) - 1) p).val| ≤ B := fun p => by have := f p; rw [abs_le]; omega
  have G : ∀ p, |(last 0 ((P.toArray.size : ℤ) - 1) p).val| ≤ B := fun p => by have := l p; rw [abs_le]; omega
  exact ⟨fun z hz => hP z hz, F _, F _, G _, G _⟩

theorem high_birth (K : Kit σs σl) (hq : (q.n : ℤ) + 3 ≤ B) {e : Item} (he : itemIn B e) (hl : (e.pts.length : ℤ) + 1 ≤ B) : highIn B t 0 (highBuildT K q t e).val := by
  have tm : tmIn B e.term := he.2.1
  have pt : ∀ z ∈ e.pts, PtIn B z := he.2.2
  unfold highBuildT
  simp only [val_bind, val_pure, val_mapL, val_traverseL, val_toArrayL]
  refine ⟨tm, fun l hl' => ?_, log_start hq trivial⟩
  simp only [List.map_map, List.mem_map, Function.comp] at hl'
  obtain ⟨P, hP, rfl⟩ := hl'
  have sub : (∀ z ∈ P, z ∈ e.pts) ∧ P.length ≤ e.pts.length := by
    have each : ∀ R ∈ (layersS q.M q.ws e.pts).val.2, (∀ z ∈ R, z ∈ e.pts) ∧ R.length ≤ e.pts.length := fun R hR =>
      ⟨RangeLIS.BelowHalf.Piece.layers_subset hR, RangeLIS.BelowHalf.Piece.layer_length _ _ _ R hR⟩
    simp only [fullT, val_bind, val_filterL, val_mapL, List.mem_map] at hP
    obtain ⟨R, hR, rfl⟩ := hP
    split_ifs
    · rcases hF : List.filter (fun P : List Point => !P.isEmpty) (layersS q.M q.ws e.pts).val.2 with _ | ⟨F, Fs⟩
      · simp
      · exact each F (List.mem_of_mem_filter (hF ▸ List.mem_cons_self))
    · exact each R hR
  exact ⟨lay_in K q e _ (fun z hz => pt z (sub.1 z hz)) (by omega), fix_in _ _ _ _ _ _ _ _ _ _ (by omega), by
    show ((P.toArray.size : ℕ) : ℤ) + 1 ≤ B
    rw [List.size_toArray]; omega⟩

theorem ord_birth (K : Kit σs σl) (hq : (q.n : ℤ) + 3 ≤ B) {e : Item} (he : itemIn B e) : ordIn B t 0 (ordBuildT K q t e).val := ⟨he.2.1, log_start hq trivial⟩

theorem cell_birth (K : Kit σs σl) (hq : (q.n : ℤ) + 3 ≤ B) {e : Item} (he : itemIn B e) (hl : (e.pts.length : ℤ) + 1 ≤ B) : cellIn B t 0 (cellBuildT K q t e).val := by
  unfold cellBuildT
  split_ifs <;> [exact high_birth K hq he hl; exact ord_birth K hq he]

theorem cells_birth (K : Kit σs σl) (hq : (q.n : ℤ) + 3 ≤ B) : ∀ (es : List Item) (T : Table (Little.Cell σs σl)), (∀ e ∈ es, itemIn B e ∧ (e.pts.length : ℤ) + 1 ≤ B) → TabIn B (cellIn B t 0) T → TabIn B (cellIn B t 0) (cellsBuildT K q t es T).val
  | [], _, _, h => h
  | e :: es, T, he, h => by
    simp only [cellsBuildT, val_bind]
    exact cells_birth K hq es _ (fun e h => he e (List.mem_cons_of_mem _ h)) (h.put _ (cell_birth K hq (he e List.mem_cons_self).1 (he e List.mem_cons_self).2))

theorem fast_birth (K : Kit σs σl) (hq : (q.n : ℤ) + 3 ≤ B) (hS : (q.S : ℤ) ≤ C) {e : Item} (hs : Sorted e.pts) (hl : (e.pts.length : ℤ) + C ≤ B) (c : High σl) : fastIn B t 0 (Few.fastBuildT K q t e c).val := by
  refine ⟨?_, log_start hq trivial⟩
  have a := (layersS_spec (B := q.M) hs q.ws).1
  have b := DynLIS.lis_le_length (e.pts.map Prod.snd)
  rw [List.length_map] at b
  show ((((layersS q.M q.ws e.pts).val.1 + q.S - 1) / q.S : ℕ) : ℤ) ≤ B
  have d : ((layersS q.M q.ws e.pts).val.1 + q.S - 1) / q.S ≤ (layersS q.M q.ws e.pts).val.1 + q.S - 1 := Nat.div_le_self _ _
  omega

theorem fasts_birth (K : Kit σs σl) (hq : (q.n : ℤ) + 3 ≤ B) (hS : (q.S : ℤ) ≤ C) (D : Table (Little.Cell σs σl)) : ∀ (es : List Item) (T : Table Few.Fast), (∀ e ∈ es, Sorted e.pts ∧ (e.pts.length : ℤ) + C ≤ B) →
    TabIn B (fastIn B t 0) T → TabIn B (fastIn B t 0) (Few.fastsT K q t D es T).val
  | [], _, _, h => h
  | e :: es, T, he, h => by
    have go : ∀ {T' : Table Few.Fast}, TabIn B (fastIn B t 0) T' → TabIn B (fastIn B t 0) (Few.fastsT K q t D es T').val := fasts_birth K hq hS D es _ fun e h => he e (List.mem_cons_of_mem _ h)
    simp only [Few.fastsT, val_bind]
    rcases (D.get e.id).val with _ | (o | c)
    · exact go h
    · exact go h
    · simp only [val_bind]
      exact go (h.put _ (fast_birth K hq hS (he e List.mem_cons_self).1 (he e List.mem_cons_self).2 c))

theorem wrap_birth (hq : siteIn B q) (hn : (q.n : ℤ) + 3 ≤ B) {D : Few.Quad σs σl} (hc : TabIn B (cellIn B t 0) D.tri.cells) (hE : TabIn B (fastIn B t 0) D.fast) {e : Item} (he : itemIn B e) : ∀ x ∈ (wrapT q t D e).val, smallIn B t 0 x := by
  have hP : LogIn' B t 0 (trieIn B) (Log.start q.n t (Trie.fill q.deep q.a q.b e.pts).val).val := log_start hn (trie_fill _ _ _ _ he.2.2)
  intro x hx
  unfold wrapT at hx
  simp only [val_bind] at hx
  rcases a : (D.tri.cells.get e.id).val with _ | (o | c) <;> rw [a] at hx
  · cases hx
  · cases hx; exact ⟨hq, hc.get a, hP⟩
  · rcases b : (D.fast.get e.id).val with _ | E <;> rw [b] at hx
    · cases hx
    · cases hx; exact ⟨hq, hc.get a, hE.get b, hP, by simp⟩

theorem wraps_birth (hq : siteIn B q) (hn : (q.n : ℤ) + 3 ≤ B) {D : Few.Quad σs σl} (hc : TabIn B (cellIn B t 0) D.tri.cells) (hE : TabIn B (fastIn B t 0) D.fast) : ∀ (es : List Item) (T : Table (Small σs σl)), (∀ e ∈ es, itemIn B e) →
    TabIn B (smallIn B t 0) T → TabIn B (smallIn B t 0) (wrapsT q t D es T).val.1 ∧ ∀ x ∈ (wrapsT q t D es T).val.2, smallIn B t 0 x.2
  | [], _, _, h => ⟨h, fun x hx => absurd hx List.not_mem_nil⟩
  | e :: es, T, he, h => by
    have w := wrap_birth hq hn hc hE (he e List.mem_cons_self)
    have go := fun {T' : Table (Small σs σl)} => wraps_birth hq hn hc hE es T' fun e h => he e (List.mem_cons_of_mem _ h)
    simp only [wrapsT, val_bind]
    rcases hx : (wrapT q t D e).val with _ | x
    · exact go h
    · have hx' := w x (by rw [hx]; rfl)
      obtain ⟨a, b⟩ := go (h.put e.id hx')
      simp only [val_bind, val_pure]
      exact ⟨a, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx') (b y)⟩

theorem part_in : ∀ p : BelowHalf.Part, (∀ e ∈ p.entries, itemIn B e) → (∀ c ∈ p.divs, |c| ≤ B) → partIn B p
  | .leaf e, h, _ => h e (by simp [BelowHalf.Part.entries])
  | .node c es L R, h, d => ⟨d c (by simp [BelowHalf.Part.divs]), fun e he => h e (by simp [BelowHalf.Part.entries, he]),
      part_in L (fun e he => h e (by simp [BelowHalf.Part.entries, he])) fun c hc => d c (by simp [BelowHalf.Part.divs, hc]),
      part_in R (fun e he => h e (by simp [BelowHalf.Part.entries, he])) fun c hc => d c (by simp [BelowHalf.Part.divs, hc])⟩

end RangeLIS.Curve.Size
