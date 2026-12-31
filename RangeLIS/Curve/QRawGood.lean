import RangeLIS.Curve.QRawTerms
import RangeLIS.Curve.RStripe

/-!
# The raw test of a group: the theorem

**Paper:** `lem:dates`.

`raws_good`: the list of the touched terms is right for the factor without the retired regions.  `raws_fails`, `raws_allow`: its flags and its allowance.  `groupTestGood`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)
open Steps

variable {ι : Type} {G : History} {w κ φ q n u t : ℕ} {PC : Term → ℕ} {Q : Services} {serve : Term → Steps (TermS ι)} {f : Factor} {lay : ι → Layer}

theorem boxS_feas {b : Box} {x j : ℤ} : (boxS b).Feas x j ↔ b.Has x j := full_feas

theorem mem_all {R : RawS ι} : (∀ z, z ∈ R.usual ↔ TermS.usual z ∈ R.all) ∧ ∀ h, h ∈ R.high ↔ TermS.high h ∈ R.all := by
  constructor <;> intro z <;> simp [RawS.all]

/-- The allowance of a listed service. -/
noncomputable def duesOf (G : History) (u t κ : ℕ) (PC : Term → ℕ) (b : Box) : ℕ := dues κ (onBox G u t PC b) (G.count b u t)

theorem raws_good (h : G.Good w) (hut : u ≤ t) (hB : Between f G u t) {R : RawS ι} {Cs : List Term} (hn : (Cs.map Term.name).Nodup) (hC : ∀ C, C ∈ Cs ↔ Lasting G u t C)
    (hs : ∀ C, Lasting G u t C → TermOk f lay κ φ q C (PC C) (G.count C.dom u t) (serve C).val) (hR : R.all.Perm (Cs.map fun C => (serve C).val))
    (hq : ∀ x j, G.d ≤ x → x ≤ j → j ≤ G.e → (∀ C ∈ Cs, ¬ C.dom.Owns x j) → ¬ G.Lost u t x j → G.T t x j = G.T u x j) :
    R.Good (f.less (G.lost u t)) lay κ q (fun z => φ * G.count z.box u t) (fun z => duesOf G u t κ PC z.box) (fun h => φ * G.count h.box u t) (fun h => G.count h.box u t) (fun h => duesOf G u t κ PC h.box) := by
  have gain : ∀ x j, f.F x j → f.gain x j = G.T t x j - G.T u x j := fun x j hF => by unfold Factor.gain; rw [hB.first x j hF, hB.last x j hF]
  have mem : ∀ z ∈ R.all, ∃ C, Lasting G u t C ∧ (serve C).val = z := fun z hz => by
    obtain ⟨C, h1, h2⟩ := List.mem_map.1 (hR.mem_iff.1 hz); exact ⟨C, (hC C).1 h1, h2⟩
  have owns : ∀ {C : Term} {x j : ℤ}, C.dom.Has x j → f.F x j → C.dom.Owns x j := fun h1 h2 => ⟨h1, ((hB.dom _ _).1 h2).2.1⟩
  have same : ∀ {C : Term} {x j : ℤ}, Lasting G u t C → C.dom.Has x j → f.F x j → (f.less (G.lost u t)).gain x j = f.gain x j := fun hl h1 h2 => by
    rw [less_gain, lasting_lost h hl (owns h1 h2), sub_zero]
  have usual : ∀ z ∈ R.usual, ∃ C, Lasting G u t C ∧ TermOk f lay κ φ q C (PC C) (G.count C.dom u t) (TermS.usual z : TermS ι) := fun z hz => by
    obtain ⟨C, h1, h2⟩ := mem _ (mem_all.1 z |>.1 hz); exact ⟨C, h1, h2 ▸ hs C h1⟩
  have high : ∀ z ∈ R.high, ∃ C, Lasting G u t C ∧ TermOk f lay κ φ q C (PC C) (G.count C.dom u t) (TermS.high z) := fun z hz => by
    obtain ⟨C, h1, h2⟩ := mem _ (mem_all.2 z |>.1 hz); exact ⟨C, h1, h2 ▸ hs C h1⟩
  refine ⟨fun x j hF h1 h2 => ?_, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz s => ?_, fun z hz => ?_⟩
  · -- a pair in no listed term
    have hF' := (hB.dom x j).1 hF
    rw [less_gain, gain x j hF]
    by_cases hl : G.Lost u t x j
    · rw [show G.lost u t x j = G.T t x j - G.T u x j from if_pos hl, sub_self]
    · rw [show G.lost u t x j = 0 from if_neg hl, hq x j hF'.1 hF'.2.1 hF'.2.2 (fun C hC' ho => ?_) hl]; · ring
      have h3 := (hC C).1 hC'
      have h4 := hs C h3
      have h5 : (serve C).val ∈ R.all := hR.mem_iff.2 (List.mem_map_of_mem hC')
      generalize (serve C).val = z at h4 h5
      cases z with
      | usual z => exact h1 z ((mem_all.1 z).2 h5) (h4.1 ▸ ho.1)
      | high z => exact h2 z ((mem_all.2 z).2 h5) (h4.1 ▸ ho.1)
  · -- one pair is in one term
    have e : R.usual.map UsualS.box ++ R.high.map HighS.box = R.all.map TermS.box := by simp [RawS.all, List.map_map, Function.comp_def, TermS.box]
    rw [e]
    refine (hR.map TermS.box).symm.pairwise ?_ fun h1 x j hF h2 h3 => h1 x j hF h3 h2
    rw [List.map_map, List.pairwise_map]
    refine (List.pairwise_map.1 (List.nodup_iff_pairwise_ne.1 hn)).imp_of_mem fun {C C'} h1 h2 hne x j hF h3 h4 => hne ?_
    have l1 := (hC C).1 h1; have l2 := (hC C').1 h2
    simp only [Function.comp, termOk_box (hs _ l1), termOk_box (hs _ l2)] at h3 h4
    rw [lasting_same h l1 l2 (owns h3 hF) (owns h4 hF)]
  · obtain ⟨C, h1, h2, h3⟩ := usual z hz
    simp only [duesOf, h2, onBox_eq h PC h1]
    refine h3.congr fun x j hx => ?_
    unfold onF
    by_cases hF : f.F x j
    · rw [if_pos hF, if_pos (show (f.less _).F x j from hF), same h1 (boxS_feas.1 hx) hF]
    · rw [if_neg hF, if_neg (show ¬ (f.less _).F x j from hF)]
  · obtain ⟨C, h1, h2, h3, -⟩ := high z hz
    exact Cell.Good.agree (f := f) (fun _ _ => Iff.rfl) (fun d x j hx => less_at (lasting_lost h h1 (owns (h2 ▸ hx) (h3.1.full x j hx))) d) h3.1
  · obtain ⟨C, h1, h2, h3, -⟩ := high z hz; exact h3.2
  · obtain ⟨C, h1, h2, h3, h4, -⟩ := high z hz; exact fun l hl => (h4 l hl).1
  · obtain ⟨C, h1, h2, h3, h4, -⟩ := high z hz
    simp only [duesOf, h2, onBox_eq h PC h1]
    intro l hl
    have := (h4 l hl).2
    simpa only [h2] using this
  · obtain ⟨C, h1, h2, h3, -, h5⟩ := high z hz
    obtain ⟨h6, h7⟩ := h5 s
    simp only [duesOf, h2, onBox_eq h PC h1]
    have hf : ∀ x j, z.box.Has x j → (f.less (G.lost u t)).gain x j = f.gain x j := fun x j hx => same h1 (h2 ▸ hx) (h3.1.full x j hx)
    have hp := (lasting_proper h h1).1.1
    rw [← h2] at hp
    simp only [h2] at h6 hf hp ⊢
    refine ⟨⟨runs_agree (fun x a b => hf _ _ ⟨⟨a, b⟩, ?_⟩) h6.1, runs_agree (fun j a b => hf _ _ ⟨?_, a, b⟩) h6.2⟩, h7⟩ <;> cases s <;> simp <;> omega
  · obtain ⟨C, h1, h2, h3, -⟩ := high z hz
    refine (h.piece_masks z.box hut).1.congr fun x j hx => ?_
    have hx' := boxS_feas.1 hx
    have hF := h3.1.full x j hx'
    rw [same h1 (h2 ▸ hx') hF, gain x j hF]

end RangeLIS.Curve
