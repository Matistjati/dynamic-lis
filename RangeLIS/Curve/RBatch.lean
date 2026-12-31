import RangeLIS.Curve.RDefs

/-!
# One depth at a time: the search `batchT` is right, and its price

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.

`Inv d L`: what is known of a list `L` of tasks with `d` depths to go.  `Fits`: a turn of a task is right.  `batch_ok`: then all answers are right.  `batch_cost`: if on every list one turn costs at most `C`, the list has at most `N` tasks and the answers given at once have at most `Z` members together,
then `d` depths cost at most `d (C + 3 N + 3) + d² Z + 1`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

variable {α β γ δ : Type}

/-- The tasks of the next depth. -/
def kids : List (Turn α β γ) → List α
  | [] => []
  | .done _ :: R => kids R
  | .split x y _ :: R => x :: y :: kids R

theorem kidsT_spec : ∀ R : List (Turn α β γ), (kidsT R).val = kids R ∧ (kidsT R).cost = R.length + 1
  | [] => ⟨rfl, rfl⟩
  | .done _ :: R => by
    obtain ⟨h1, h2⟩ := kidsT_spec R
    exact ⟨by simp only [kidsT, val_bind, kids, h1], by simp only [kidsT, cost_bind, cost_tick, List.length_cons, h2]; omega⟩
  | .split _ _ _ :: R => by
    obtain ⟨h1, h2⟩ := kidsT_spec R
    exact ⟨by simp only [kidsT, val_bind, val_pure, kids, h1], by simp only [kidsT, cost_bind, cost_tick, cost_pure, List.length_cons, h2]; omega⟩

/-- A sum over the next tasks, when a task that is split gives at most its own share. -/
theorem kids_sum (f : α → ℕ) (g : Turn α β γ → ℕ) (h : ∀ x y c, f x + f y ≤ g (.split x y c)) :
    ∀ R : List (Turn α β γ), ((kids R).map f).sum ≤ (R.map g).sum
  | [] => le_rfl
  | .done _ :: R => by
    have := kids_sum f g h R
    simp only [kids, List.map_cons, List.sum_cons]; omega
  | .split x y c :: R => by
    have := kids_sum f g h R
    have := h x y c
    simp only [kids, List.map_cons, List.sum_cons]; omega

/-- Is the task split? -/
def Turn.isSplit : Turn α β γ → Bool
  | .done _ => false
  | .split _ _ _ => true

theorem kids_length : ∀ R : List (Turn α β γ), (kids R).length = 2 * R.countP Turn.isSplit
  | [] => rfl
  | .done _ :: R => by simp [kids, kids_length R, Turn.isSplit]
  | .split _ _ _ :: R => by
    rw [List.countP_cons_of_pos rfl, kids, List.length_cons, List.length_cons, kids_length R]; omega

theorem mem_kids {z : α} : ∀ {R : List (Turn α β γ)}, z ∈ kids R → ∃ x y c, Turn.split x y c ∈ R ∧ (z = x ∨ z = y)
  | [], h => by simp [kids] at h
  | .done _ :: R, h => by
    obtain ⟨x, y, c, h1, h2⟩ := mem_kids (R := R) h
    exact ⟨x, y, c, List.mem_cons_of_mem _ h1, h2⟩
  | .split x y c :: R, h => by
    simp only [kids, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨x, y, c, List.mem_cons_self, Or.inl h⟩
    · exact ⟨x, y, c, List.mem_cons_self, Or.inr h⟩
    · obtain ⟨x, y, c, h1, h2⟩ := mem_kids (R := R) h
      exact ⟨x, y, c, List.mem_cons_of_mem _ h1, h2⟩

/-- **The next tasks are in order if the tasks are**: `rel` holds for the parts of a split task, for its two parts, and passes to the parts. -/
theorem kids_pairwise {rel : α → α → Prop} {L : List α} {R : List (Turn α β γ)} (hL : L.Pairwise rel)
    (hF : List.Forall₂ (fun a t => ∀ x y c, t = Turn.split x y c → rel x y ∧ (∀ z, rel z a → rel z x ∧ rel z y) ∧ ∀ z, rel a z → rel x z ∧ rel y z) L R) :
    (kids R).Pairwise rel := by
  have key : ∀ {L : List α} {R : List (Turn α β γ)},
      List.Forall₂ (fun a t => ∀ x y c, t = Turn.split x y c → rel x y ∧ (∀ z, rel z a → rel z x ∧ rel z y) ∧ ∀ z, rel a z → rel x z ∧ rel y z) L R →
      ∀ z, (∀ a ∈ L, rel z a) → ∀ w ∈ kids R, rel z w := by
    intro L R h
    induction h with
    | nil => intro z _ w hw; simp [kids] at hw
    | @cons a t L R h _ ih =>
      intro z hz w hw
      have ih' := ih z fun a ha => hz a (List.mem_cons_of_mem _ ha)
      cases t with
      | done b => exact ih' w hw
      | split x y c =>
        have := (h x y c rfl).2.1 z (hz a List.mem_cons_self)
        simp only [kids, List.mem_cons] at hw
        rcases hw with rfl | rfl | hw
        · exact this.1
        · exact this.2
        · exact ih' w hw
  induction hF with
  | nil => exact List.Pairwise.nil
  | @cons a t L R h hF ih =>
    rw [List.pairwise_cons] at hL
    cases t with
    | done b => exact ih hL.2
    | split x y c =>
      obtain ⟨h1, -, h3⟩ := h x y c rfl
      have hx := key hF x fun z hz => (h3 z (hL.1 z hz)).1
      have hy := key hF y fun z hz => (h3 z (hL.1 z hz)).2
      simp only [kids, List.pairwise_cons, List.mem_cons]
      exact ⟨fun z hz => by rcases hz with rfl | hz; exacts [h1, hx z hz], hy, ih hL.2⟩

/-! ### The answers -/

/-- The turn `t` of the task `a` is right. -/
def Fits (Ok : α → β → Prop) (glue : γ → β → β → Steps β) (a : α) : Turn α β γ → Prop
  | .done b => Ok a b
  | .split x y g => ∀ b b', Ok x b → Ok y b' → Ok a (glue g b b').val

theorem joinT_ok {Ok : α → β → Prop} {glue : γ → β → β → Steps β} {L : List α} {R : List (Turn α β γ)} (h : List.Forall₂ (Fits Ok glue) L R) :
    ∀ {A : List β}, List.Forall₂ Ok (kids R) A → List.Forall₂ Ok L (joinT glue R A).val := by
  induction h with
  | nil => intro A _; exact List.Forall₂.nil
  | @cons a t L R h _ ih =>
    intro A hA
    cases t with
    | done b => exact List.Forall₂.cons h (ih hA)
    | split x y g =>
      simp only [kids] at hA
      obtain _ | ⟨hx, _ | ⟨hy, hA⟩⟩ := hA
      exact List.Forall₂.cons (h _ _ hx hy) (ih hA)

theorem batch_ok {turn : List α → Steps (List (Turn α β γ))} {glue : γ → β → β → Steps β} {Ok : α → β → Prop} {Inv : ℕ → List α → Prop}
    (h0 : ∀ L, Inv 0 L → L = []) (hs : ∀ d L, L ≠ [] → Inv (d + 1) L → List.Forall₂ (Fits Ok glue) L (turn L).val ∧ Inv d (kids (turn L).val)) :
    ∀ d L, Inv d L → List.Forall₂ Ok L (batchT turn glue d L).val
  | 0, L, h => by rw [h0 L h]; exact List.Forall₂.nil
  | d + 1, [], _ => List.Forall₂.nil
  | d + 1, a :: L, h => by
    obtain ⟨h1, h2⟩ := hs d _ (List.cons_ne_nil a L) h
    simp only [batchT, val_bind, (kidsT_spec _).1]
    exact joinT_ok h1 (batch_ok h0 hs d _ h2)

/-! ### The price, for answers that are lists -/

/-- The number of members of all lists. -/
def tot (A : List (List δ)) : ℕ := (A.map List.length).sum

/-- The members of the answers that are given at once. -/
def own (R : List (Turn α (List δ) γ)) : ℕ := (R.map fun t => match t with | .done b => b.length | .split _ _ _ => 0).sum

theorem joinT_size : ∀ (R : List (Turn α (List δ) γ)) (A : List (List δ)), let r := joinT (fun _ => appendL) R A
    tot r.val ≤ own R + tot A ∧ r.cost ≤ 2 * R.length + 1 + tot A
  | [], A => by simp [joinT, tot, own]
  | .done b :: R, A => by
    obtain ⟨h1, h2⟩ := joinT_size R A
    simp only [tot, own] at h1 h2
    simp only [joinT, val_bind, val_pure, cost_bind, cost_pure, cost_tick, tot, own, List.map_cons, List.sum_cons, List.length_cons]
    omega
  | .split x y g :: R, b :: b' :: A => by
    obtain ⟨h1, h2⟩ := joinT_size R A
    simp only [tot, own] at h1 h2
    simp only [joinT, val_bind, val_pure, cost_bind, cost_pure, cost_tick, val_appendL, cost_appendL, List.length_append, tot, own, List.map_cons, List.sum_cons,
      List.length_cons]
    omega
  | .split x y g :: R, [b] => by simp [joinT, tot]; omega
  | .split x y g :: R, [] => by simp [joinT, tot]

theorem batch_cost {turn : List α → Steps (List (Turn α (List δ) γ))} {Inv : ℕ → List α → Prop} {C N Z : ℕ}
    (hs : ∀ d L, L ≠ [] → Inv (d + 1) L → ((turn L).cost ≤ C ∧ (turn L).val.length ≤ N ∧ own (turn L).val ≤ Z) ∧ Inv d (kids (turn L).val)) :
    ∀ d L, Inv d L → let r := batchT turn (fun _ => appendL) d L
      tot r.val ≤ d * Z ∧ r.cost ≤ d * (C + 3 * N + 3) + d * d * Z + 1
  | 0, L, _ => by simp [batchT, tot]
  | d + 1, [], _ => by simp [batchT, tot]
  | d + 1, a :: L, h => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hs d _ (List.cons_ne_nil a L) h
    obtain ⟨h5, h6⟩ := batch_cost hs d _ h4
    obtain ⟨h7, h8⟩ := kidsT_spec (turn (a :: L)).val
    obtain ⟨h9, h10⟩ := joinT_size (turn (a :: L)).val (batchT turn (fun _ => appendL) d (kids (turn (a :: L)).val)).val
    simp only [batchT, val_bind, cost_bind, cost_tick, h7, h8]
    refine ⟨h9.trans ?_, ?_⟩
    · have : (d + 1) * Z = d * Z + Z := by ring
      omega
    · have e1 : (d + 1) * (C + 3 * N + 3) = d * (C + 3 * N + 3) + (C + 3 * N + 3) := by ring
      have e2 : (d + 1) * (d + 1) * Z = d * d * Z + d * Z + (d * Z + Z) := by ring
      omega

/-! ### Halving an interval -/

/-- `d + 1` depths are enough for `2 ^ d` places. -/
theorem halve {l r : ℤ} {d : ℕ} (h : l < r) (hd : 2 * (r - l) + 2 ≤ 2 ^ (d + 1)) :
    2 * ((l + r) / 2 - l) + 2 ≤ 2 ^ d ∧ 2 * (r - ((l + r) / 2 + 1)) + 2 ≤ 2 ^ d := by
  cases d with
  | zero => norm_num at hd; omega
  | succ d =>
    have : (2 : ℤ) ^ (d + 1 + 1) = 4 * 2 ^ d := by ring
    have : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    omega

end RangeLIS.Curve
