import RangeLIS.Machine.RcCount

/-!
# New pairs, and how many cells are needed (no program here)

`pop`: the cells of the first dead pair are free, and the two references in it go over to the registers. `fill`: a new pair in free cells.
`all_near`: if no pair is dead, all pairs with cells are in every closed set that has the words of the registers.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)
open RangeLIS.Machine.Sim (Closed In)

variable {M : Final.Machine} {b : ℕ} {h : Heap} {E E' E₀ : ℕ → ℕ} {g : Place} {f : ℕ} {m : ℕ → ℕ} {x c e : ℕ} {l : List ℕ} {u v w : Word}

namespace Counted

theorem not_mem (k : Counted M b h E g f m) : h.size ∉ g.A := fun hx => by
  obtain ⟨u, v, e, _⟩ := k.pairs _ hx
  simp at e

theorem card (k : Counted M b h E g f m) : g.A.card ≤ g.n := by
  have := Finset.card_le_card_of_injOn (s := g.A) (t := Finset.range g.n) g.ψ (fun a ha => by simpa using k.slot a ha) fun a ha a' ha' e => k.inj a ha a' ha' e
  simpa using this

theorem refs_le (k : Counted M b h E g f m) (x : ℕ) : refs h g.A E x ≤ E x + 2 * g.n := by
  unfold refs
  have : ∑ a ∈ g.A, Rc.kids h a x ≤ ∑ a ∈ g.A, 2 := Finset.sum_le_sum fun a _ => by
    unfold Rc.kids
    split
    · rename_i u v _; have := one_le u x; have := one_le v x; omega
    · omega
  rw [Finset.sum_const, smul_eq_mul] at this
  have := k.card
  omega

/-- The first dead pair is taken apart. -/
theorem pop (k : Counted M b h E g f m) (hd : g.dead = c :: l) : ∃ u v, f = adr b g.ψ c ∧ m f = tag u ∧ m (f + 1) = payOf (adr b g.ψ) u ∧ m (f + 2) = tag v ∧
    m (f + 3) = payOf (adr b g.ψ) v ∧ h[c]? = some (u, v) ∧ c ∈ g.A ∧
    Counted M b h (fun y => E y + one u y + one v y) { g with A := g.A.erase c, dead := l } (m (f + 4)) m := by
  have hc := (k.dead c).1 (by rw [hd]; simp)
  obtain ⟨u, v, e, e0, e1, e2, e3⟩ := k.pairs c hc.1
  have ch := k.chain
  rw [hd] at ch
  obtain ⟨rfl, ch⟩ := ch
  have nd := k.nodup
  rw [hd, List.nodup_cons] at nd
  have kc : ∀ y, Rc.kids h c y = one u y + one v y := fun y => by unfold Rc.kids; rw [e]
  have re : ∀ y, refs h (g.A.erase c) (fun y => E y + one u y + one v y) y = refs h g.A E y := fun y => by
    unfold refs
    rw [← Finset.add_sum_erase _ _ hc.1, kc]
    dsimp only; omega
  have z0 : E c = 0 := by have := hc.2; unfold refs at this; omega
  have zk : ∀ a ∈ g.A, Rc.kids h a c = 0 := by
    have : ∑ a ∈ g.A, Rc.kids h a c = 0 := by have := hc.2; unfold refs at this; omega
    exact Finset.sum_eq_zero_iff.1 this
  refine ⟨u, v, rfl, e0, e1, e2, e3, e, hc.1, ⟨k.low, k.pos, k.tape, fun a ha a' ha' => k.inj a (Finset.mem_of_mem_erase ha) a' (Finset.mem_of_mem_erase ha'),
    fun a ha => k.slot a (Finset.mem_of_mem_erase ha), fun a ha => k.pairs a (Finset.mem_of_mem_erase ha), fun a ha x hx => ?_, fun x hx => ?_, fun a ha hl => ?_, fun a => ?_, nd.2, ch⟩⟩
  · obtain ⟨h1, h2⟩ := k.kids a (Finset.mem_of_mem_erase ha) x hx
    exact ⟨Finset.mem_erase.2 ⟨by rintro rfl; have := zk a (Finset.mem_of_mem_erase ha); omega, h1⟩, h2⟩
  · by_cases k0 : 0 < E x
    · exact Finset.mem_erase.2 ⟨by rintro rfl; omega, k.roots x k0⟩
    · obtain ⟨h1, h2⟩ := k.kids c hc.1 x (by rw [kc]; omega)
      exact Finset.mem_erase.2 ⟨by omega, h1⟩
  · dsimp only at ha hl ⊢
    rw [re]
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ha
    exact k.count a h2 (by rw [hd]; simp [h1, hl])
  · dsimp only
    rw [re, Finset.mem_erase]
    have := k.dead a
    rw [hd, List.mem_cons] at this
    constructor
    · intro ha
      obtain ⟨h1, h2⟩ := this.1 (.inr ha)
      exact ⟨⟨by rintro rfl; exact nd.1 ha, h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact (this.2 ⟨h2, h3⟩).resolve_left h1

end Counted

/-- Five cells from `p` on. -/
def put5 (m : ℕ → ℕ) (p a₀ a₁ a₂ a₃ a₄ : ℕ) : ℕ → ℕ := set (set (set (set (set m p a₀) (p + 1) a₁) (p + 2) a₂) (p + 3) a₃) (p + 4) a₄

theorem put5_ne {m : ℕ → ℕ} {p i a₀ a₁ a₂ a₃ a₄ : ℕ} (h : i < p ∨ p + 5 ≤ i) : put5 m p a₀ a₁ a₂ a₃ a₄ i = m i := by
  unfold put5
  rw [set_ne (by omega), set_ne (by omega), set_ne (by omega), set_ne (by omega), set_ne (by omega)]

theorem put5_eq (m : ℕ → ℕ) (p a₀ a₁ a₂ a₃ a₄ : ℕ) : put5 m p a₀ a₁ a₂ a₃ a₄ p = a₀ ∧ put5 m p a₀ a₁ a₂ a₃ a₄ (p + 1) = a₁ ∧ put5 m p a₀ a₁ a₂ a₃ a₄ (p + 2) = a₂ ∧
    put5 m p a₀ a₁ a₂ a₃ a₄ (p + 3) = a₃ ∧ put5 m p a₀ a₁ a₂ a₃ a₄ (p + 4) = a₄ := by
  simp [put5, set]

/-- The place after the new pair, the next one of the heap machine, got the cells number `e`. -/
def Place.new (g : Place) (z e : ℕ) : Place := { g with ψ := fun a => if a = z then e else g.ψ a, A := insert z g.A }

theorem payOf_congr {f f' : ℕ → ℕ} {w : Word} (h : ∀ a, w = .ptr a → f' a = f a) : payOf f' w = payOf f w := by
  cases w with
  | num z => rfl
  | ptr a => exact h a rfl

/-- **A new pair** in the free cells number `e`. The references in the registers `u`, `v` go over to it. -/
theorem Counted.fill (k : Counted M b h E g f m) (he : ∀ a ∈ g.A, g.ψ a ≠ e) (hn : e < g.n) (h0 : ∀ y, E y = E₀ y + one u y + one v y)
    (h1 : ∀ y, E' y = E₀ y + one (.ptr h.size) y) :
    Counted M b (Final.cons h u v).1 E' (g.new h.size e) f (put5 m (b + 5 * e) (tag u) (payOf (adr b g.ψ) u) (tag v) (payOf (adr b g.ψ) v) 1) := by
  have no := k.not_mem
  have ψ' : ∀ a ∈ g.A, (g.new h.size e).ψ a = g.ψ a := fun a ha => ite_eq_right (by rintro rfl; exact no ha)
  have ψz : (g.new h.size e).ψ h.size = e := ite_eq_left rfl
  have ad : ∀ a ∈ g.A, adr b (g.new h.size e).ψ a = adr b g.ψ a := fun a ha => by unfold adr; rw [ψ' a ha]
  have az : adr b (g.new h.size e).ψ h.size = b + 5 * e := by unfold adr; rw [ψz]
  have get : ∀ a ∈ g.A, (Final.cons h u v).1[a]? = h[a]? := fun a ha => by
    simp only [Final.cons, Array.getElem?_push]; exact ite_eq_right (by rintro rfl; exact no ha)
  have getz : (Final.cons h u v).1[h.size]? = some (u, v) := by simp [Final.cons]
  have ka : ∀ a ∈ g.A, ∀ x, Rc.kids (Final.cons h u v).1 a x = Rc.kids h a x := fun a ha x => by unfold Rc.kids; rw [get a ha]
  have kz : ∀ x, Rc.kids (Final.cons h u v).1 h.size x = one u x + one v x := fun x => by unfold Rc.kids; rw [getz]
  have re : ∀ x, refs (Final.cons h u v).1 (insert h.size g.A) E' x = refs h g.A E x + one (.ptr h.size) x := fun x => by
    unfold refs
    rw [Finset.sum_insert no, kz, Finset.sum_congr rfl fun a ha => ka a ha x, h1, h0]
    omega
  have r0 : refs h g.A E h.size = 0 := by by_contra c; exact no (k.refs_pos (by omega))
  have kid : ∀ x, 0 < one u x + one v x → x ∈ g.A := fun x hx => k.roots x (by rw [h0]; omega)
  have lt : ∀ a ∈ g.A, a < h.size := fun a ha => by
    obtain ⟨_, _, e, _⟩ := k.pairs a ha; exact (Array.getElem?_eq_some_iff.1 e).1
  have far : ∀ a ∈ g.A, ∀ j < 5, put5 m (b + 5 * e) (tag u) (payOf (adr b g.ψ) u) (tag v) (payOf (adr b g.ψ) v) 1 (adr b g.ψ a + j) = m (adr b g.ψ a + j) := fun a ha j hj => put5_ne (by
    have := he a ha
    unfold adr
    omega)
  have words : ∀ w : Word, (∀ x, w = .ptr x → x ∈ g.A) → payOf (adr b (g.new h.size e).ψ) w = payOf (adr b g.ψ) w := fun w hw => payOf_congr fun a ha => ad a (hw a ha)
  have dz : ∀ a, a ∈ g.dead → a ∈ g.A := fun a ha => ((k.dead a).1 ha).1
  refine ⟨k.low, k.pos, fun i z ez => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_, ?_, fun a => ?_, k.nodup, k.chain.congr fun a ha => ⟨ad a (dz a ha), ?_⟩⟩
  · have := (List.getElem?_eq_some_iff.1 ez).1
    have := k.low
    rw [put5_ne (by omega)]; exact k.tape i z ez
  · intro a ha a' ha'
    rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 ha' with rfl | ha'
    · exact fun _ => rfl
    · rw [ψz, ψ' a' ha']; exact fun q => absurd q.symm (he a' ha')
    · rw [ψz, ψ' a ha]; exact fun q => absurd q (he a ha)
    · rw [ψ' a ha, ψ' a' ha']; exact k.inj a ha a' ha'
  · intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [ψz]; exact hn
    · rw [ψ' a ha]; exact k.slot a ha
  · intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · obtain ⟨p0, p1, p2, p3, _⟩ := put5_eq m (b + 5 * e) (tag u) (payOf (adr b g.ψ) u) (tag v) (payOf (adr b g.ψ) v) 1
      refine ⟨u, v, getz, ?_⟩
      rw [az, words u fun x hx => kid x (by have := one_pos.2 hx; omega), words v fun x hx => kid x (by have := one_pos.2 hx; omega)]
      exact ⟨p0, p1, p2, p3⟩
    · obtain ⟨u', v', q, q0, q1, q2, q3⟩ := k.pairs a ha
      obtain ⟨ku, kv⟩ := k.kid_mem ha q
      refine ⟨u', v', (get a ha).trans q, ?_⟩
      rw [ad a ha, words u' fun x hx => (ku x hx).1, words v' fun x hx => (kv x hx).1]
      exact ⟨(far a ha 0 (by norm_num)).trans q0, (far a ha 1 (by norm_num)).trans q1, (far a ha 2 (by norm_num)).trans q2, (far a ha 3 (by norm_num)).trans q3⟩
  · intro a ha x hx
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [kz] at hx
      have := kid x hx
      exact ⟨Finset.mem_insert_of_mem this, lt x this⟩
    · rw [ka a ha] at hx
      obtain ⟨p, q⟩ := k.kids a ha x hx
      exact ⟨Finset.mem_insert_of_mem p, q⟩
  · by_cases q : x = h.size
    · exact q ▸ Finset.mem_insert_self _ _
    · rw [h1, one_ptr, ite_eq_right q] at hx
      exact Finset.mem_insert_of_mem (k.roots x (by rw [h0]; omega))
  · intro a ha hl
    change _ = refs _ (insert h.size g.A) _ _
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [az, re, r0, one_ptr, ite_eq_left rfl]
      exact (put5_eq m _ _ _ _ _ _).2.2.2.2
    · rw [ad a ha, far a ha 4 (by norm_num), re, one_ptr, ite_eq_right (by rintro rfl; exact no ha)]
      exact k.count a ha hl
  · change a ∈ g.dead ↔ a ∈ insert h.size g.A ∧ refs _ (insert h.size g.A) _ _ = 0
    rw [k.dead a, re, one_ptr, Finset.mem_insert]
    constructor
    · rintro ⟨p, q⟩; exact ⟨.inr p, by rw [ite_eq_right (by rintro rfl; exact no p)]; omega⟩
    · rintro ⟨p | p, q⟩
      · rw [ite_eq_left p] at q; omega
      · exact ⟨p, by omega⟩
  · rw [ad a (dz a ha), far a (dz a ha) 4 (by norm_num)]

/-- One more five of cells. -/
theorem Counted.fresh (k : Counted M b h E g f m) : Counted M b h E { g with n := g.n + 1 } f m :=
  ⟨k.low, k.pos, k.tape, k.inj, fun a ha => (k.slot a ha).trans (Nat.lt_succ_self _), k.pairs, k.kids, k.roots, k.count, k.dead, k.nodup, k.chain⟩

/-- **Space.** If no pair is dead, then every pair with cells can be reached. -/
theorem Counted.all_near (k : Counted M b h E g f m) (hd : g.dead = []) {F : Finset ℕ} (cl : Closed F h) (ro : ∀ x, 0 < E x → x ∈ F) : g.A ⊆ F := by
  have lt : ∀ a ∈ g.A, a < h.size := fun a ha => by
    obtain ⟨_, _, e, _⟩ := k.pairs a ha; exact (Array.getElem?_eq_some_iff.1 e).1
  have key : ∀ n, ∀ a ∈ g.A, h.size - a ≤ n → a ∈ F := by
    intro n
    induction n with
    | zero => intro a ha le; have := lt a ha; omega
    | succ n ih =>
      intro a ha le
      have : ¬ refs h g.A E a = 0 := fun z => by have := (k.dead a).2 ⟨ha, z⟩; rw [hd] at this; simp at this
      by_cases r : 0 < E a
      · exact ro a r
      · have : ∑ c ∈ g.A, Rc.kids h c a ≠ 0 := by unfold refs at this; omega
        obtain ⟨c, hc, kc⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
        obtain ⟨u, v, e, _⟩ := k.pairs c hc
        have h1 := (k.kids c hc a (by omega)).2
        have h2 := ih c hc (by have := lt c hc; omega)
        have : u = .ptr a ∨ v = .ptr a := by
          unfold Rc.kids at kc
          rw [e] at kc
          dsimp only at kc
          by_cases q : 0 < one u a
          · exact .inl (one_pos.1 q)
          · exact .inr (one_pos.1 (by omega))
        exact cl c h2 _ e a this
  exact fun a ha => key _ a ha le_rfl

end RangeLIS.Ram.Rc
