import RangeLIS.PaperText.SweepStart

/-!
# Only records of the list are written

`AllR V`: all records of a tree have the property `V`.  Every program keeps it, and writes only records with `V`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {V : ℤ → Prop}

def allZ (V : ℤ → Prop) (l : List ℤ) : Prop := ∀ z ∈ l, V z

def AllR (V : ℤ → Prop) : (i : ℕ) → T i → Prop
  | 0, l => allZ V l
  | i + 1, x => ∀ y ∈ Nd.sl x, AllR V i y

theorem allR_iff : ∀ {i : ℕ} {x : T i}, AllR V i x ↔ ∀ z ∈ recs i x, V z := by
  intro i
  induction i with
  | zero => intro x; exact Iff.rfl
  | succ i ih =>
    intro x
    show (∀ y ∈ Nd.sl x, AllR V i y) ↔ ∀ z ∈ (Nd.sl x).flatMap (recs i), V z
    simp only [ih, List.mem_flatMap]
    exact ⟨fun h z ⟨y, a, b⟩ => h y a z b, fun h y a z b => h z ⟨y, a, b⟩⟩

/-- All contents that are written are records with `V`, or nothing. -/
def Wr (V : ℤ → Prop) (ws : Moves) : Prop := ∀ m ∈ ws, ∀ z, m.2 = some z → V z

theorem Wr.nil : Wr V [] := fun _ h => by cases h
theorem Wr.app {u v : Moves} (h : Wr V u) (h' : Wr V v) : Wr V (u ++ v) := fun m hm => (List.mem_append.1 hm).elim (h m) (h' m)

theorem wrS_wr : ∀ (s : List (Option ℤ)) (off : ℕ), (∀ z, some z ∈ s → V z) → Wr V (wrS off s).val
  | [], _, _ => Wr.nil
  | c :: s, off, h => fun m hm z hz => by
    rcases List.mem_cons.1 (show m ∈ (off, c) :: (wrS (off + 1) s).val from hm) with rfl | hm
    · exact h z (by have : c = some z := hz; simp [this])
    · exact wrS_wr s (off + 1) (fun z hz => h z (List.mem_cons_of_mem _ hz)) m hm z hz

theorem pageS_wr {P : ℕ} {l : List ℤ} (off : ℕ) (h : ∀ z ∈ l, V z) : Wr V (pageS P off l).val :=
  wrS_wr _ off fun z hz => by simpa using h z (by simpa using hz)

theorem atL_wr {β γ : Type} {f : β → ℕ → Steps (β × γ)} {s : ℕ} {e : γ} (Pr : β → Prop) (Po : γ → Prop) (he : Po e) (h : ∀ y, Pr y → ∀ off, Po (f y off).val.2) :
    ∀ (l : List β) (off j : ℕ), (∀ y ∈ l, Pr y) → Po (atL f s e off j l).val.2
  | [], _, _, _ => by simpa [atL] using he
  | y :: _, off, 0, hl => h y (hl y List.mem_cons_self) off
  | _ :: l, off, j + 1, hl => atL_wr Pr Po he h l (off + s) j fun y hy => hl y (List.mem_cons_of_mem _ hy)

theorem fresh_wr (d : Bool) : ∀ {i : ℕ} {x : T i}, AllR V i x → AllR V i (fresh p d i x).val := by
  intro i
  induction i with
  | zero => intro x h; exact h
  | succ i ih => intro x h; exact (atL_all (f := fun y _ => do let y ← fresh p d i y; return (y, ())) (s := 0) (e := ()) (AllR V i) (fun y hy _ => ih hy) (Nd.sl x) 0 (ab d p.K 0) h).1

theorem adv_wr {i : ℕ} {x : Nd (T i)} (h : AllR V (i + 1) x) : AllR V (i + 1) (adv p x).val := by
  by_cases q : x.g = p.F i
  · simp only [adv, val_bind, FS_val, if_pos q]
    exact (atL_all (f := fun y _ => do let y ← fresh p x.d i y; return (y, ())) (s := 0) (e := ()) (AllR V i) (fun y hy _ => fresh_wr x.d hy) x.sl 0 (ab x.d p.K (x.m + 1)) h).1
  · simp only [adv, val_bind, FS_val, if_neg q]; exact h

theorem put_wr (d : Bool) {v : ℤ} (hv : V v) : ∀ {i : ℕ} {x : T i}, AllR V i x → ∀ off, AllR V i (put p d v i x off).val.1 ∧ Wr V (put p d v i x off).val.2 := by
  intro i
  induction i with
  | zero =>
    intro x h off
    have key : ∀ l : List ℤ, (∀ z ∈ l, V z) → (∀ z ∈ ext d l v, V z) := fun l h z hz => by
      cases d <;> simp [ext] at hz <;> rcases hz with hz | hz <;> first | exact h z hz | exact hz ▸ hv
    have e : (put p d v 0 x off).val = ((ext d x v : List ℤ), (pageS p.P off (ext d x v)).val) := by cases d <;> rfl
    rw [e]; exact ⟨key x h, pageS_wr off (key x h)⟩
  | succ i ih =>
    intro x h off
    have a := adv_wr (p := p) h
    simp only [put, val_bind, szS_val]
    exact ⟨(atL_all (AllR V i) (fun y hy off => (ih hy off).1) _ _ _ a).1, atL_wr (AllR V i) (Wr V) Wr.nil (fun y hy off => (ih hy off).2) _ _ _ a⟩

theorem sub_wr (h0 : V 0) {o : Option ℤ} (ho : ∀ v, o = some v → V v) : ∀ {i : ℕ} {x : T i} {q : ℕ}, AllR V i x → ∀ off,
    AllR V i (sub p o i x q off).val.1 ∧ V (sub p o i x q off).val.2.1 ∧ Wr V (sub p o i x q off).val.2.2 := by
  intro i
  induction i with
  | zero =>
    intro x q h off
    have key : ∀ l : List ℤ, (∀ z ∈ l, V z) → allZ V (sub p o 0 l q off).val.1 ∧ V (sub p o 0 l q off).val.2.1 ∧ Wr V (sub p o 0 l q off).val.2.2 := fun l h => by
      rcases hd : l.drop q with _ | ⟨y, b⟩
      · have e : (sub p o 0 l q off).val = (l, 0, []) := by simp only [sub, val_bind, val_dropL, hd]; rfl
        rw [e]; exact ⟨h, h0, Wr.nil⟩
      · have e : (sub p o 0 l q off).val = ((l.take q ++ (o.toList ++ b) : List ℤ), y, (pageS p.P off (l.take q ++ (o.toList ++ b))).val) := by
          simp only [sub, val_bind, val_takeL, val_dropL, hd, val_appendL]; rfl
        have hb : ∀ z ∈ y :: b, V z := fun z hz => h z (List.mem_of_mem_drop (hd ▸ hz))
        have hl : ∀ z ∈ l.take q ++ (o.toList ++ b), V z := fun z hz => by
          rcases List.mem_append.1 hz with hz | hz
          · exact h z (List.mem_of_mem_take hz)
          · rcases List.mem_append.1 hz with hz | hz
            · exact ho z (by simpa using hz)
            · exact hb z (List.mem_cons_of_mem _ hz)
        rw [e]; exact ⟨hl, hb y List.mem_cons_self, pageS_wr off hl⟩
    exact key x h
  | succ i ih =>
    intro x q h off
    simp only [sub, val_bind, szS_val]
    obtain ⟨a, b⟩ := atL_wr (f := fun y off => sub p o i y (rankL (Nd.sl x) q).val.2 off) (s := p.sz i) (e := (0, [])) (AllR V i) (fun w : ℤ × Moves => V w.1 ∧ Wr V w.2) ⟨h0, Wr.nil⟩ (fun y hy off => (ih hy off).2) (Nd.sl x) off (rankL (Nd.sl x) q).val.1 h
    exact ⟨(atL_all (AllR V i) (fun y hy off => (ih hy off).1) _ _ _ h).1, a, b⟩

theorem move_wr (h0 : V 0) {i : ℕ} {x : Nd (T i)} (h : AllR V (i + 1) x) (off : ℕ) : AllR V (i + 1) (move p x off).val.1 ∧ Wr V (move p x off).val.2 := by
  rcases ho : (seekS x.d (x.m + 1) x.sl).val with _ | j
  · rw [move_none off ho]; exact ⟨h, Wr.nil⟩
  · have a := adv_wr (p := p) h
    simp only [move, val_bind, ho, szS_val]
    generalize (adv p x).val = x1 at a
    have no : ∀ v : ℤ, none = some v → V v := fun _ h => by cases h
    have b1 := atL_all (f := fun y off => do let n ← cntS i y; sub p none i y (if x1.d then 0 else n - 1) off) (s := p.sz i) (e := (0, [])) (AllR V i) (fun y hy off => (sub_wr h0 no hy off).1) x1.sl off (ab x1.d p.K j) a
    have b2 := atL_wr (f := fun y off => do let n ← cntS i y; sub p none i y (if x1.d then 0 else n - 1) off) (s := p.sz i) (e := (0, [])) (AllR V i) (fun w : ℤ × Moves => V w.1 ∧ Wr V w.2) ⟨h0, Wr.nil⟩ (fun y hy off => (sub_wr h0 no hy off).2) x1.sl off (ab x1.d p.K j) a
    exact ⟨(atL_all (AllR V i) (fun y hy off => (put_wr _ b2.1 hy off).1) _ _ _ b1.1).1, b2.2.app (atL_wr (AllR V i) (Wr V) Wr.nil (fun y hy off => (put_wr _ b2.1 hy off).2) _ _ _ b1.1)⟩

theorem loop_wr (h0 : V 0) {i : ℕ} (off : ℕ) : ∀ (t : ℕ) {x : Nd (T i)}, AllR V (i + 1) x → AllR V (i + 1) (loop p off t x).val.1 ∧ Wr V (loop p off t x).val.2
  | 0, x, h => ⟨h, Wr.nil⟩
  | t + 1, x, h => by
    by_cases c : x.sw = true
    · obtain ⟨a, b⟩ := move_wr (p := p) h0 h off
      obtain ⟨a', b'⟩ := loop_wr h0 off t a
      simp only [loop, val_bind, if_pos c]; exact ⟨a', b.app b'⟩
    · simp only [loop, val_bind, if_neg c]; exact ⟨h, Wr.nil⟩

theorem flip_wr {i : ℕ} {x : Nd (T i)} (h : AllR V (i + 1) x) : AllR V (i + 1) (flip p x).val :=
  (atL_all (f := fun y _ => do let y ← fresh p (!x.d) i y; return (y, ())) (s := 0) (e := ()) (AllR V i) (fun y hy _ => fresh_wr (!x.d) hy) x.sl 0 (ab (!x.d) p.K 0) h).1

theorem ins_wr (h0 : V 0) {v : ℤ} (hv : V v) : ∀ {i : ℕ} (cl : Bool) {x : T i} {q : ℕ}, AllR V i x → ∀ off, AllR V i (ins p v i cl x q off).val.1 ∧ Wr V (ins p v i cl x q off).val.2 := by
  intro i
  induction i with
  | zero =>
    intro cl x q h off
    have key : ∀ l : List ℤ, (∀ z ∈ l, V z) → ∀ z ∈ insA l q v, V z := fun l h z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · exact h z (List.mem_of_mem_take hz)
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hv
        · exact h z (List.mem_of_mem_drop hz)
    exact ⟨key x h, pageS_wr off (key x h)⟩
  | succ i ih =>
    intro cl x q h off
    obtain ⟨x0, e0, a⟩ : ∃ x0 : Nd (T i), (if (Nd.sw x || cl) = true then x else (flip p x).val) = x0 ∧ AllR V (i + 1) x0 := by
      by_cases c : (Nd.sw x || cl) = true
      · exact ⟨x, if_pos c, h⟩
      · exact ⟨_, if_neg c, flip_wr h⟩
    simp only [ins_eq, e0]
    have b : AllR V (i + 1) (into p v x0 q off).val.1 ∧ Wr V (into p v x0 q off).val.2 := by
      simp only [into, val_bind, szS_val]
      exact ⟨(atL_all (AllR V i) (fun y hy off => (ih _ hy off).1) _ _ _ a).1, atL_wr (AllR V i) (Wr V) Wr.nil (fun y hy off => (ih _ hy off).2) _ _ _ a⟩
    obtain ⟨c, d⟩ := loop_wr (p := p) h0 off p.r b.1
    split_ifs
    · exact b
    · exact ⟨c, b.2.app d⟩

end RangeLIS.PaperText.Sweep
