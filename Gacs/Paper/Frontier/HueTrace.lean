module

public import Gacs.Paper.Frontier.HueLines

/-! §21.12. Traces back in time which may turn. A trace holds one place, then goes to a neighbor place which stood beside it.
Two traces through disjoint families of cells never cross. No rule of the medium is read.
Then a count: m bodies, each with one start, give at most 2m turns at a front which only goes one way. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Ten
noncomputable section

/-- From x at v back to z at T. -/
inductive Trace (on : ℤ → Time → Prop) (B : ℤ) : ℤ → Time → ℤ → Time → Prop
  | stay {x : ℤ} {v T : Time} (le : T ≤ v) (held : ∀ q ∈ Set.Icc T v, on x q) : Trace on B x v x T
  | step {x y z : ℤ} {v c T : Time} (le : c ≤ v) (held : ∀ q ∈ Set.Icc c v, on x q)
      (near : y = x+B ∨ y = x-B) (rest : Trace on B y c z T) : Trace on B x v z T

namespace Trace
variable {on off : ℤ → Time → Prop} {B x y z w : ℤ} {v c T : Time}

theorem le (X : Trace on B x v z T) : T ≤ v := by
  induction X with
  | stay h _ => exact h
  | step h _ _ _ ih => exact ih.trans h

theorem head (X : Trace on B x v z T) : on x v := by
  cases X with
  | stay h held => exact held _ ⟨h,le_rfl⟩
  | step h held => exact held _ ⟨h,le_rfl⟩

theorem last (X : Trace on B x v z T) : on z T := by
  induction X with
  | stay h held => exact held _ ⟨le_rfl,h⟩
  | step _ _ _ _ ih => exact ih

theorem mono (sub : ∀ x v, on x v → off x v) (X : Trace on B x v z T) : Trace off B x v z T := by
  induction X with
  | stay h held => exact .stay h fun q i => sub _ _ (held q i)
  | step h held near _ ih => exact .step h (fun q i => sub _ _ (held q i)) near ih

theorem append (X : Trace on B x v y c) (Y : Trace on B y c z T) : Trace on B x v z T := by
  induction X with
  | @stay x v d h held =>
    cases Y with
    | stay k more =>
      refine .stay (k.trans h) fun q i => ?_
      rcases le_total q d with a|a
      · exact more q ⟨i.1,a⟩
      exact held q ⟨a,i.2⟩
    | step k more near rest =>
      refine .step (k.trans h) (fun q i => ?_) near rest
      rcases le_total q d with a|a
      · exact more q ⟨i.1,a⟩
      exact held q ⟨a,i.2⟩
  | step h held near _ ih => exact .step h held near (ih Y)

/-- Cut a trace at any date it covers. -/
theorem cut (X : Trace on B x v z T) (lo : T ≤ c) (hi : c ≤ v) :
    ∃ m, Trace on B x v m c ∧ Trace on B m c z T := by
  induction X with
  | stay h held =>
    exact ⟨_,.stay hi fun q i => held q ⟨lo.trans i.1,i.2⟩,.stay lo fun q i => held q ⟨i.1,i.2.trans hi⟩⟩
  | @step x y z v d T h held near rest ih =>
    rcases le_total d c with a|a
    · exact ⟨x,.stay hi fun q i => held q ⟨a.trans i.1,i.2⟩,
        .step a (fun q i => held q ⟨i.1,i.2.trans hi⟩) near rest⟩
    obtain ⟨m,p,r⟩ := ih lo a
    exact ⟨m,.step h held near p,r⟩

variable (pos : 0 < B) (legal : ∀ v a b, (on a v ∨ off a v) → (on b v ∨ off b v) → a < b → a+B ≤ b)
  (apart : ∀ a v, on a v → ¬off a v)
include pos legal apart

private theorem past (held : ∀ q ∈ Set.Icc T v, on x q) (Y : Trace off B y v w T) (lt : x < y) :
    x < w := by
  induction Y with
  | stay => exact lt
  | @step y m w v c T h stand near rest ih =>
    have at' := held c ⟨rest.le,h⟩
    refine ih (fun q i => held q ⟨i.1,i.2.trans h⟩) ?_
    rcases near with e|e
    · omega
    have gap := legal c x y (.inl at') (.inr (stand c ⟨le_rfl,h⟩)) lt
    have ne : m ≠ x := fun q => apart x c at' (q ▸ rest.head)
    omega

/-- Traces through disjoint families keep their order. -/
theorem order (X : Trace on B x v z T) (Y : Trace off B y v w T) (lt : x < y) : z < w := by
  induction X generalizing y with
  | stay h held => exact past pos legal apart held Y lt
  | @step x m z v c T h held near rest ih =>
    obtain ⟨n,p,r⟩ := Y.cut rest.le h
    have old := past pos legal apart held p lt
    refine ih r ?_
    have gap := legal c x n (.inl (held c ⟨le_rfl,h⟩)) (.inr r.head) old
    have ne : m ≠ n := fun q => apart m c rest.head (q ▸ r.head)
    rcases near with e|e <;> omega

end Trace

/-- A list of n turns by m bodies. A body never follows itself. Between two turns of one body only later bodies have turns.
Then every turn is the first of its body, or the one before it is the last of its body. So there are at most 2m turns. -/
theorem turns {β : Type} [Fintype β] [DecidableEq β] (n : ℕ) (f : ℕ → β) (rank : β → Time)
    (change : ∀ i, i+1 < n → f i ≠ f (i+1))
    (later : ∀ i k l, i < k → k < l → l < n → f i = f l → f k ≠ f i → rank (f i) < rank (f k)) :
    n ≤ 2*Fintype.card β := by
  classical
  let F := (Finset.range n).filter fun i => ∀ k < i, f k ≠ f i
  let L := (Finset.range n).filter fun i => ∀ k, i < k → k < n → f k ≠ f i
  have first : F.card ≤ Fintype.card β := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) (by
    intro a ha b hb e
    simp only [F,Finset.coe_filter,Set.mem_ofPred_eq,Finset.mem_range] at ha hb
    rcases lt_trichotomy a b with h|h|h
    · exact (hb.2 a h e).elim
    · exact h
    exact (ha.2 b h e.symm).elim)
  have last : L.card ≤ Fintype.card β := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) (by
    intro a ha b hb e
    simp only [L,Finset.coe_filter,Set.mem_ofPred_eq,Finset.mem_range] at ha hb
    rcases lt_trichotomy a b with h|h|h
    · exact (ha.2 b h hb.1 e.symm).elim
    · exact h
    exact (hb.2 a h ha.1 e).elim)
  have all : Finset.range n ⊆ F ∪ L.image (·+1) := by
    intro i hi
    have hn := Finset.mem_range.mp hi
    by_cases h : ∀ k < i, f k ≠ f i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    push Not at h
    obtain ⟨k,ki,e⟩ := h
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i-1,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),fun l il ln same => ?_⟩,by omega⟩)
    have ne : f (i-1) ≠ f i := by
      have := change (i-1) (by omega)
      rwa [show i-1+1 = i by omega] at this
    have k1 : k < i-1 := by
      rcases Nat.lt_or_ge k (i-1) with h|h
      · exact h
      have : k = i-1 := by omega
      exact (ne (this ▸ e)).elim
    have il' : i < l := by
      rcases Nat.lt_or_ge i l with h|h
      · exact h
      have : l = i := by omega
      exact (ne (this ▸ same).symm).elim
    have a := later k (i-1) i k1 (by omega) hn e (by rw [e]; exact ne)
    have b := later (i-1) i l (by omega) il' ln same.symm ne.symm
    rw [e] at a
    exact lt_asymm a b
  have := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  have im : (L.image (·+1)).card ≤ L.card := Finset.card_image_le
  rw [Finset.card_range] at this
  omega

/-- Pushes at a front. Push i is made at z i, at t i, by a cell of the body f i, whose cells are `on (f i)`.
A cell of a body has a trace back to any date from the start of the body on. At its start nothing foreign stands
between two cells of the body. A cell which pushes later came from beyond the front.
Then the pushes, counted once for each change of body, are at most twice the bodies. Where the centres lie is not used. -/
theorem pushes {β : Type} [Fintype β] [DecidableEq β] {B : ℤ} (pos : 0 < B) (on : β → ℤ → Time → Prop)
    (start : β → Time) (legal : ∀ v a b p q, on p a v → on q b v → a < b → a+B ≤ b)
    (apart : ∀ p q, p ≠ q → ∀ a v, on p a v → ¬on q a v)
    (row : ∀ p q, p ≠ q → ∀ a b c, on p a (start p) → on p c (start p) → a < b → b < c → ¬on q b (start p))
    (n : ℕ) (f : ℕ → β) (z : ℕ → ℤ) (t : ℕ → Time) (mono : ∀ i k, i < k → k < n → t i ≤ t k)
    (born : ∀ i < n, start (f i) ≤ t i)
    (trace : ∀ i < n, ∀ T, start (f i) ≤ T → T ≤ t i → ∃ w, Trace (on (f i)) B (z i) (t i) w T)
    (front : ∀ i k, i < k → k < n → ∀ w, f i ≠ f k → Trace (on (f k)) B (z k) (t k) w (t i) → z i < w)
    (change : ∀ i, i+1 < n → f i ≠ f (i+1)) : n ≤ 2*Fintype.card β := by
  refine turns n f start change fun i k l ik kl ln same ne => ?_
  by_contra no
  have old : start (f k) ≤ start (f i) := le_of_not_gt no
  have bi := born i (by omega)
  have tik := mono i k ik (by omega)
  have tkl := mono k l kl ln
  have step (p q : ℕ) (pq : p < q) (qn : q < n) (diff : f p ≠ f q) (lo : start (f q) ≤ start (f i))
      (hi : start (f i) ≤ t p) {w : ℤ} (P : Trace (on (f p)) B (z p) (t p) w (start (f i))) :
      ∃ m, w < m ∧ Trace (on (f q)) B (z q) (t q) m (start (f i)) := by
    have tpq := mono p q pq qn
    obtain ⟨m,Y⟩ := trace q qn (start (f i)) lo (hi.trans tpq)
    obtain ⟨c,first,rest⟩ := Y.cut hi tpq
    exact ⟨m,P.order pos (fun v a b ha hb => by
        rcases ha with ha|ha <;> rcases hb with hb|hb <;> exact legal v a b _ _ ha hb)
      (apart _ _ diff) rest (front p q pq qn c diff first),Y⟩
  obtain ⟨a,A⟩ := trace i (by omega) (start (f i)) le_rfl bi
  obtain ⟨b,ab,C⟩ := step i k ik (by omega) ne.symm old bi A
  obtain ⟨c,bc,D⟩ := step k l kl ln (same ▸ ne) (congrArg start same).ge (bi.trans tik) C
  exact row (f i) (f k) ne.symm a b c A.last (by have := D.last; rwa [←same] at this) ab bc C.last

#print axioms Trace.order
#print axioms turns
#print axioms pushes
end
end Gacs.Paper.Frontier
