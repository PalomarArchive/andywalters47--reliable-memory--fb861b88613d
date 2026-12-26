module

public import Gacs.Paper.Gap15.Guarded

/-! G → 15.12. Resolve repeated returns when the support site still has an opposite exposed edge. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {a b c d : Time} {p : Fields A}

namespace Sequence
variable (z : Sequence p x c d)

/-- The supporting parent retains its number until the last
observation, even if successive guards are different. -/
theorem retained (i : ℕ) (h : i ≤ z.n) :
    (z.read i).u.center.healing = (z.read 0).u.center.healing := by
  induction i with
  | zero => rfl
  | succ i ih => exact (carried (z.next i h) (z.live i h)).1.trans (ih (by omega))

/-- One fast branch, due call or old mark suffices for the returning
parent test. The final letter may be read in a new neighborhood. -/
theorem logged {w : FrontRead s} (endAt : corresponds p w x d)
    (k : ℕ) (l : k < z.n) (g : ¬slowMark (z.read k).u (z.read k).delay ∨
      due (z.read k).u (z.read k).delay ∨ (z.read k).u.center.decaying = true) :
    Nonempty (Behind (z.read 0) w) := by
  let f (i : ℕ) := if i = z.n then w else z.read i
  have same (i : ℕ) (u : i < z.n) : f i = z.read i := ite_eq_right u.ne
  have endRead := z.state z.n
  rw [z.last] at endRead
  have e (m : ℕ) : (f m).u.center = (z.read m).u.center ∧ (f m).delay = (z.read m).delay := by
    by_cases h : m = z.n
    · subst m
      simp only [f,ite_true]
      exact ⟨endAt.1.trans endRead.1.symm,endAt.2.1.trans endRead.2.1.symm⟩
    simp [f,h]
  refine ⟨⟨f,z.n,same 0 (by omega),ite_eq_left rfl,?_,?_,k,l,?_⟩⟩
  · intro m u
    unfold nextControl
    rw [same m u,(e (m+1)).1,(e (m+1)).2]
    exact z.next m u
  · intro m u
    rw [same m u,← z.retained m u.le]
    exact z.live m u
  · rwa [same k l]

/-- A call that spends the slow timer: exposed, or unsettled and still unmarked after it. -/
def idle (i : ℕ) := anyExposed (z.read i).u ∨
  (slowMark (z.read i).u (z.read i).delay ∧ (z.read (i+1)).u.center.decaying = false)

/-- A live supported donor observed unmarked at the end must
have been exposed, or have seen only dying larger children, on every
intervening call. If a single call
had used the fast branch the mark would still be present. -/
theorem unmarked (g : (z.read z.n).u.center.decaying = false) :
    ∀ i < z.n, z.idle i := by
  intro i l
  have e := z.state z.n
  rw [z.last] at e
  have rest : slowMark (z.read i).u (z.read i).delay := by
    by_contra u
    obtain ⟨b⟩ := z.logged e i l (Or.inl u)
    exact Bool.false_ne_true (g.symm.trans b.mark.2)
  refine .inr ⟨rest,?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt l) with k|k
  · by_contra on
    obtain ⟨b⟩ := z.logged e (i+1) k (.inr (.inr (Bool.eq_true_of_not_eq_false on)))
    exact Bool.false_ne_true (g.symm.trans b.mark.2)
  · change i+1 = z.n at k
    rw [k]; exact g

/-- A change from unmarked to marked certifies a real notice
even when the fast branch was never taken. -/
theorem notice {w : FrontRead s} (endAt : corresponds p w x d)
    (a₀ : (z.read 0).u.center.decaying = false) (b₀ : w.u.center.decaying = true) :
    Nonempty (Behind (z.read 0) w) := by
  have f : ∃ k < z.n, ¬slowMark (z.read k).u (z.read k).delay ∨
      due (z.read k).u (z.read k).delay ∨ (z.read k).u.center.decaying = true := by
    by_contra! l
    have e := z.state z.n
    rw [z.last] at e
    have m : (z.read z.n).u.center.decaying = true := by rw [e.1,←endAt.1,b₀]
    cases h : z.n with
    | zero => rw [h,a₀] at m; contradiction
    | succ k =>
      have p' : k < z.n := by omega
      obtain ⟨u,v,g⟩ := l k p'
      have r := (dim_mark _ (z.read k).delay u).2.1
      have y := z.next k p'
      unfold nextControl at y
      rw [y] at r
      rw [h] at m
      exact (r.mp m).elim g v
  obtain ⟨k,l,u⟩ := f
  exact z.logged endAt k l u

/-- Entire excursions can count as one continuous exposure at
their parent. Every elapsed switch, including those while the
visible edge is several sites away, is charged to this parent. -/
def collapse (g : p.Watch x c d) (openAt : ∀ i < z.n, z.idle i)
    (memberAt : ∀ i < z.n, (z.read i).u.center.kind = .member)
    (l : c ≤ a+3*s.high) (r : b ≤ d+3*s.high) (ab : a ≤ b)
    (addr : ℤ) (k : ℕ) (h : k ≤ (z.read 0).u.center.healing.val) :
    Stay A (⟨addr,z.read 0,k,h⟩ : Tip s) a b where
  reads := z.read
  dates := z.t
  ticks := z.n
  top := rfl
  service := by
    intro i f
    have e := z.next i f
    unfold nextControl at e
    exact ⟨(openAt i f).elim Or.inl And.left,fun o => z.kill i f o (memberAt i f),
      fun o => ((openAt i f).resolve_left o).2,congrArg Prod.snd e⟩
  update := by
    intro i f
    have e := z.next i f
    unfold nextControl at e
    exact congrArg Prod.fst e
  site := x
  letter := p.repair
  actor := p.actor
  matchesSite := fun i _ => (z.state i).1
  period := g.high
  passed := g.test
  regular := g.regular
  steps := fun i f => ⟨z.consecutive i f,(g.bright _ (z.member i f.le)).1,
    arm_self _ (g.guard _ (z.member _ f))⟩
  start := z.first.trans_le l
  finish := r.trans_eq (by rw [z.last])
  ordered := ab

end Sequence

end
end Gacs.Paper.Gap15
