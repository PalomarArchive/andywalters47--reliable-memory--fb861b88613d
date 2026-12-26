module

public import Gacs.Paper.Gap15.Physical

/-! G → 15.12. Instantiate the service account on the actual clock with the exposed local writes, retaining the last observed number. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}

def corresponds (p : Fields A) (r : FrontRead s) (x : ℤ) (t : Time) :=
  r.u.center = p.repair (A.h x t) ∧ r.delay = p.delay (A.h x t) ∧ r.death = p.death (A.h x t)

variable {a b c d : Time} {p : Fields A} {x : ℤ}

/-- Generate a whole exposure interval from only local field
updates. The two endpoint letters remain available to match
successive movements and the actual read at a new revival. -/
theorem Fields.Open.history (g : p.Open x c d) (l : c ≤ d)
    (i : switch A.h x c) (j : switch A.h x d)
    (w : a ≤ b) (u : c ≤ a+3*s.high) (v : b ≤ d+3*s.high)
    (addr : ℤ) (k : ℕ) (aux : k ≤ (p.repair (A.h x c)).healing.val) :
    ∃ r : Tip s, r.x = addr ∧ r.debt = k ∧
    ∃ y : Stay A r a b, y.site = x ∧ corresponds p r.read x c ∧
      corresponds p (y.reads y.ticks) x d := by
  obtain ⟨z⟩ := enumerate g.finite i j l
  obtain ⟨m,h,r⟩ := g.inputs z
  have matchAt (n : ℕ) : corresponds p (p.read (m n)) x (z.t n) := by
    simp [corresponds,Fields.read,Fields.input,h]
  have first : corresponds p (p.read (m 0)) x c := by
    have e := matchAt 0
    rwa [z.first] at e
  have last : corresponds p (p.read (m z.n)) x d := by
    have e := matchAt z.n
    rwa [z.last] at e
  have sv (n : ℕ) (q : n < z.n) :
      ticking (p.read (m n)) (p.read (m (n+1))) ∧
      (repairControl (p.read (m n)).u (p.read (m n)).delay).1 =
        (p.read (m (n+1))).u.center.healing := by
    have a₀ := g.law _ _ (r n q).2.1 (r n q).2.2
      (by rw [h]; exact (g.bright _ (z.member n q.le)).2)
      (g.bright _ (z.member _ q)).2 (r n q).1
    refine ⟨⟨.inl (r n q).1,fun _ => ?_,fun o => (o (r n q).1).elim,?_⟩,?_⟩
    · rw [show (p.read (m (n+1))).death = _ from (matchAt (n+1)).2.2]
      exact a₀.2 (by rw [h]; exact g.memberAt _ (z.member n q.le))
    · unfold recorded
      rw [(matchAt (n+1)).1,(matchAt (n+1)).2.1]
      exact congrArg Prod.snd a₀.1
    · rw [(matchAt (n+1)).1]
      exact congrArg Prod.fst a₀.1
  let tip : Tip s := ⟨addr,p.read (m 0),k,by rw [first.1]; exact aux⟩
  let stay : Stay A tip a b := {
    reads := fun n => p.read (m n)
    dates := z.t
    ticks := z.n
    top := rfl
    service := fun n q => (sv n q).1
    update := fun n q => (sv n q).2
    site := x
    letter := p.repair
    actor := p.actor
    matchesSite := fun n _ => (matchAt n).1
    period := g.high
    passed := g.test
    regular := g.regular
    steps := fun n q => ⟨z.consecutive n q,(g.bright _ (z.member n q.le)).1,
      arm_self _ (g.guard _ (z.member _ q))⟩
    start := z.first.trans_le u
    finish := v.trans_eq (by rw [z.last])
    ordered := w
  }
  exact ⟨tip,rfl,rfl,stay,rfl,first,last⟩

end
end Gacs.Paper.Gap15
