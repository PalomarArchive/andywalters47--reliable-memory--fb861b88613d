module

public import Gacs.Paper.Frontier.DuetGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

private theorem width {a b c d x y : Time} {s : Level}
    (ab : a < b) (cd : c < d)
    (near : Twenty.narrow s x y)
    (after : b + 3*s.high < x) (early : x+60000000*s.high < c)
    (first : y ≤ b+3*s.high → y+60000000*s.high < a)
    (last : c ≤ y+60000000*s.high → d+3*s.high < y) :
    b+3*s.high < y ∧ y+60000000*s.high < c := by
  obtain ⟨l,h⟩ := abs_lt.mp near
  rw [← NNReal.coe_lt_coe] at ab cd after early
  push_cast at after early
  constructor
  · by_contra! bad
    have far := first bad
    rw [← NNReal.coe_lt_coe] at far
    push_cast at far
    linarith only [ab,after,h,far,NNReal.coe_nonneg s.high]
  by_contra! bad
  have far := last bad
  rw [← NNReal.coe_lt_coe] at far
  push_cast at far
  linarith only [cd,early,l,far,NNReal.coe_nonneg s.high]

/-- The chosen passes lie on one continuous strip or on either
side of the whole event, including its service margins. In the
latter case the entire first Legalize interval was dry. -/
theorem range : RangeGoal := by
  intro g j e s r k p q first last order
  obtain ⟨_,a,b,clear⟩ := first
  obtain ⟨_,c,d,dry⟩ := last
  rw [a,b,c,d]
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have u := s.compute r
  have v := s.compute k
  have z := s.compute 0
  have far := gap j.s s.above.core.size room order
  have left := u.right.ordered v.left (by omega)
  refine ⟨left,?_⟩
  by_cases both : risk (completed e).window (s.ca r) (s.cb k)
  · right
    obtain ⟨x,bad,l,h⟩ := both
    have after : s.cb r + 3*j.s.high < x :=
      lt_of_not_ge fun f => clear ⟨x,bad,f,h⟩
    have early : x + 60000000*j.s.high < s.ca k :=
      lt_of_not_ge fun f => dry ⟨x,bad,l,f⟩
    have inside : ∀ y, smudge j.s j.L j.h e.x e.a y →
        s.cb r+3*j.s.high < y ∧ y+60000000*j.s.high < s.ca k := by
      intro y hit
      exact width u.order v.order (Twenty.brief j.r j.h e.openAt bad hit) after early
        (fun m => lt_of_not_ge fun n => clear ⟨y,hit,m,n⟩)
        (fun m => lt_of_not_ge fun n => dry ⟨y,hit,n,m⟩)
    have before : s.ca 0 < s.cb r := by
      by_cases zero : r = 0
      · rw [zero];exact z.order
      have split := gap j.s s.above.core.size room (show (0:Fin 3) < r by omega)
      exact z.order.trans ((z.right.ordered u.left (by omega)).trans u.order)
    refine ⟨(Gate.sound s.above room z.left u.right before ?_).1,inside⟩
    rintro ⟨w,hit,upper,_⟩
    exact (inside w hit).1.not_ge upper
  exact Or.inl (Gate.sound s.above room u.left v.right
    (u.order.trans (left.trans v.order)) both).1

#print axioms range

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

