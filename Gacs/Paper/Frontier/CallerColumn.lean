module

public import Gacs.Paper.Frontier.CallerMotion
public import Gacs.Paper.Frontier.Column

/-! §19.12 → §20.2. On an actual guarded column, carry a single scalar rail through each physical call, including a possible Finish. Source and observation can lie strictly inside dwells. No common Finish time, synchronous calls or conditions on other cells' data. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Live.Parity Fourteen
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable {x : ℤ} {u t : Time}

structure Protected (x : ℤ) (u t : Time) : Prop where
  run : MemberRun j.A x u t
  cold : ∀ v ∈ Set.Ico u t, (j.cell (j.h x v)).2.core.val.frozen.val = 0
  off : ∀ v ∈ Set.Icc u t,
    Systematic.Rest.idleAge j.s (j.cell (j.h x v)).2.core.val.age.val

theorem through (h : Protected a j x u t) (bit : Bool) :
    currentRail a j (j.h x t) bit = currentRail a j (j.h x u) bit := by
  by_contra bad
  obtain ⟨b,d,l,g,p,m⟩ := firstExit j.ground.regular.right j.ground.regular.finite
    (x:=x) (a:=u) (t:=t)
    (P:=fun z => currentRail a j z bit = currentRail a j (j.h x u) bit) h.run.first rfl bad
  obtain ⟨r,w,y,_⟩ := prior j.ground.regular.finite (zero_le.trans_lt d) g
  have e := max_lt d y.1
  have eq := throughout j.ground.regular.right y (le_max_right u r) e
  have same := m _ (le_max_left u r) e
  have prev : max u r ∈ Set.Icc u t := ⟨le_max_left _ _,e.le.trans l⟩
  have last : b ∈ Set.Icc u t := ⟨d.le,l⟩
  have v₀ := h.run.active prev
  rw [eq] at v₀
  have gift := permitted j.ground.tests j.ground.regular.right j.ground.regular.finite w y
    (j.ground.letters _ v₀).1 (arm_self j.M (h.run.tests b last))
  have call : Ten.allowed j.A.M.L j.A.M.Tr (j.A.h x (max u r)) (j.A.h x b) := by
    rw [eq]
    exact prior_legal j.ground.regular.right y gift
  exact p ((transit a j call (h.run.live _ prev) (h.run.live _ last)
    (h.cold _ ⟨prev.1,e.trans_le l⟩) (h.off _ prev) (h.off _ last) bit).trans same)

theorem deliver (h : Protected a j x u t)
    (young : (j.cell (j.h x t)).2.core.val.age.val < j.s.compute)
    (bit : Bool) :
    (bank a.frame j.n (j.h x t)).narrow (Slot.box Slot.util bit) =
      currentRail a j (j.h x u) bit := by
  have q := through a j h bit
  dsimp only [currentRail] at q
  rwa [ite_eq_left young] at q

theorem deliverHold (h : Protected a j x u t)
    (late : j.s.growing ≤ (j.cell (j.h x u)).2.core.val.age.val)
    (young : (j.cell (j.h x t)).2.core.val.age.val < j.s.compute)
    (bit : Bool) :
    (bank a.frame j.n (j.h x t)).narrow (Slot.box Slot.util bit) =
      (bank a.frame j.n (j.h x u)).narrow (Slot.box Slot.hold bit) := by
  rw [deliver a j h young]
  dsimp only [currentRail]
  rw [ite_eq_right (by have := stages j.s; omega)]


end
end Gacs.Paper.Frontier.Caller

