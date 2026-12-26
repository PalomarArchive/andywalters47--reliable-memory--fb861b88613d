module

public import Cont.Choice
public import Cont.Calm
public import Gacs.Paper.Frontier.Dye

/-! §20.8. From bids over two upper periods toward a guarded base to one physical sender row: linked, clean, not retiring, and
with the growth flag toward the base from its Process age until its first high row. No open field of Frontier is used. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage
open Gacs.Paper.Frontier.WorkBand Stage.Pending
open scoped Classical ENNReal
noncomputable section

private theorem seen {S D : Type} {a : Ten.Alphabet S D} {i : Ten.Input S} {l : Bool} {x : S} (s : i.side l = x)
    (v : Fourteen.seenLetter a x) : (Fourteen.ports a i).side l = x := by
  simp [Fourteen.ports,s,v]

private theorem empty {S D : Type} {a : Ten.Alphabet S D} {i : Ten.Input S} {l : Bool} (s : i.side l = a.vacancy.vac) :
    (Fourteen.ports a i).side l = a.vacancy.vac := by
  simp [Fourteen.ports,s]

/-- A visible bid at any level carries the raw request to the open side. -/
theorem bid_request (p : Design) (n : ℕ) {l : Bool} {x y : (p.floor n).S} (h : Ten.bid (p.floor n).L (p.floor n).Tr l x y) :
    (p.cell n x).2.kind ≠ .vac ∧ ((p.cell n x).2.req (!l)).on = true := by
  obtain ⟨v,q⟩ := h
  refine ⟨(p.present n x).mp v.1,?_⟩
  obtain ⟨a,i,f,b,e,h⟩ := q
  obtain ⟨k,t,o,_,_,c⟩ := p.legal_write n i y h
  let z := p.take n (Fourteen.ports (p.floor n).L k)
  have r : z.center = Control.vac (p.lev n) := by
    change p.cell n k.center = _
    rw [t,b]
    exact p.peeks _
  have o₁ : z.side l = p.cell n x :=
    congrArg (p.cell n) (seen (a := (p.floor n).L) (i := k) (l := l) ((congrFun o l).trans f) v)
  have o₂ : z.side (!l) = Control.vac (p.lev n) :=
    (congrArg (p.cell n) (empty (a := (p.floor n).L) (i := k) (l := !l) ((congrFun o (!l)).trans e))).trans (p.peeks _)
  have u : z.center.2.kind = .vac := by rw [r]; rfl
  have m : (z.side l).2.kind ≠ .vac := by rw [o₁]; exact (p.present _ _).mp v.1
  have d := (c.color u ((p.present _ _).mp a) l m o₂).1
  rwa [o₁] at d

variable (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val} {x : ℤ} {a : Time}

/-- The physical sender: from the first warm row to the first high row of one period. -/
def serves (j : Stage (Assembly.receiver.design goal) goal.val) (y : ℤ) (k : Bool) (u v : Time) : Prop :=
  ∃ hi, Stretch j y (seedAt j.s u) hi (j.s.Q/2) ∧ u ≤ hi ∧ hi ≤ v ∧ seedAt j.s u+(lead j.s:Time)*j.s.high ≤ hi ∧
    ∀ t ∈ Set.Icc (seedAt j.s u) hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s y i) t →
      (j.cell (j.h (Nineteen.place j.s y i) t)).2.core.val.doomed = false ∧
      (j.cell (j.h (Nineteen.place j.s y i) t)).2.core.val.growing k = true

end
end Gacs.Paper.SteadyBirth
