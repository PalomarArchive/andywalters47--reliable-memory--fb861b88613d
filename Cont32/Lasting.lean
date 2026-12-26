module

public import Cont32.Bulk

/-! §21 on a ground, from the block form of growth and the color field. For the machine of the discrete theorem, run on any ground which is
fine enough for it, the memory estimate holds with constants which do not depend on the
ground. The two premises are the open fields of the discrete proof, carried to the ground. -/

@[expose] public section

namespace Moved.Gacs.Paper.Frontier
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.SelfOrg _root_.Gacs.Paper.Eleven _root_.Gacs.Paper.Frontier

theorem blockLasts (G : Ground) (grow : Carried.Gacs.Paper.Race.BlockGrowth G) (origin : Carried.Gacs.Paper.Race.OriginTrace G) (a : Goal)
    (fine : SelfOrg.Fine G (Assembly.receiver.design a).base.plan) :
    SelfOrg.Lasts G (Assembly.receiver.design a).base a.val := by
  have margins := Assembly.receiver.margins a
  refine SelfOrg.remembers G _ _ a.property margins.ready ?_
  intro s η p k q qp qu P e μ r x t n g
  let trial : SelfOrg.Trial G (Assembly.receiver.design a).base a.val := ⟨s,η,p,k,q,qp,qu,P,e,fine,μ,r⟩
  have phys := Carried.Gacs.Paper.Base.physical G Race.base a trial
  have direct := Carried.Gacs.Paper.Base.localTransport G Race.base a trial
  have dev := Carried.Gacs.Paper.Race.blockDevelopment G grow origin a trial
  let u := Carried.Gacs.Paper.Nineteen.scheme G (Assembly.receiver.design a).qread
  have z := Carried.Gacs.Paper.Twenty.copies_present G _ _ trial phys
  have clean := Carried.Gacs.Paper.Twenty.clean G _ _ trial (Carried.Gacs.Paper.Installation.uniformAt G Assembly.receiver a) phys
  have sources := Carried.Gacs.Paper.SelfOrg.copies_pay G u trial z.1
  have fund := Carried.Gacs.Paper.SelfOrg.funded G u trial clean sources
  have pres := Carried.Gacs.Paper.SelfOrg.both_laws G u trial direct z.2
  have cost := Carried.Gacs.Paper.Lift21.paidTransfer G trial u margins.ready fund
    (Carried.Gacs.Paper.Lift21.paidTrails G trial u margins direct fund sources dev)
  have org := Carried.Gacs.Paper.Lift21.organization G trial _ a.property margins.ready cost
  exact ⟨_,_,Carried.Gacs.Paper.SelfOrg.four G trial _ x org (Carried.Gacs.Paper.SelfOrg.coloring G u trial fund pres) g⟩

/-- The same with the machine hidden: one rule for each exponent, and then every ground
which is fine enough for it and every noise near it. -/
theorem blockUniform (grow : ∀ G : Ground, Carried.Gacs.Paper.Race.BlockGrowth G) (origin : ∀ G : Ground, Carried.Gacs.Paper.Race.OriginTrace G) (c : ℝ) (h : 1 < c) :
    ∃ b : Bottom, ∀ G : Ground, SelfOrg.Fine G b.plan → SelfOrg.Lasts G b c :=
  ⟨(Assembly.receiver.design ⟨c,h⟩).base,fun G fine => blockLasts G (grow G) (origin G) ⟨c,h⟩ fine⟩

#print axioms blockLasts
#print axioms blockUniform
end Moved.Gacs.Paper.Frontier
