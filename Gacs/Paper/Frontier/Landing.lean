module

public import Gacs.Paper.Frontier.Stage
public import Gacs.Paper.Control.Inheritance

/-! Discharge Fills, WritesFace and MemberUpdates on the actual physical and simulated tapes feeding the 17.2 handover. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

def portal : Seventeen.Portal j.s j.M where
  station v := (j.cell v).2.station
  repair v := (j.cell v).2.repair
  kind _ := rfl
  visible := p.present j.n

def issuer : Seventeen.Issuer j.s j.M where
  fields v := Control.raw (j.cell v)
  req v := (j.cell v).2.req
  agrees _ _ := rfl
  occupied := p.present j.n
  bold w x k := @decide _ (Control.test_bold
    (j.take (Fourteen.ports j.M.L (Ten.neighborhood j.M.L j.M.B w x))) k)
  fitting _ _ a b e := (p.fits_iff j.n a b).mpr (e.symm.imp (fun h => ⟨h.1,.inl h.2⟩) id)
  strict up _ _ f := p.fits_up up f
  action w x z l b q :=
    (j.physical w x z q).request ((p.present j.n _).mp l) ((p.present j.n _).mp b)

/-- The controller drives the actual visible edge on every
layer, even with a coincident program result write. -/
theorem writesFace : Seventeen.WritesFace j.portal where
  watch w x v i _ q := (j.physical w x v q).rear i
  credit := by
    refine ⟨fun v => (j.cell v).2.residence.val,?_,?_⟩
    · intro w x v k _ q _ _ first out pair rear aim
      have side := Control.credit_side j.M.L j.M.B w x k pair.1
      rw [←side] at rear ⊢
      exact (j.physical w x v q).seat_floor k first out pair rear aim
    intro w x v k _ q _ _ g y edge
    exact (j.physical w x v q).advert k ⟨g,y,edge⟩

theorem memberUpdates : Seventeen.MemberUpdates j.A (fun v => (j.cell v).2.raise) where
  assign w x v q k l := ⟨_,_,(j.physical w x v q).freeze k l,(j.physical w x v q).frozen k l⟩

/-- A clean vacant input is impossible at level zero. At an
upper level we can use the exact vacant-receiver branch.
Thus the original unconditional clean-vacancy test is avoided. -/
theorem fills : Seventeen.Fills j.A j.issuer j.portal where
  kind _ := rfl
  vacancy := p.no_bad_blank j.n
  rule := by
    intro i v e w
    have nonzero : j.n ≠ 0 := by
      have g : (p.floor j.n).L.vacancy.vac ∉ (p.floor j.n).L.bad := by
        change j.A.M.L.vacancy.vac ∉ j.A.M.L.bad
        rw [← e]
        exact w.1.1
      intro u
      rw [u] at g
      exact g rfl
    obtain ⟨k,_,_,_,b,q⟩ := p.legal_write j.n i v w
    rw [b nonzero] at q
    apply q.birth
    change (j.cell i.center).2.kind = .vac
    rw [e]
    exact congrArg (fun t => t.2.kind) (p.peeks j.n)
  act := by
    intro w x v q l b
    exact (j.physical w x v q).reply ((p.present j.n _).mp l) b
  bids := by
    constructor
    · intro w x v q l y
      have a := j.physical w x v q
      obtain ⟨_,_,_,e,_⟩ := (Control.change_latent _ a.clean l).member_read l (a.kind.symm.trans y)
      exact e
    intro w x v q l i y
    exact ((j.physical w x v q).wish l i y).2.1
  bold w x v q l i y := @decide_eq_true _ (Control.test_bold _ i) (Control.member_bold _ i ((j.physical w x v q).called l i y))
  own _ := rfl
  keep := Seventeen.keep_of _ fun w x v l b q =>
    (j.physical w x v q).inherits ((p.present j.n _).mp l) ((p.present j.n _).mp b)
  full low := by
    change (p.floor j.n).L.vacancy.vac ∈ (p.floor j.n).L.bad
    rw [show j.n = 0 from low]
    rfl
  start := by
    intro u v a l t
    obtain ⟨i,e,q⟩ := j.allowed t
    have empty : i.center.2.kind = .vac := by
      rw [e]; exact by_contradiction (fun b => a ((p.present j.n _).mpr b))
    have f := q.fresh empty ((p.present j.n _).mp l)
    refine ⟨⟨f.1,?_⟩,?_,fun k => ?_⟩
    · change (j.cell v).2.death.dying = false
      rw [f.2.1]
      rfl
    · change (j.cell v).2.passive.val ≠ 1
      rw [f.2.2.1]
      decide
    change (if ((j.cell v).2.req k).on then 0 else ((j.cell v).2.req k).wait.val) = _
    rw [f.2.2.2]
    rfl

end Stage

end
end Gacs.Paper.Frontier
