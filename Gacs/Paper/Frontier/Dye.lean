module

public import Gacs.Paper.Frontier.Trail
public import Gacs.Paper.Control.Color

/-! §21.4. Discharge the visible creation color of Trail on the actual concrete rule. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

private theorem seen {S D : Type} {a : Ten.Alphabet S D} {i : Ten.Input S} {l : Bool}
    {x : S} (s : i.side l = x) (v : Fourteen.seenLetter a x) :
    (Fourteen.ports a i).side l = x := by
  simp [Fourteen.ports,s,v]

private theorem empty {S D : Type} {a : Ten.Alphabet S D} {i : Ten.Input S} {l : Bool}
    (s : i.side l = a.vacancy.vac) :
    (Fourteen.ports a i).side l = a.vacancy.vac := by
  simp [Fourteen.ports,s]

/-- On every real alphabet, a §10.16 creation with a sole
visible donor reads the raw request and has the donor's color. Vacancy and the opposite
side use the actual canonical blank, even on the bottom alphabet. -/
theorem bidRequest {l : Bool} {x y : j.L.S} (h : Ten.bid j.M.L j.M.Tr l x y) :
    (j.issuer.fields x).creating (!l) = true ∧ j.hue x = j.hue y := by
  obtain ⟨v,q⟩ := h
  obtain ⟨a,i,f,b,e,h⟩ := q
  obtain ⟨k,t,o,_,_,c⟩ := j.normalize i y h
  let z := j.take (Fourteen.ports j.M.L k)
  have r : z.center = Control.vac j.s := by
    change j.cell k.center = _
    rw [t,b]
    exact p.peeks _
  have o₁ : z.side l = j.cell x := by
    exact congrArg (p.cell j.n) (seen (a := j.L.L) (i := k) (l := l) ((congrFun o l).trans f) v)
  have o₂ : z.side (!l) = Control.vac j.s := by
    exact (congrArg (p.cell j.n) (empty (a := j.L.L) (i := k) (l := !l)
      ((congrFun o (!l)).trans e))).trans (p.peeks _)
  have u : z.center.2.kind = .vac := by rw [r]; rfl
  have n : (z.side l).2.kind ≠ .vac := by rw [o₁]; exact (p.present _ _).mp v.1
  have d : ((z.side l).2.req (!l)).on = true ∧
      (z.side l).2.core.val.color = (j.cell y).2.core.val.color :=
    c.color u ((p.present _ _).mp a) l n o₂
  rw [o₁] at d
  exact d

/-- The visible potential in a §21.4 rewind copies the sender's color. -/
theorem birthHue : j.colorWrite :=
  fun _ _ _ visible potential => (j.bidRequest ⟨visible,potential⟩).2

/-- A legal upper birth after the first upper dwell is either
genuinely isolated or issued by a physical request at its left limit.
The conclusion supplies the exact source required by §17.2. -/
theorem creation_source {x : ℤ} {u : Time} (late : j.M.P.upper < u)
    (g : Fourteen.guard j.M j.h x u true) (e : Ten.birth j.M.L j.h x u) :
    (∃ b, Ten.byArm j.M.L j.M.Tr j.M.B j.h x j.M.P.lower u b) ∨
    Ten.isolatedBefore j.M.L j.M.B j.h x u := by
  obtain ⟨v,l,k,h⟩ := Fifteen.birth_anchor j.A late e
  have clean := j.ok.2 _ _ .newborn (by simp) (g v l k)
  exact by_contradiction fun q => clean ⟨u,h,q⟩

theorem sourced_at {x : ℤ} {u : Time} (late : j.M.P.upper < u)
    (g : Fourteen.guard j.M j.h x u true) (e : Ten.birth j.M.L j.h x u) :
    Seventeen.sourced j.issuer j.h x u := by
  have r := j.creation_source late g e
  rcases r with ⟨b,s⟩|z
  · obtain ⟨w,a,t⟩ := s.1
    refine .inl ⟨b,⟨Ten.byArm.creator _ _ _ _ _ s,w,a,t.1.1,(j.bidRequest t).1⟩,fun v l => ?_⟩
    rw [left_unique l a]
    exact (j.bidRequest t).2
  exact .inr z

end Stage

end
end Gacs.Paper.Frontier
