module

public import Gacs.Paper.Gap15.ClockRecoveryPrefix

/-! G · §17.2 → §20.2. A failed restoration, whether at capture or later in the passage, has a failed lower guard and a real surviving interior with the six-Q reserve throughout the permitted recovery time. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



/-- What both branches give us before the service proof. No assumption
about where a faulty pitch lies relative to the protected interior. -/
structure Passage (w b u : Time) : Prop where
  first : w ≤ b
  jump : b ≤ u
  close : u ≤ b+36*j.s.high
  finish : b+62000000*j.s.high ≤ e.v
  missed : ∃ k < j.s.Q, ∃ t, b ≤ t+2*j.s.high ∧ t ≤ u+3*j.s.high ∧
    ¬guard j.M j.h (Nineteen.place j.s e.y k) t true
  middle : ∃ i, Core j.s i ∧ ∀ t ∈ Set.Icc (seedAt j.s w) (b+62000000*j.s.high),
    j.Strip e.y i 100000000 t ∧ j.beforeEnd e.y i t
  lost : ¬e.restored b u

theorem from_wound (room : 400000000 ≤ j.s.plan.R)
    (fresh : e.freshRow w) (cost : 3*j.s.high ≤ w) (r : e.Wound w u) :
    e.Passage w w u := by
  obtain ⟨k,on,t,g,_,_,_,_,bad,_⟩ := r.direct
  obtain ⟨i,c,ok⟩ := r.core
  refine ⟨le_rfl,r.jump,r.span,r.stop,
    ⟨k,on,t,(seed_date cost).ge.trans (add_le_add_left g.1 _),g.2,bad⟩,
    ⟨i,c,?_⟩,r.lost⟩
  intro z h
  rcases le_total z w with l|l
  · exact ⟨whole_strip (c.space.smaller (by decide)) (fresh z ⟨h.1,l⟩).1,
      e.fresh_six room fresh ⟨h.1,l⟩ c⟩
  obtain ⟨strip,age⟩ := ok _ ⟨l,h.2⟩
  refine ⟨strip,?_⟩
  unfold openAge at age
  unfold beforeEnd
  omega

theorem from_injury (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (fresh : e.freshRow w) (cost : 3*j.s.high ≤ w)
    (r : e.Injury w b u) : e.Passage w b u := by
  obtain ⟨k,on,t,g,_,_,_,_,bad⟩ := r.damage
  obtain ⟨i,c,ok⟩ := r.survived
  refine ⟨r.before,r.jump,r.close,r.time,
    ⟨k,on,t,g.1.le.trans le_self_add,g.2,bad⟩,⟨i,c,?_⟩,r.lost⟩
  intro z h
  rcases le_total z b with l|l
  · exact ⟨whole_strip (c.space.smaller (by decide)) ((e.body f r.run).rows _ ⟨h.1,l⟩),
      e.before_six f room fresh cost r.toAfter c ⟨h.1,l⟩⟩
  exact ok _ ⟨l,h.2⟩

end Stage.Pending

end
end Gacs.Paper.Frontier
