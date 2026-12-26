module

public import Gacs.Paper.Gap15.ClockDim

/-! G · §16.4 → §20.2. An interruption away from the late band cannot break membership merely by striking an outer arm. If the local member guards stay valid, a protected clock and the pitch bound rule out the first high reading. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


theorem across_untouched {o : Time} (band : j.protectedBand e.y e.a o e.v)
    (f : Gap15.funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (lo : o+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b)
    (left : e.interval a b m) (young : e.reserveAt b m)
    (span : t ≤ b+62000000*j.s.high) (tv : t ≤ e.v)
    (safe : j.pitchGuard e.y b t) :
    ∀ w ∈ Set.Icc a t, members j.r j.h e.y w := by
  have r₀ := e.body f left
  have view : j.pitchGuard e.y a t := by
    intro k on w h
    rcases le_total w b with l|l
    · exact r₀.safe k on w ⟨h.1,l⟩
    exact safe k on w ⟨l,h.2⟩
  have seed : j.warmRow e.y a t :=
    fun w g l => r₀.warm w ⟨g.1,l.le.trans warm⟩ l
  have low : ∀ w ∈ Set.Ico a t, j.belowAt e.y m w := by
    by_contra! fail
    obtain ⟨w,h,bad⟩ := fail
    have bw : b ≤ w := le_of_not_gt fun z => bad (r₀.low w ⟨h.1,z⟩)
    obtain ⟨v,bv,vw,no,early⟩ := j.find_high (o:=e.y) (a:=b) (b:=w) (k:=m)
      (by unfold reserveAt at young; unfold openAge;omega) ⟨w,⟨bw,le_rfl⟩,bad⟩
    have vt := vw.trans h.2.le
    have lead : ∀ z ∈ Set.Ico a v, j.belowAt e.y m z := by
      rintro z ⟨l,r⟩
      rcases lt_or_ge z b with l'|l'
      · exact r₀.low z ⟨l,l'⟩
      exact early _ ⟨l',r⟩
    have row := j.whole_until f r₀.inside
      (fun z g => seed _ ⟨g.1,g.2.trans vt⟩)
      (fun k u z g => view k u z ⟨g.1,g.2.trans vt⟩) lead
      (show v ∈ Set.Icc a v from ⟨(le_self_add.trans warm).trans bv.le,le_rfl⟩)
    obtain ⟨i,core,clean⟩ := e.refuge band room
    have old := r₀.rows b ⟨le_self_add.trans warm,le_rfl⟩
    have mi := Nat.lt_of_succ_lt r₀.inside.2
    have ii := Nat.lt_of_succ_lt core.inner.2
    have before := pitch_distance (n:=j.s.Q) old.2.1 mi i ii (by omega) (by omega)
    have after := pitch_distance (n:=j.s.Q) row.2.1 ii m mi (by omega) (by omega)
    have gain := r₀.forward_drift core warm (vt.trans span) bv.le
      (clean.sub le_rfl lo (vt.trans tv))
    have sz := core.size
    unfold reserveAt at young
    unfold belowAt at no
    omega
  exact fun _ => j.whole_until f r₀.inside seed view low


end Stage.Pending

end
end Gacs.Paper.Frontier
