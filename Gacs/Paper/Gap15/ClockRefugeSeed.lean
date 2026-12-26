module

public import Gacs.Paper.Gap15.ClockReserve

/-! G · §16.4 → §20.2. The last ordinary reading may cross the chosen interior threshold. A whole row still gives the central refuge its full reserve by pitch distance, with four changes allowed at the closed endpoint. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15

namespace BodyStrip

variable {j} {i : ℕ} (r₀ : j.BodyStrip o a b m)
include r₀

theorem endpoint_low (length : a+j.s.high ≤ b) :
    (stateRow j.r j.h o b m).age.val + j.s.Q < j.s.U+5 := by
  let l := b-j.s.high
  have end' : l+j.s.high = b := tsub_add_cancel_of_le (le_add_self.trans length)
  have early : a ≤ l := le_of_add_le_add_right (length.trans_eq end'.symm)
  have short : l < b := (lt_add_of_pos_right _
    (j.M.P.pos.trans_le j.M.P.ordered)).trans_eq end'
  have low := r₀.low l ⟨early,short⟩
  have on := Nat.lt_of_succ_lt r₀.inside.2
  have run : MemberRun j.A (Nineteen.place j.s o m) l b :=
    ⟨j.ground,short.le,fun w h => ((r₀.rows w ⟨early.trans h.1,h.2⟩).2.2 m on).2,
      fun w h => r₀.safe m on w ⟨early.trans h.1,h.2⟩⟩
  have drift := j.body_drift (n:=1) run (by simpa using end'.symm.le) (by
    intro w h
    rcases h.2.eq_or_lt with eq|lt
    · subst w
      exact (r₀.before_cut on length le_rfl).2
    exact lt_trans (Nat.lt_succ_self _) (whole_early
      (r₀.rows w ⟨early.trans h.1,h.2⟩) r₀.inside on (r₀.low w ⟨early.trans h.1,lt⟩)))
  change (stateRow j.r j.h o b m).age.val ≤ (stateRow j.r j.h o l m).age.val + 2*1+2 at drift
  unfold belowAt at low
  omega

theorem reserve_seed (core : Core j.s i) (length : a+j.s.high ≤ b) :
    ∀ w ∈ Set.Icc a b, members j.r j.h o w ∧
      ∀ k, around i 1000000000 k →
        (stateRow j.r j.h o w k).age.val+1000000000 < j.s.U-1 := by
  intro w g
  have row := r₀.rows w g
  refine ⟨row,?_⟩
  intro k hk
  have low : (stateRow j.r j.h o w m).age.val + j.s.Q < j.s.U+5 := by
    rcases g.2.eq_or_lt with eq|lt
    · subst w
      exact r₀.endpoint_low length
    exact (r₀.low w ⟨g.1,lt⟩).trans_le le_self_add
  have mk := Nat.lt_of_succ_lt r₀.inside.2
  have kk := Nat.lt_of_succ_lt (around.inner core.space hk).2
  obtain ⟨sz,l,r⟩ := core
  unfold around at hk
  have high := pitch_distance (s:=j.s) (n:=j.s.Q/2+3000000000) row.2.1 mk
    k kk (by omega) (by omega)
  omega

end BodyStrip


end Stage

end
end Gacs.Paper.Frontier
