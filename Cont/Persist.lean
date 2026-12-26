module

public import Cont.Phantom2

/-! **A captured readable row keeps standing until it retires.** From a capture c with a present word, over linked dates, the base z
stands at every later date t (while visible), or the row has reached a high row which carries the order to retire. No liveness
hypothesis: without a high row there is no new capture, so the old word is still the current one. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Frontier Stage Stage.Pending Stage.Ballot Stage.Doom WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {c t v b hi u : Time}

/-- **Without a second capture the base still stands**, with the word of the capture. -/
theorem persists (cap : captures j.r j.h z c) (on : j.U.L.present (fromRow j.r j.h z c)) (ct : c ≤ t)
    (near : t ≤ c+2*j.s.next.high) (link : linkedDates j.r j.h z c t) (none : ∀ w, c < w → w ≤ t → ¬captures j.r j.h z w)
    (vis : Visible g j z t) : standing j.r j.h z t := by
  have cur : currentWord j.r j.h z c t := ⟨⟨cap,ct,near,link⟩,fun w l s => none w l s.2.1 s.1⟩
  obtain ⟨w,cw,wt,live,stamp⟩ := link t ⟨ct,le_rfl⟩
  obtain ⟨i,rfl⟩ := grid_candidate j.r j.h z j.gridline stamp
  have pick : (choices j.r j.h z ⌊t⌋₊).Nonempty := ⟨i,(in_choices ..).mpr ⟨wt,live,stamp⟩⟩
  have la := latest j.r j.h z j.gridline t pick
  have after : (i:Time) ≤ ((choices j.r j.h z ⌊t⌋₊).max' pick:Time) :=
    Nat.cast_le.mpr (Finset.le_max' _ _ ((in_choices ..).mpr ⟨wt,live,stamp⟩))
  have old := cur.earlier (cw.trans after) la.1
  refine ⟨_,vis.1,vis.2,_,la,?_,rfl⟩
  have e : fromRow j.r j.h z ((choices j.r j.h z ⌊t⌋₊).max' pick:Time) = fromRow j.r j.h z c :=
    (retained_at j.gridline old).trans (retained_at j.gridline cap.self).symm
  rw [e]
  exact on

/-- The middle pitch of a high row is not below the last Q ages. -/
theorem not_below (h : highRow j.r j.h z b) : ¬j.belowAt z (j.s.Q/2) b := by
  have := (stages j.s).1
  have h' : 4*j.s.U ≤ 4*(stateRow j.r j.h z b (j.s.Q/2)).age.val+3*j.s.Q := h
  unfold belowAt
  omega

end
end Gacs.Paper.SteadyBirth
