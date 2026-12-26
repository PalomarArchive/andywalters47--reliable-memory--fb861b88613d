module

public import Channel.Tracework
public import Channel.Touch

/-! §21.4, Lemma 21.8 in the repaired form. **Below a zone of upper bodies in one color no wrong color is left** at the end of a wait
of 168 to 172 upper periods. The hypothesis `link` is the only one about the colors of rows. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
open Gacs.Paper.SelfOrg
noncomputable section

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {c : ℤ} {a S E F : Time} {s : Strong.Word 1}

/-- The stage one level up on the same history. -/
def above {p : Design} {d : ℝ} (j : Stage p d) (up : reliable p.orbit j.trial (j.n+1) j.w) : Stage p d := {j with n := j.n+1, ok := up}

theorem above_on {p : Design} {d : ℝ} (j : Stage p d) (up : reliable p.orbit j.trial (j.n+1) j.w) : (above j up).present = onUp j := rfl

theorem zone_clean (up : reliable (Assembly.receiver.design g).orbit j.trial (j.n+1) j.w)
    (fill' : replenish (shown (Assembly.receiver.design g).orbit) j.w (j.n+1))
    (fill : replenish (shown (Assembly.receiver.design g).orbit) j.w j.n) (go : move (shown (Assembly.receiver.design g).orbit) j.w j.n)
    -- the upper level
    (hurt' : unhurt (above j up) c (509*(j.s.next.B:ℤ)) a F) (warm : 5*j.s.next.high ≤ a)
    (start' : ∀ y, |y-c| ≤ 500*(j.s.next.B:ℤ) → control (shown (Assembly.receiver.design g).orbit) j.w (j.n+1) y a)
    (one : inked (above j up) c (502*(j.s.next.B:ℤ)) (a+2*j.s.next.high) F)
    -- the lower level
    (G : ground0 j c (506*(j.s.next.B:ℤ)) S E) (hurt : unhurt j c (491*(j.s.next.B:ℤ)) S E)
    (start : ∀ y, |y-c| + 9*(j.M.B:ℤ) ≤ 491*(j.s.next.B:ℤ) → control (shown (Assembly.receiver.design g).orbit) j.w j.n y S)
    -- the dates
    (aS : a+32*j.s.next.high ≤ S) (SE : S+136*j.s.next.high ≤ E) (ES : E ≤ S+140*j.s.next.high) (EF : E+j.s.next.high ≤ F)
    (link : ∀ z (t : Time) (u : ℕ), |z-c| ≤ 491*(j.s.next.B:ℤ) → t ∈ Set.Icc S E → onUp j z t → captures j.r j.h z (u:Time) →
      decoded j.r j.h z t = Nineteen.content j.r.tracks (Nineteen.block j.s j.L j.h z (u:Time)) →
      ∀ i < j.s.Q, (stateRow j.r j.h z (u:Time) i).color = s 0) :
    ∀ x, |x-c| ≤ 2*(j.s.next.B:ℤ) → ¬red j s x E := by
  have MB : ((above j up).M.B:ℤ) = j.s.next.B := rfl
  have MU : (above j up).M.P.upper = j.s.next.high := rfl
  have ML : (above j up).M.P.lower = j.s.next.low := rfl
  have h0 : 0 < j.s.next.high := by 
    have : 0 < highN j.s.next := (low_pos j.s.next).trans_le (low_high j.s.next)
    rw [← high_cast]; exact_mod_cast this
  have Y : Cordon.Yard (j.s.next.B:ℤ) j.s.next.high (j.s.next.low/8) (a+2*j.s.next.high) F c (500*(j.s.next.B:ℤ)) (onUp j) :=
    unhurt.yard (j := above j up) (R := 500*(j.s.next.B:ℤ)) fill' (by
      rw [MB]
      have e : 500*(j.s.next.B:ℤ)+9*(j.s.next.B:ℤ) = 509*(j.s.next.B:ℤ) := by ring
      rw [e]; exact hurt')
      (by rw [MU]; exact (lt_mul_of_one_lt_left h0 (by norm_num : (1:Time) < 5)).trans_le warm) start' (by
      rw [MB,MU]
      have e : 500*(j.s.next.B:ℤ)+2*(j.s.next.B:ℤ) = 502*(j.s.next.B:ℤ) := by ring
      rw [e]; exact one)
  have aS' : a ≤ S := le_self_add.trans aS
  have T := tracework g (R := 500*(j.s.next.B:ℤ)) (s := s) fill go (by
      have e : 500*(j.s.next.B:ℤ)+6*(j.s.next.B:ℤ) = 506*(j.s.next.B:ℤ) := by ring
      rw [e]; exact G) le_rfl (warm.trans aS') hurt start
    (fun y z t => Y.apart y z t) link
  intro x near
  exact Cordon.Trace.none Y T EF le_rfl (by
    calc a+2*j.s.next.high+30*j.s.next.high = a+32*j.s.next.high := by ring
      _ ≤ S := aS) SE ES near

#print axioms zone_clean
end
end Gacs.Paper.SteadyBirth
