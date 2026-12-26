module

public import Gacs.Paper.Gap15.ClockDoomHeld

/-! G · §16.4 → §20.2. A unanimously retiring high row can neither reach another settled capture in the same clear passage nor sustain an occupied reading through the expiry budget. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}


def agreed (j : Stage p e) (o : ℤ) (b : Time) :=
  ∀ i < j.s.Q, (stateRow j.r j.h o b i).doomed = true

def dissent (j : Stage p e) (o : ℤ) (b : Time) :=
  ∃ i, i+1 < j.s.Q ∧
    (stateRow j.r j.h o b i).doomed ≠ (stateRow j.r j.h o b (i+1)).doomed

theorem divide (any : ∃ i < j.s.Q, (stateRow j.r j.h o b i).doomed = true)
    (mixed : ¬agreed j o b) : dissent j o b := by
  by_contra all
  have eq (i : ℕ) (hi : i < j.s.Q) :
      (stateRow j.r j.h o b i).doomed = (stateRow j.r j.h o b 0).doomed := by
    induction i with
    | zero => rfl
    | succ n ih =>
      have same := not_not.mp (fun bad => all ⟨n,hi,bad⟩)
      exact same.symm.trans (ih (Nat.lt_of_succ_lt hi))
  obtain ⟨i,h,m⟩ := any
  exact mixed (fun n g => (eq n g).trans ((eq i h).symm.trans m))

theorem lateEnough (paid : a+(lead j.s:Time)*j.s.high ≤ b) :
    a+2817*j.s.high < b := by
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  apply lt_of_lt_of_le _ paid
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_right _ pos
  exact_mod_cast (show 2817 < lead j.s by unfold lead;omega)

/-- The finished run needs just one extra pitch on each side. No
advance rate outside the body, and no upper dwell bound, is assumed. -/
theorem settled_exit (home : ℤ) (prefixRow : j.RimStrip home a b k)
    (room : Lift21.wideEnough ≤ j.s.plan.R)
    (cover : ∀ q ∈ Set.Icc b t, supportedAt j home q)
    (paid : a+(lead j.s:Time)*j.s.high ≤ b)
    (dry : j.rimClear home a t) (high : ¬j.belowAt home k b)
    (doom : agreed j home b)
    (endAt : b ≤ t ∧ settled j.r j.h home t) : False := by
  have walk : Walk j home a b t t k :=
    ⟨room,prefixRow,lateEnough paid,high,dry,cover,le_rfl,.inr endAt.2,doom⟩
  exact walk.no_settlement endAt.1 endAt.2

/-- The exit proof uses only the location. A Pending record incorrectly required a wide observation for a narrow task. -/
theorem blocked (home : ℤ) (prefixRow : j.BodyStrip home a b k)
    (room : Lift21.wideEnough ≤ j.s.plan.R)
    (cover : ∀ q ∈ Set.Icc b t, supportedAt j home q)
    (paid : a+(lead j.s:Time)*j.s.high ≤ b)
    (dry : j.clearBand home a t) (high : ¬j.belowAt home k b)
    (doom : agreed j home b)
    (endAt : horizon j.s b ≤ t ∨ (b ≤ t ∧ settled j.r j.h home t)) : False := by
  rcases endAt with limit|low
  swap
  · exact settled_exit home prefixRow.localize room cover paid (j.outer_rim dry) high doom low
  obtain ⟨d,date⟩ := exists_add_of_le paid
  have h : a+d+(lead j.s:Time)*j.s.high = b := (add_right_comm _ _ _).trans date.symm
  have later : j.clearBand home (a+d) t :=
    fun z m w l r => dry z m w (le_self_add.trans_lt l) r
  have lasts := (full_price _ _).trans limit
  have walk : Walk j home (a+d) b t (splitEnd j.s b) k :=
    ⟨room,(prefixRow.shorten le_self_add).localize,lateEnough h.le,high,j.outer_rim later,
      cover,lasts,.inl limit,doom⟩
  exact walk.impossible rfl ((j.lead_date _).trans h)
    (fun z m w l r => later z m w l (r.trans (add_le_add_left lasts _)))

theorem no_return (job : j.Pending) (prefixRow : j.BodyStrip job.y a b k)
    (room : Lift21.wideEnough ≤ j.s.plan.R)
    (cover : ∀ q ∈ Set.Icc b t, supportedAt j job.y q)
    (paid : a+(lead j.s:Time)*j.s.high ≤ b)
    (dry : j.clearBand job.y a t) (high : ¬j.belowAt job.y k b)
    (doom : agreed j job.y b)
    (endAt : horizon j.s b ≤ t ∨ (b ≤ t ∧ settled j.r j.h job.y t)) : False :=
  blocked job.y prefixRow room cover paid dry high doom endAt

theorem expires_on (job : j.Pending) (prefixRow : j.BodyStrip job.y a b k)
    (room : Lift21.wideEnough ≤ j.s.plan.R)
    (cover : ∀ q ∈ Set.Icc b t, ∃ z, Nineteen.last j.r j.h job.y z q)
    (paid : a+(lead j.s:Time)*j.s.high ≤ b)
    (dry : j.clearBand job.y a t)
    (high : ¬j.belowAt job.y k b) (doom : agreed j job.y b) : t < horizon j.s b := by
  by_contra! last
  refine no_return job prefixRow room ?_ paid dry high doom (.inl last)
  intro w g
  obtain ⟨q,h⟩ := cover w g
  exact ⟨q,h.1,h.2.1,h.2.2.1⟩

theorem expires (job : j.Pending) (prefixRow : j.BodyStrip job.y a b k)
    (room : Lift21.wideEnough ≤ j.s.plan.R) (early : job.u ≤ a)
    (paid : a+(lead j.s:Time)*j.s.high ≤ b)
    (dry : j.clearBand job.y a t) (finish : t ≤ job.v)
    (high : ¬j.belowAt job.y k b) (doom : agreed j job.y b) : t < horizon j.s b := by
  apply expires_on job prefixRow room _ paid dry high doom
  intro q g
  obtain ⟨z,h,_⟩ := job.member_at
    ((early.trans (le_self_add.trans paid)).trans g.1) (g.2.trans finish)
  exact ⟨z,h⟩

def pricedEnd (j : Stage p e) (o : ℤ) (b t : Time) :=
  t ≤ splitEnd j.s b ∨ (agreed j o b ∧ t < horizon j.s b)

theorem pricedEnd.limit (h : pricedEnd j o b t) : t ≤ b+(bridgeLimit j.s:Time)*j.s.high := by
  have lim : t ≤ horizon j.s b :=
    h.elim (fun g => g.trans (full_price _ _)) (fun g => g.2.le)
  have eq : (Nineteen.lookback j.s:Time) = (2*j.s.Q:Time)*j.s.high := by
    unfold Nineteen.lookback Level.high;push_cast;rfl
  refine lim.trans ?_
  unfold horizon expiry splitEnd
  rw [eq,show b+↑(splitSpan j.s+1000000000008)*j.s.high+j.s.high+2*↑j.s.Q*j.s.high =
    b+((↑(splitSpan j.s+1000000000008:ℕ):Time)+1+2*↑j.s.Q)*j.s.high by ring]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ zero_le
  have := (stages j.s).1
  exact_mod_cast (show splitSpan j.s+1000000000008+1+2*j.s.Q ≤ bridgeLimit j.s by
    unfold splitSpan bridgeLimit;omega)

end Doom


end Stage

end
end Gacs.Paper.Frontier
