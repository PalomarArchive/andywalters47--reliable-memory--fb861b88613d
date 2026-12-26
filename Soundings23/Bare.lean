module

public import Gacs.Paper.Gap15.ClockOriginFate

@[expose] public section

/- An address with no assumption that it has ever been decoded.
Same interval, twoWarm, from_capture and sweep as in the cited Gap15/Clock files.
No element of Pending is assumed. -/
namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
namespace Stage
structure Bare (j : Stage p δ) where
  y : ℤ
namespace Bare
open Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Bare)
    {a b t u v w : Time} {i k : ℕ}

def interval (a b : Time) (i : ℕ) :=
  (∃ w, w+j.s.high ≤ a ∧ j.clearBand e.y w b) ∧ a+j.s.high ≤ b ∧ j.warmBefore e.y a b i
theorem body (f : Gap15.funded j.s) (piece : e.interval a b i) :
    j.BodyStrip e.y a b i := by
  obtain ⟨⟨w,l,h⟩,date,init⟩ := piece
  exact j.body_warm_gate f h l (le_self_add.trans date) init
def twoWarm (a b : Time) (k : ℕ) :=
  0 < k ∧ k+1 < j.s.Q ∧ a+2*j.s.high ≤ b ∧ j.warmRow e.y a b ∧
    ∀ t ∈ Set.Icc a (a+j.s.high), j.openAge e.y k t

theorem twoWarm.date (h : e.twoWarm a b k) : a+j.s.high ≤ b :=
  (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans h.2.2.1

theorem strong_start (d : e.twoWarm a b k)
    (last : ¬j.warmBefore e.y a b k) :
    ∃ t, a+j.s.high < t ∧ t ≤ b ∧ j.warmBefore e.y a t k ∧ ¬j.belowAt e.y k t := by
  have h : ∃ t ∈ Set.Icc a b, ¬j.belowAt e.y k t := by
    by_contra! no
    exact last ⟨d.1,d.2.1,d.2.2.2.1,fun t g => no t ⟨g.1,g.2.le⟩⟩
  obtain ⟨t,l,u,high,low⟩ := j.find_high (d.2.2.2.2 a ⟨le_rfl,le_self_add⟩) h
  have after : a+j.s.high < t := lt_of_not_ge fun earlier =>
    high (d.2.2.2.2 t ⟨l.le,earlier⟩).early
  exact ⟨t,after,u,⟨d.1,d.2.1,fun v g => d.2.2.2.1 v ⟨g.1,g.2.trans u⟩,low⟩,high⟩
theorem from_capture (room : 400000000 ≤ j.s.plan.R) (stamp : captures j.r j.h e.y w)
    (cost : 3*j.s.high ≤ w) (hi : w ≤ b) :
    e.twoWarm (seedAt j.s w) b (j.s.Q/2) := by
  have rule := seed_date cost
  have read (t : Time) (l : seedAt j.s w ≤ t) (r : t ≤ w) :=
    stamp.2.1 t r (rule.ge.trans (add_le_add_left l _))
  have sz := patch_size (s:=j.s) room
  refine ⟨by omega,by omega,rule.le.trans hi,?_,?_⟩
  · exact fun t d early => (read _ d.1 (early.le.trans rule.le)).1
  intro t g
  have right := (read _ g.1 (g.2.trans ((add_le_add le_rfl
    (by rw [two_mul];exact le_self_add)).trans rule.le))).2
  have pos : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have q := Nat.mul_le_mul_right j.s.Q (room.trans (Nat.le_mul_of_pos_right _ pos))
  change 4*(stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤ 3*j.s.Q at right
  unfold openAge Level.U Level.stop Level.growing
  omega
def runTo (w t : Time) :=
  w ≤ t ∧ e.interval (seedAt j.s w) t (j.s.Q/2)

def atDecision (w t : Time) :=
  e.runTo w t ∧
  seedAt j.s w+(lead j.s:Time)*j.s.high ≤ t ∧ ¬j.belowAt e.y (j.s.Q/2) t

theorem sweep (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (stamp : captures j.r j.h e.y w) (cost : 3*j.s.high ≤ w)
    (hi : w ≤ b) (dry : j.clearBand e.y (leadIn j.s w) b) :
    e.runTo w b ∨ ∃ t ≤ b, e.atDecision w t := by
  let a := seedAt j.s w
  have seed := e.from_capture (room_of_width _ room) stamp cost hi
  by_cases cold : j.warmBefore e.y a b (j.s.Q/2)
  · exact .inl ⟨hi,⟨leadIn j.s w,le_rfl,dry⟩,seed.date,cold⟩
  obtain ⟨t,after,cut,ok,bad⟩ := e.strong_start seed cold
  have dry' : j.clearBand e.y (leadIn j.s w) t :=
    fun z m v l h => dry z m v l (h.trans (add_le_add_left cut _))
  have fit : e.interval a t (j.s.Q/2) :=
    ⟨⟨leadIn j.s w,le_rfl,dry'⟩,after.le,ok⟩
  have strip := e.body f fit
  have long := strip.reached after.le (seed.2.2.2.2 _ ⟨le_self_add,le_rfl⟩) bad
  have late := (seed_date cost).ge.trans (boundary_late j.s a).le
  exact .inr ⟨t,cut,⟨late.trans long,fit⟩,long,bad⟩
theorem atDecision.delay {e : j.Bare} (g : e.atDecision w t)
    (cost : 3*j.s.high ≤ w) : w+j.s.high ≤ t := by
  have h : 3 ≤ lead j.s := by unfold lead;omega
  rw [←seed_date cost,add_assoc,show 2*j.s.high+j.s.high = 3*j.s.high by ring]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show (3:Time) ≤ lead j.s by exact_mod_cast h) zero_le)).trans g.2.1

end Bare
end Stage
end
end Gacs.Paper.Frontier
