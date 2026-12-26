module

public import Wait.Reach
public import Deep23.Strip
public import Fork21.Bridge
public import Shoal23.Entry

/-! CLAUDE_1, 22 December 2026. §17.5. The passage tools start two hundred thousand dwells
after any strike, whatever the row was doing: a full row up to nine million QH earlier is enough. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Onset (bulk)
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b c t u v w d l s z E T o' : Time}
    {i k n m N M : ℕ}

/-- Columns thirty cells away from the strike are quiet all along. -/
theorem hit_columns_at {Y : ℤ} {O W : Time} (band : j.protectedBand Y O o' W)
    (hit : j.strike Y o' W X c) (first : o'+2*j.s.high ≤ l) (last : v ≤ W) :
    FarColumns j Y X l v := by
  intro i on far y close t lo hi bad
  have inside : j.reach Y y := by
    have where' := test_interior (s:=j.s) (x:=Y) (z:=y) on (by
      have room : (210:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
        rw [(limits j.s).1]
        exact_mod_cast Nat.mul_le_mul_right j.s.B (stages j.s).1
      change |y-Nineteen.place j.s Y i| ≤ 6*(j.s.B:ℤ) at close
      omega)
    have inside := Ten.in_I.mp where'
    simp only [Bool.false_eq_true,ite_false] at inside
    unfold Stage.reach
    omega
  have other : j.strike Y o' W y t := by
    refine ⟨inside,?_,hi.trans (add_le_add_left last _),bad⟩
    have := first.trans_lt lo
    rify at this ⊢; linarith only [this]
  have near := (j.near_hit band hit other).1
  unfold Restore.near at near
  rw [abs_eq_max_neg] at far close
  omega

variable {e : j.New} {r : Soundings.Row j e} {A : Time}

/-- No hypothesis on the decoded display from the earlier row to the later one. -/
theorem afterSea23 (init : j.startBirth)
    (date : b+20*j.s.high = r.z)
    (before : s ≤ b) (near : b < s+2*halfRead j.s)
    (row : cohort j.r j.h r.o s)
    (Av : A ≤ r.T) (rowA : cohort j.r j.h r.o A) :
    Strip j r.o (r.z+18*j.s.high) (r.z+18*j.s.high+200000*j.s.high) A := by
  have H := Span.wide j
  have hi := Damage.positive j.s
  have byT := le_self_add.trans r.offset
  let d := r.z+18*j.s.high
  have dry : j.clearBand r.o d A := fun y loc u lo up =>
    r.dry y loc u lo (up.trans (add_le_add_left Av _))
  have gap : e.a+j.s.next.high < e.v := e.late
  have price := r.cost
  have shelf : e.a+4*j.s.high ≤ s := by
    rify at date near gap price H hi ⊢
    linarith only [date,near,gap,price,H,hi]
  have hit : j.strike r.o e.a r.T r.x r.z :=
    ⟨r.reachAt,r.start,byT.trans le_self_add,r.hit⟩
  refine ⟨init,dry,add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le),?_,rowA⟩
  intro v dt y home old
  rcases le_total (r.z+1300*halfRead j.s) v with long|short
  · obtain ⟨X,t,owner⟩ := FirstInk.latest (g:=g) (j:=j) r.mem
    have start := r.owners X t owner
    apply Home.noLate r.mem owner dry (m:=15000000*j.s.Q) (by omega) _ _ dt.2 (dt.2.trans Av) home old
    · rify at start H hi long ⊢;linarith only [start,H,hi,long]
    unfold d;rify at H hi long ⊢;linarith only [H,hi,long]
  obtain ⟨l,ll⟩ := exists_add_of_le (show 2*j.s.high ≤ s by
    rify at shelf hi ⊢;linarith only [shelf,hi,NNReal.coe_nonneg e.a])
  rw [add_comm] at ll
  have base : e.a+2*j.s.high ≤ l := by
    rify at shelf ll ⊢;linarith only [shelf,ll]
  have here : s ≤ d := before.trans ((le_self_add.trans date.le).trans le_self_add)
  apply wide_no_stock (checked_from dry) (hit_columns_at (Shoal.watched r) hit base Av)
    (le_add_self.trans base) ll.symm here _ row dt.1 dt.2 _ (x:=y) ⟨home,old⟩
  · unfold d reachSpan
    rw [mul_assoc]
    change _ ≤ s+10000000*halfRead j.s
    rify at H hi near date ⊢
    linarith only [H,hi,near,date]
  unfold traceEnd d
  rify at short H hi ⊢
  linarith only [short,H,hi]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.afterSea23
