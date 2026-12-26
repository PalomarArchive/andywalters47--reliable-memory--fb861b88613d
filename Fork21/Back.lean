module

public import Fork21.Pin
public import Gacs.Paper.Frontier.DuetImpactExcludes
public import Gacs.Paper.Frontier.CradleBank

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Damage
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New}

def stepCost (s : Level) := 15000000*s.Q
def stride (s : Level) := 5000000*halfRead s
def traceStart (s : Level) (d : Time) := d+200000*s.high
def traceEnd (s : Level) (d : Time) := d+1000000000*halfRead s

structure Stock (j : MachineStage g) (o x : ℤ) (t : Time) (m : ℕ) : Prop where
  home : Twelve.colony x (atCell j.A ⟨x,t⟩).toHead = o
  old : Mature (atCell j.A ⟨x,t⟩) m

theorem funds (j : MachineStage g) : Gap15.funded j.s :=
  Gap15.affordable (le_trans (by decide) (Assembly.receiver.room g))

theorem positive (s : Level) : 0 < s.high :=
  (limits s).2.2.1.trans_le (limits s).2.2.2.1

/-- Invoke rewind through the actual endpoint t, then read its Bank at u.
The returned holding period ends at t, so the age cost is charged once. -/
theorem Stock.back (old : Stock j o x t m) (checked : PaidRow (g:=g) j o a t)
    (limit : m+stepCost j.s ≤ lossJ j.s) (past : a+j.s.high < u) (endAt : u ≤ t) :
    Stock j o x u (m+stepCost j.s) := by
  obtain ⟨i,site,eq⟩ := Splice.writer old.home
  have close : 25*|x-Splice.pitch j o i| ≤ (j.s.next.B:ℤ) := by
    rw [eq];simp [Splice.pitch]
  obtain ⟨column,seen⟩ := checked.check i site x close
  have bank := Splice.rewind (j.table (funds j)) j.orders column seen checked.span
    old.home old.old limit le_rfl le_rfl
  obtain ⟨_,base,⟨hold⟩⟩ := bank u past endAt
  have prior := hold.older_role (j.table (funds j)) old.old
  have cost : hold.n ≤ stepCost j.s := hold.charges
  exact ⟨base,prior.live,prior.former,prior.age.trans
    (Nat.add_le_add_left (Nat.add_le_add_left cost m) _)⟩

theorem capacity (s : Level) : 201*stepCost s+1203*60+stepCost s ≤ lossJ s := by
  have sz := (stages s).1
  unfold stepCost lossJ budgetJ
  rw [show attribUnits=846302829 by decide]
  omega

theorem stride_room (s : Level) : 2*s.high+stride s ≤ reachSpan s := by
  unfold stride halfRead reachSpan
  rw [←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right
    (by have size : (210:Time) ≤ s.Q := by exact_mod_cast (stages s).1
        rify at size ⊢; linarith only [size]) zero_le

theorem Stock.move (old : Stock j o x t m) (checked : Coverage (g:=g) j o (d+10*j.s.high) v)
    (limit : m+stepCost j.s ≤ lossJ j.s) (lo : traceStart j.s d ≤ u) (endAt : u ≤ t)
    (step : t ≤ u+stride j.s) (tv : t ≤ v) :
    Stock j o x u (m+stepCost j.s) := by
  have room : d+10*j.s.high+2*j.s.high ≤ u := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans lo
  obtain ⟨a,eq⟩ := exists_add_of_le (le_add_self.trans room)
  rw [add_comm] at eq
  have beginAt := le_of_add_le_add_right (room.trans eq.le)
  have low : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le).trans
      (le_add_self.trans beginAt)
  have span : t ≤ a+reachSpan j.s := by
    rw [eq,add_assoc] at step
    exact step.trans (add_le_add_right (stride_room _) _)
  refine old.back (checked.paid beginAt tv low span) limit ?_ endAt
  rw [eq,two_mul]
  exact add_lt_add_right (lt_add_of_pos_right _ (positive _)) _

theorem Stock.follow (checked : Coverage (g:=g) j o (d+10*j.s.high) v)
    (n : ℕ) (old : Stock j o x t m) (cost : m+n*stepCost j.s ≤ 201*stepCost j.s)
    (lo : traceStart j.s d ≤ t) (tv : t ≤ v)
    (limit : t ≤ traceStart j.s d+(n:Time)*stride j.s) :
    Stock j o x (traceStart j.s d) (m+n*stepCost j.s) := by
  induction n generalizing m t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at limit ⊢
    exact (lo.antisymm limit).symm ▸ old
  | succ n ih =>
    rw [Nat.succ_mul] at cost ⊢
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at limit
    have pay : m+stepCost j.s ≤ lossJ j.s := by have := capacity j.s; omega
    have enough : m+stepCost j.s+n*stepCost j.s ≤ 201*stepCost j.s := by omega
    obtain ⟨u,low,before,one,rest⟩ :
        ∃ u, traceStart j.s d ≤ u ∧ u ≤ t ∧ t ≤ u+stride j.s ∧
          u ≤ traceStart j.s d+(n:Time)*stride j.s := by
      rcases le_or_gt t (traceStart j.s d+stride j.s) with early|later
      · exact ⟨_,le_rfl,lo,early,le_self_add⟩
      obtain ⟨u,eq⟩ := exists_add_of_le (le_add_self.trans later.le)
      rw [add_comm] at eq
      exact ⟨u,le_of_add_le_add_right (later.le.trans eq.le),le_self_add.trans eq.ge,
        eq.le,le_of_add_le_add_right (eq.ge.trans limit)⟩
    have previous := old.move checked pay low before one tv
    rw [show m+(n*stepCost j.s+stepCost j.s) =
      m+stepCost j.s+n*stepCost j.s by omega]
    exact ih previous enough low (before.trans tv) rest

theorem Stock.at_start (old : Stock j o x t (stepCost j.s))
    (checked : Coverage (g:=g) j o (d+10*j.s.high) v)
    (lo : traceStart j.s d ≤ t) (tv : t ≤ v) (horizon : t ≤ traceEnd j.s d) :
    Stock j o x (traceStart j.s d) (201*stepCost j.s) := by
  have limit : t ≤ traceStart j.s d+(200:Time)*stride j.s := by
    unfold traceStart stride
    rw [show (200:Time)*(5000000*halfRead j.s) = 1000000000*halfRead j.s by ring]
    exact horizon.trans (add_le_add_left le_self_add _)
  rw [show 201*stepCost j.s = stepCost j.s+200*stepCost j.s by omega]
  exact Stock.follow checked 200 old (by omega) lo tv (by simpa using limit)

end
end Gacs.Paper.Frontier.Cradle.Glass.Damage
