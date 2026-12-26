module

public import Fork21.Back
public import Gacs.Paper.Frontier.DuetShortBridge
public import Gacs.Paper.Gap15.Quiet
public import Gacs.Paper.S17.ScarStock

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


def bridgeDate (s : Level) (d : Time) := d+1000*s.high

def FarColumns (j : MachineStage g) (o X : ℤ) (l v : Time) : Prop :=
  ∀ i < j.s.Q, 30*(j.s.B:ℤ) ≤ |X-Splice.pitch j o i| →
    Quiet j.s j.L j.h (Splice.pitch j o i) l v

theorem short_span (s : Level) : 200000*s.high ≤ reachSpan s := by
  unfold reachSpan
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 200000 ≤ 10000000*s.Q by have := (stages s).1;omega)) zero_le

/-- A single short transverse move reaches a clean pitch even at the
edge. The value m is the total cost of all preceding vertical moves. -/
theorem Stock.cross (old : Stock j o x (traceStart j.s d) (201*stepCost j.s))
    (checked : Coverage (g:=g) j o (d+10*j.s.high) v)
    (tv : traceStart j.s d ≤ v) (X : ℤ) :
    ∃ i < j.s.Q, 30*(j.s.B:ℤ) ≤ |X-Splice.pitch j o i| ∧
      Mature (atCell j.A ⟨Splice.pitch j o i,bridgeDate j.s d⟩) (lossJ j.s) := by
  have floor : 2*j.s.high ≤ d+10*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le) le_add_self
  have row := checked.paid le_rfl tv floor (add_le_add le_self_add (short_span j.s))
  let f := Locus.residue j.A x (traceStart j.s d)
  have here : innerAddr j.s f := (located x _).1
  obtain ⟨i,on,far,left,right⟩ := shortBridge j o X f.toNat (by unfold innerAddr at here;omega)
  obtain ⟨n,dir,eq⟩ := signed_reach f i
  have path : Locus.Approach j.A o x (Nineteen.place j.s o i) (traceStart j.s d) dir n := by
    refine ⟨old.home,?_,?_⟩
    · have init : x-f*j.s.B = o := old.home
      unfold Nineteen.place
      rw [←eq,←init]
      ring
    change innerAddr j.s (f+(n:ℤ)*sign dir)
    rw [eq]
    unfold innerAddr
    omega
  have size : n ≤ 60 := by
    unfold innerAddr at here
    cases dir <;> simp [sign] at eq <;> omega
  have inspected : Splice.Sight j.A (Nineteen.place j.s o i) dir n (d+10*j.s.high) (traceStart j.s d) := by
    intro k low
    have inside : innerAddr j.s ((i:ℤ)-(k:ℤ)*sign dir) := by
      unfold innerAddr at here ⊢
      cases dir <;> simp [sign] at eq ⊢ <;> omega
    have sight := row.site inside
    rw [sub_mul,←add_sub_assoc] at sight
    exact sight
  have room : 201*stepCost j.s+1203*n+15000000*j.s.Q ≤ lossJ j.s :=
    le_trans (add_le_add_left (add_le_add_right (Nat.mul_le_mul_left 1203 size) _) _) (capacity j.s)
  have past : d+10*j.s.high+j.s.high < bridgeDate j.s d := by
    unfold bridgeDate
    have pos := positive j.s
    rify at pos ⊢; linarith
  have fee : bridgeDate j.s d+oldLag j.s n ≤ traceStart j.s d := by
    unfold oldLag bridgeDate traceStart
    rw [add_assoc,←mul_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 1000+n*533 ≤ 200000 by omega)) zero_le) _
  have bank := Splice.bank (Splice.fixed j) (j.table (funds j)) j.orders
    (realClock j) (actualPurge j) inspected row.span path old.old room past fee le_rfl
  exact ⟨i,on,far,(bank.1 _ past le_rfl).1⟩

/-- Back up on the clean pitch past the cluster. The age bound at
the end of the transverse bank is precisely lossJ. -/
theorem no_stock (checked : Coverage (g:=g) j o (d+10*j.s.high) v)
    (columns : FarColumns j o X l v) (floor : 2*j.s.high ≤ l) (eq : l+2*j.s.high = z)
    (zd : z ≤ d) (near : d ≤ z+80*j.s.high) (body : Nineteen.cohort j.r j.h o z)
    (lo : traceStart j.s d ≤ t) (tv : t ≤ v) (horizon : t ≤ traceEnd j.s d)
    (old : Stock j o x t (stepCost j.s)) : False := by
  obtain ⟨i,on,far,stock⟩ := (old.at_start checked lo tv horizon).cross checked (lo.trans tv) X
  have endAt : bridgeDate j.s d ≤ v :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (1000:Time) ≤ 200000) zero_le) _) (lo.trans tv)
  have quiet := (columns i on far).inside le_rfl endAt
  have col := j.quiet_column quiet floor
  have past : l+j.s.high < z := by
    rw [←eq,two_mul]
    exact add_lt_add_right (lt_add_of_pos_right _ (positive _)) _
  have thru : z ≤ bridgeDate j.s d := zd.trans le_self_add
  have seen := j.quiet_see quiet floor (le_self_add.trans past.le) thru
  have span : bridgeDate j.s d ≤ l+reachSpan j.s := by
    refine le_trans ?_ (add_le_add_right (short_span _) _)
    unfold bridgeDate
    have pos := positive j.s
    rify at eq near pos ⊢
    linarith only [eq,near,pos]
  have old := col.old_role (j.table (funds j)) j.orders span stock le_rfl past thru seen
  exact old.2 (body.2 i on).2

end
end Gacs.Paper.Frontier.Cradle.Glass.Damage
