module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainBody

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain

/-- At distance 107, the same inspection as stockRange costs
57,031 dwells and stays inside the existing 100,000 dwell allowance.
This lets us move a pitch by 64 before following the 43 grants. -/
theorem wideRange {p' : Design} {δ : ℝ} (r : Stage p' δ)
    (funds : funded r.s) (cover : Survey r o a t)
    (base : Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o)
    (stock : Mature (atCell r.A ⟨x,t⟩) (15000000*r.s.Q))
    (past : a+r.s.high < u) (wait : u+57031*r.s.high ≤ t)
    (mem : belonging r.A o y u) (close : |y-x| ≤ 107*(r.s.B:ℤ)) : False := by
  obtain ⟨k,dest,rfl⟩ := Cradle.Splice.spot mem
  let m := 15000000*r.s.Q
  have loss : m ≤ 15000000*r.s.Q := le_rfl
  let f := Locus.residue r.A x t
  have here : innerAddr r.s f := (located x _).1
  obtain ⟨i,j,e⟩ := signed_reach f k
  have path : Locus.Approach r.A o x (Nineteen.place r.s o k) t j i := by
    refine ⟨base,?_,?_⟩
    · have init : x-f*r.s.B = o := base
      unfold Nineteen.place
      rw [← e,←init]
      ring
    change innerAddr r.s (f+(i:ℤ)*sign j)
    rw [e]
    unfold innerAddr
    omega
  have size : i ≤ r.s.Q := by
    unfold innerAddr at here
    cases j <;> simp [sign] at e <;> omega
  have inspected : Sight r.A (Nineteen.place r.s o k) j i a t := by
    intro n low
    have inside : innerAddr r.s ((k:ℤ)-(n:ℤ)*sign j) := by
      unfold innerAddr at here ⊢
      cases j <;> simp [sign] at e ⊢ <;> omega
    have z := cover.site inside
    rw [sub_mul,←add_sub_assoc] at z
    exact z
  have room : m+1203*i+15000000*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have dist : i ≤ 107 := by
    have pos : (0:ℤ) < r.s.B := by exact_mod_cast (limits r.s).2.1
    change |Nineteen.place r.s o k - x| ≤ _ at close
    rw [show Nineteen.place r.s o k = x + (i:ℤ)*sign j*r.s.B from path.reach,add_sub_cancel_left] at close
    have mul := le_of_mul_le_mul_right (by rwa [abs_mul,abs_of_pos pos] at close :
      |(i:ℤ)*sign j| *(r.s.B:ℤ) ≤ 107*(r.s.B:ℤ)) pos
    cases j <;> simp [sign] at mul <;> omega
  have charge : oldLag r.s i ≤ 57031*r.s.high := by
    unfold oldLag
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i*533 ≤ 57031 by omega)) zero_le
  have bank := Cradle.Splice.bank (Cradle.Splice.fixed r) (r.table funds) r.orders (realClock r)
    (actualPurge r) inspected (cover k dest).span path stock room past
    ((add_le_add_right charge _).trans wait) le_rfl
  exact ((bank.1 u past le_rfl).1.former mem.2)

theorem wideEmpty (stock : LastStock (g:=g) j o b t q n)
    (date : w+1033*(j.s.Q:Time)*j.s.high = b)
    (dry : Dry (g:=g) j o t) (gap : AfterGap (g:=g) j o x b)
    (floor : 2*j.s.high ≤ w) (endAt : q ≤ t)
    (stamp : u+100000*j.s.high = q)
    (near : |y-pitch j o n| ≤ 107*(j.s.B:ℤ))
    (range : z ∈ Set.Icc u (u+4*j.s.high)) : ¬belonging j.A o y z := by
  intro hit
  obtain ⟨openAt,span,_,wide⟩ := stockDates stock date
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  obtain ⟨left,right⟩ := range
  rcases stock.mark with eq|⟨home,mark⟩
  · apply gap.2 y z _ _ hit
    · rify at stamp eq right pos ⊢;linarith only [stamp,eq,right,pos]
    rw [←eq,←stamp]
    exact add_le_add left wide
  have survey : Survey j o w q := fun k on => ⟨dry q endAt k on,floor,span⟩
  have ready : w+j.s.high < z := by
    rify at openAt left stamp pos ⊢
    linarith only [openAt,left,stamp,pos]
  have early : z+57031*j.s.high ≤ q := by
    rify at right stamp pos ⊢
    linarith only [right,stamp,pos]
  exact wideRange j (Sprout.funds j) survey home mark ready early hit near


/-- Retain the outright age bound, before conversion to a fraction of Q. -/
theorem ageTrace (read : StockRead (g:=g) j o u v)
    (mem : belonging j.A o (pitch j o n) v) (site : n < j.s.Q)
    (start : u ≤ v)
    (empty : ∀ y, |y-pitch j o n| ≤ 43*(j.s.B:ℤ) →
      ∀ z ∈ Set.Icc u (u+4*j.s.high), ¬belonging j.A o y z) :
    posAge j (pitch j o n) v ≤ 1000000000000 := by
  have scan : ∀ y, 25*|y-pitch j o n| ≤ (j.s.next.B:ℤ) → Seventeen.Locus.Column j.A y u v :=
    fun y near => ((read.dry.paid le_rfl le_rfl read.floor read.paid).check n site y near).1
  have funds := Sprout.funds j
  obtain ⟨k,old⟩ := Seventeen.Locus.rooted (j.protocol funds) j.clearClock
    j.orders scan mem start read.paid
  have near := k.inside read.paid
  have root := (scan k.old.x near).short k.dates.2
  have charge : k.paid = 0 := by
    by_contra! nz
    have bad := le_of_add_le_add_left (k.timePaid.trans read.span)
    have one : (1:Time) ≤ k.paid := by exact_mod_cast (show 1 ≤ k.paid by omega)
    exact (beforeRelease j.s).not_ge ((le_mul_of_one_le_left zero_le one).trans
      (bad.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))
  have len : k.length ≤ 43 := by
    have h := k.lengthPaid.trans (Nat.add_le_add_right (load_bound _ _) _)
    rwa [charge,zero_mul,add_zero,show healSpan = 43 by decide] at h
  have d : |k.old.x-pitch j o n| ≤ 43*(j.s.B:ℤ) :=
    k.trace.reach.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  have later : u+4*j.s.high ≤ k.old.t :=
    le_of_not_ge (fun tooSoon => empty _ d _ ⟨k.dates.1,tooSoon⟩ k.mem)
  have wait : u+j.s.high < u+4*j.s.high := by
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
  have along := initial_segment root (j.table funds) old k.mem wait later
  have base (z : Time) (r : z ∈ Set.Icc (u+4*j.s.high) k.old.t)
      (kind : (atCell j.A ⟨k.old.x,z⟩).kind = .member) : belonging j.A o k.old.x z := by
    have live : heldFrom j.A o z k.old :=
      ⟨r.2,k.mem,fun p hit => along.2.2 p ⟨r.1.trans hit.1,hit.2⟩⟩
    exact (live.current root (j.table funds) (wait.trans_le r.1) le_rfl
      (read.see k.mem k.dates)
      (read.see k.mem ⟨le_self_add.trans r.1,r.2.trans k.dates.2⟩) kind).1
  have off := fun h => empty _ d _ ⟨le_self_add,le_rfl⟩ (base _ ⟨le_rfl,later⟩ h)
  have child := stockConversion read le_self_add k.dates.2 later k.mem off along.2.2 base
  have bound := read.path k.trace le_rfl
  change posAge j (pitch j o n) v ≤ _ at bound
  omega


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

