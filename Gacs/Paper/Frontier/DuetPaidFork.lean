module

public import Gacs.Paper.Frontier.DuetPaidDated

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


theorem priceSpan {s' : Level} {S D : Type} {A : Scene s' S D} {x : ℤ}
    (calls : Seventeen.Locus.Holding A x u v) (n : ℕ)
    (price : v ≤ u+(n:Time)*s'.Q*s'.high) :
    2*calls.n ≤ 3*(n+1)*s'.Q := by
  have charge : s'.high ≤ (s'.Q:Time)*s'.high :=
    le_mul_of_one_le_left zero_le (by
      exact_mod_cast (show 1 ≤ s'.Q by have := (stages s').1;omega))
  have budget := calls.elapsed.trans (add_le_add price charge)
  rw [add_assoc,←add_mul,←add_one_mul] at budget
  have pay := le_of_add_le_add_left budget
  apply (Nat.cast_le (α:=Time)).mp
  apply le_of_mul_le_mul_right _ (limits s').2.2.1
  push_cast
  calc
    _ = 2*((calls.n:Time)*s'.low) := by ring
    _ ≤ 2*((n+1:Time)*s'.Q*s'.high) := mul_le_mul_of_nonneg_left pay zero_le
    _ = (n+1:Time)*s'.Q*(2*s'.high) := by ring
    _ ≤ (n+1:Time)*s'.Q*(3*s'.low) := mul_le_mul_of_nonneg_left (limits s').2.2.2.2 zero_le
    _ = _ := by ring

theorem realFork : RealFork := by
  intro g r o a p u b i funds site row check span past pu spent short
  have now : u ≤ b := le_self_add.trans spent.le
  have first := (le_self_add.trans past.le).trans (pu.trans now)
  let z := pitch r o i
  have stamped : belonging r.A o z b := by
    have mem : (atCell r.A ⟨z,b⟩).kind = .member := (row.2 i site).2
    refine ⟨((Twelve.placed z _ (r.data z b).core.property).1 mem).symm.trans ?_,mem⟩
    have res : index (atCell r.A ⟨z,b⟩).toHead = (i:ℤ) := row.1.2 i site
    change z-index (atCell r.A ⟨z,b⟩).toHead*r.s.B = o
    rw [res]
    unfold z Cradle.Splice.pitch Nineteen.place
    ring
  have scan := fun y near => (check y near).1
  obtain ⟨k,old⟩ := Seventeen.Locus.rooted (r.protocol funds) r.clearClock r.orders scan stamped first span
  have near := k.inside span
  have root := (scan k.old.x near).short k.dates.2
  have claim (q : Time) (aq : a ≤ q) (qu : q ≤ u)
      (hq : heldFrom r.A o q k.old) (m : belonging r.A o k.old.x q) :
      OlderRoute (g:=g) r o b := by
    have late : q+300*(r.s.Q:Time)*r.s.high ≤ b := by
      apply le_trans _ spent.le
      exact add_le_add qu (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le)
    exact ⟨i,site,a,q,k.old.x,aq,late,m,k.old,rfl,hq.1,k.mem,hq.2.2,
      k.length,paid_route k span,k.trace⟩
  rcases le_total k.old.t u with le|le
  · left
    apply claim _ k.dates.1 le _ k.mem
    refine ⟨le_rfl,k.mem,?_⟩
    intro t eq
    rw [le_antisymm eq.2 eq.1,k.mem.2]
    trivial
  have h := initial_segment root (r.table funds) old k.mem past (pu.trans le)
  have hu : heldFrom r.A o u k.old :=
    ⟨le,k.mem,fun q range => h.2.2 q ⟨pu.trans range.1,range.2⟩⟩
  have seen := (check _ near).2
  have ap := le_self_add.trans past.le
  have au := ap.trans pu
  have oldAt := seen p ⟨ap,pu.trans now⟩
  have seenAt := seen u ⟨au,now⟩
  have terminal := seen _ k.dates
  by_cases member : (atCell r.A ⟨k.old.x,u⟩).kind = .member
  · exact .inl (claim u au le_rfl hu
      (hu.current root (r.table funds) (past.trans_le pu) le_rfl terminal seenAt member).1)
  by_cases memberP : (atCell r.A ⟨k.old.x,p⟩).kind = .member
  · exact .inl (claim p ap pu h
      (h.current root (r.table funds) past le_rfl terminal oldAt memberP).1)
  obtain ⟨last⟩ := hu.history root (past.trans_le pu) le_rfl seenAt (k.dates.2.trans span)
  have cap := priceSpan last 500 (k.dates.2.trans spent.ge)
  have need := last.old (r.table funds) member k.mem.2
  obtain ⟨earlier⟩ := root.lifetime (z':=⟨k.old.x,u⟩) pu
    (fun q l => h.2.2 q ⟨l.1,l.2.trans le⟩) past le oldAt (k.dates.2.trans span)
  have debit := priceSpan earlier 800 short
  have pay := (Cradle.Splice.meter r funds earlier member).2.1
  have size := (stages r.s).1
  refine .inr ⟨k.old.x,h.colony root (r.table funds) past le_rfl terminal,
    h.2.2 p ⟨le_rfl,h.1⟩,memberP,?_⟩
  change r.s.U-1 ≤ (atCell r.A ⟨k.old.x,u⟩).age.val + last.n at need
  change 2*last.n ≤ 3*(500+1)*r.s.Q at cap
  change 2*earlier.n ≤ 3*(800+1)*r.s.Q at debit
  change 132*(atCell r.A ⟨k.old.x,u⟩).age.val ≤
    132*(atCell r.A ⟨k.old.x,p⟩).age.val + earlier.n + 132 at pay
  change r.s.U-1 ≤ (atCell r.A ⟨k.old.x,p⟩).age.val + 768*r.s.Q
  omega

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

