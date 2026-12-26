module

public import Lane22.Pin
public import Provenance22.Occupied
public import Provenance22.Backwatch
public import Centre22.Result

/-! §20.8. Exclusion of the linked last stamp at the actual birth. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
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
variable {g : Goal} {j : MachineStage g} {e : j.New} {c b : Time} {x : ℤ}


/-- The gap before the start of any later owner contradicts a linked
structural read just before that start. -/
theorem owner_before_link (link : linkedDates j.r j.h e.x c e.v)
    (owner : LastOwner (g:=g) j e.x x b e.v) : b ≤ c := by
  have site : 0 < j.s.Q := by have := stockWidth j;omega
  by_contra! cb
  have pos : 0 < halfRead j.s := mul_pos (by exact_mod_cast site) (Damage.positive j.s)
  obtain ⟨t,ct,tb⟩ := exists_between (max_lt cb (tsub_lt_self (zero_le.trans_lt cb) pos))
  obtain ⟨q,_,qt,recent,stamp⟩ := link t
    ⟨(le_max_left _ _).trans ct.le,tb.le.trans owner.2.1⟩
  have near : b ≤ t+halfRead j.s :=
    tsub_le_iff_right.mp ((le_max_right _ _).trans ct.le)
  refine owner.1.2 _ _ (qt.trans_lt tb) ?_ (Sprout.stamped stamp.2.2 site)
  rw [two_halves] at recent
  rw [mul_assoc]
  change b ≤ q+600*halfRead j.s
  rify at near recent pos ⊢
  linarith only [near,recent,pos]

theorem no_link : NoLink := by
  rintro g j init e ⟨c,last,link⟩
  have current := e.cap
  have vacant := last.vacant init link
  have prior : Blackout j e :=
    ⟨c,last,fun _ _ owner => owner_before_link (e:=e) link owner⟩
  by_cases native : DryVacant j e
  · obtain ⟨d,other,safe⟩ := native
    have eq : d = c := le_antisymm
      (le_of_not_gt (fun cd => last.final d cd other.strict other.stamp))
      (le_of_not_gt (fun dc => other.final c dc last.strict last.stamp))
    subst d
    obtain ⟨a,date,clear⟩ := last.dry_start init safe
    exact last.no_scrub current link vacant clear date.le
  have no := no_passage init native
  have row := current.1.2.2
  obtain ⟨x,b,owner⟩ := FirstInk.latest (Sprout.stamped row (show 0 < j.s.Q by
    have := stockWidth j;omega))
  have bc := Provenance.ordered prior last owner
  have existsHit : ∃ X z, Damage.Hit j e.x c e.v X z := by
    by_contra absent
    exact native ⟨c,last,fun X z hit => absent ⟨X,z,hit⟩⟩
  obtain ⟨X,z,hit⟩ := existsHit
  have bz : b ≤ z+2000000*j.s.high :=
    (bc.trans hit.2.1.le).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have time := Blackout.hitTiming init no last.recent owner bz hit
  have late : e.v+halfRead j.s < z+j.s.next.high :=
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _).trans_lt time
  obtain ⟨young,cluster⟩ := Backwatch.prior_watch last hit late
  have present : j.clearBand e.x (c-j.s.next.high+200*j.s.high) c →
      j.U.L.present (RawPrint j e.x c) := fun clear =>
    Provenance.occupied init last owner bc clear (Provenance.prior_room j young)

  obtain ⟨y,q,on,near,endAt,bad,_⟩ := Provenance.damage last hit cluster fun clear =>
    (congrArg j.U.L.present vacant).mp (present clear) j.U.L.vacancy.empty
  have outside : y ∉ Ten.I j.s.next.B e.x false := by
    intro loc
    have fee : 23*j.s.high ≤ Fifteen.splitT Fifteen.paidIsland j.s.high := by
      have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
      have b : Twelve.p₂ = 2838 := rfl
      rw [Fifteen.splitT,tau,p,b,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    exact last.stamp.1.2.1 y loc q endAt (near.trans_le (add_le_add_right fee _)) bad
  obtain ⟨l,date,rim,safe,clear⟩ := Hinge.sides init last prior native no on near endAt bad outside
  exact Hinge.no_scrub last current link vacant date rim safe clear

theorem origin_of_unlinked (rest : UnlinkedRest) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.New, Newborn.originAt j e :=
  restore_origin no_link rest

end
end Gacs.Paper.Frontier.Cradle.Glass
