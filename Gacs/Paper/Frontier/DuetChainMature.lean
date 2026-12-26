module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainLeaf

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

/-- A short newly occupied run cannot be ended by a pre-birth
charge. This uses the installed timer and the young-letter test. -/
theorem freshRun (R : Lane (g:=g) j o x a b)
    (gift : Taken j.A x (startRim j.s a) c o p q D)
    (term : v ≤ q+260*j.s.high) (qv : q ≤ v) (vb : v ≤ b) :
    MemberRun j.A x q v := by
  have aq : a ≤ q := le_self_add.trans (gift.first.trans gift.prior).le
  apply R.run aq qv vb
  intro z hz
  by_contra lost
  have birth := gift.kept _ ⟨le_rfl,gift.latest⟩
  obtain ⟨d,qd,dz,sw,gone,held⟩ := firstExit j.ground.regular.right
    j.ground.regular.finite (x:=x)
    (P:=fun m => (j.A.F m).kind = .member) hz.1 birth.2 lost
  have db := dz.trans (hz.2.trans vb)
  have young (t) (h : t ∈ Set.Ico q d) :=
    R.young t ⟨aq.trans h.1,h.2.le.trans db⟩
      (stillHere (R.run aq h.1 (h.2.le.trans db)
        (fun _ k => held _ k.1 (k.2.trans_lt h.2))) birth)
  obtain ⟨w,early,wd,_⟩ := paid_duration (Sprout.funds j)
    gift.grant gift.change qd sw gone
    (fun _ h => R.covered.check (.inl rfl) (aq.trans h.1) (h.2.trans db))
    (fun _ h => held _ h.1 h.2) young
  exact (early.trans wd).not_ge (dz.trans (hz.2.trans term))

/-- Any observation of a joint between young interior members
can be charged as a firm edge within the next hundred dwells. -/
theorem mature (L : Lane (g:=g) j o x a b) (R : Lane (g:=g) j o (near j.A x D) a b)
    (start : beginRim j.s a ≤ u) (warm : u+100*j.s.high ≤ c)
    (room : c+100*j.s.high ≤ v) (vb : v ≤ b)
    (life : staysOn (g:=g) j o x u v) (met : joining (g:=g) j o x D c) :
    ∃ t ∈ Set.Icc c v, firm (g:=g) j o x D a t ∧
       staysOn (g:=g) j o (near j.A x D) c t := by
  have au := le_self_add.trans start
  have uc := le_self_add.trans warm
  have cv := le_self_add.trans room
  have past (h : staysOn (g:=g) j o (near j.A x D) u c) :
      ∃ t ∈ Set.Icc c v, firm (g:=g) j o x D a t ∧
        staysOn (g:=g) j o (near j.A x D) c t :=
    ⟨c,⟨le_rfl,cv⟩,.inl ⟨met.2,u,au,warm,fun z k => life z ⟨k.1,k.2.trans cv⟩,h⟩,
      fun z k => h z ⟨uc.trans k.1,k.2⟩⟩
  rcases R.story (start.trans uc) (cv.trans vb) met.1 with prior|⟨p,q,d,gift⟩
  · exact past fun z h => prior z ⟨start.trans h.1,h.2⟩
  rcases le_total q u with earlier|uq
  · exact past fun z h => gift.kept z ⟨earlier.trans h.1,h.2⟩
  rcases le_total (q+100*j.s.high) c with early|late
  · exact ⟨c,⟨le_rfl,cv⟩,.inl ⟨met.2,q,au.trans uq,early,
      fun z k => life z ⟨uq.trans k.1,k.2.trans cv⟩,gift.kept⟩,
      fun z k => gift.kept z ⟨gift.latest.trans k.1,k.2⟩⟩
  let t := q+100*j.s.high
  have tv : t ≤ v := (add_le_add_left gift.latest _).trans room
  have arc := freshRun R gift
    (v:=t) (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    le_self_add (tv.trans vb)
  have held : staysOn (g:=g) j o (near j.A x D) q t := fun z h =>
    stillHere (arc.during le_rfl h.1 h.2) (gift.kept _ ⟨le_rfl,gift.latest⟩)
  have seen := meetingKept R start warm late (tv.trans vb)
    (L.run au (uc.trans late) (tv.trans vb) (fun z h => (life z ⟨h.1,h.2.trans tv⟩).2))
    (arc.during gift.latest late le_rfl) met.1 met.2
  exact ⟨t,⟨late,tv⟩,.inl ⟨seen,q,au.trans uq,le_rfl,
    fun z h => life z ⟨uq.trans h.1,h.2.trans tv⟩,held⟩,
    fun z h => held z ⟨gift.latest.trans h.1,h.2⟩⟩


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

