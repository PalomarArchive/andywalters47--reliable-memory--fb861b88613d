module

public import Gacs.Paper.Frontier.ReceiptReverseFront

/-! §18.1. A leading label first appearing after five upper dwells free of that label supplies a true two-dwell exposure. The comparison is only to the old stamp, without reading any future latch or clearing the network. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

local notation "L" => lane A axis takeAt
variable {w b d : Time} (run : Service A axis takeAt lo hi q)
    (size : 2 ≤ q) (quick : Quick A (axis (q-1)) lo hi)
    (start : lo ≤ w)
include run size quick start

theorem newFront (front : p.home = q-1) (paid : w+5*A.M.P.upper ≤ b)
    (last : b ≤ hi) (born : switch A.h (axis (q-1)) b)
    (fresh : ∀ r ∈ Set.Ico w b, L r (q-1) ≠ some p)
    (new : L b (q-1) = some p) :
    Signal A axis takeAt hi (q-1) b := by
  have low := start.trans (le_self_add.trans paid)
  have old : L b q ≠ some p := by
    intro seen
    obtain ⟨u,_,left,budget,hit⟩ :=
      oldFirst run size front ((add_le_add_left start _).trans paid) last seen
    exact fresh _ ⟨(lt_of_add_lt_add_right (paid.trans_lt budget)).le,left⟩ hit
  apply endures run quick (by omega) low last born new front
  intro v date endAt soon
  rw [sub_add_cancel]
  intro ack
  obtain ⟨r,t,rb,_,tv,budget,read,off,on⟩ :=
    priorSource (run.run q (by omega) (by omega)) (ack:=fun x => takeAt q x = some p)
      low old date endAt soon ack
  have recent : w ≤ r := by
    have split : w+5*A.M.P.upper = w+4*A.M.P.upper+A.M.P.upper := by ring
    rw [split] at paid
    exact le_self_add.trans (lt_of_add_lt_add_right (paid.trans_lt budget)).le
  have step := run.step q (by omega) (by omega) r t (start.trans recent) (tv.trans endAt) read
  rcases step.ordinary (by omega) with next|⟨_,bad,_⟩
  · exact fresh _ ⟨recent,rb⟩ ((next.source _ on).resolve_right (fun h => off h.1))
  omega

/-- The test for a new epoch can inspect just the age or any other set of new leading labels.
A five-dwell exclusion interval, rather than a fresh empty channel, is enough. -/
theorem picked (check : Token → Prop) (flush : w+5*A.M.P.upper ≤ d)
    (cold : ∀ r ∈ Set.Icc w d, ∀ p, L r (q-1) = some p → p.home = q-1 → ¬check p)
    (later : d ≤ t) (done : t ≤ hi)
    (observed : ∃ p, L t (q-1) = some p ∧ p.home = q-1 ∧ check p) :
    ∃ b ∈ Set.Ioc d t, Signal A axis takeAt hi (q-1) b := by
  have early := le_self_add.trans flush
  let col := run.run (q-1) (by omega) (by omega)
  obtain ⟨v,b,db,bt,_,_,_,present,sw,silent⟩ :=
    broke col (ack:=fun z => ∃ p, takeAt (q-1) z = some p ∧ p.home = q-1 ∧ check p)
      (start.trans early) (by
        rintro ⟨p,eq,loc,on⟩
        exact cold d ⟨early,le_rfl⟩ p eq loc on) later done observed
  obtain ⟨p,atB,home,hit⟩ := present
  refine ⟨b,⟨db,bt⟩,newFront run size quick start home (flush.trans db.le) (bt.trans done)
    sw ?_ atB⟩
  intro r h tag
  rcases le_total r d with m|m
  · exact cold _ ⟨h.1,m⟩ p tag home hit
  exact silent r ⟨m,h.2⟩ ⟨p,tag,home,hit⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


