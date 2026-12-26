module

public import Gacs.Paper.Frontier.ReceiptDateFirst

/-! §18.1. Order of the first actual copies proves a clean dating cut behind the leading marker. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen ClearLine
open Live.Mail Live.Mail.Drain
namespace Freshness
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ} {clock : ℤ → Time → ℕ}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper

variable {base : Time}
    (run : Service A axis takeAt lo hi q)
    (issued : Stamps A axis takeAt lo hi q clock)
variable (flame : Enabled A axis takeAt lo hi q)
    (leaseFee : Charges A axis takeAt lo hi q)
    (size : 2 ≤ q) (last : base ≤ hi) (label : NewMark clock q lo A.M.P.upper p)
    (here : Visit A axis takeAt clock q lo base p i t)

include run last label here

/-- Either the next site already showed the leading stamp after this commit
or the sender necessarily keeps it until the next site has had a call. -/
theorem sendNext (on : q-1 ≤ i ∧ i < 2*q-1) (room : t+2*H ≤ base) :
    ∃ r ∈ Set.Icc t (t+2*H), L r (i+1) = some p := by
  by_contra none
  have lost : ∀ r ∈ Set.Icc t (t+2*H), L r (i+1) ≠ some p := fun r h e => none ⟨r,h,e⟩
  have after := ((le_self_add.trans (beforeClear q lo H)).trans here.after.le : lo ≤ t)
  obtain ⟨u,_,earlier,near,turn⟩ := serviceAt run (i:=i+1) (by omega)
    (add_le_add_left after (2*H)) (room.trans last)
  have tu := (lt_of_add_lt_add_right near).le
  have old : L u i = some p := by
    by_contra gone
    obtain ⟨d,r,tr,ru,_,call,prior,out⟩ := arose (run.run i (by omega) (by omega))
      (ack:=fun z => takeAt i z ≠ some p) after
      (not_not.mpr here.tag) tu (earlier.le.trans (room.trans last)) gone
    have td := le_of_not_gt (fun e => call.stable _ e tr here.step)
    have live := run.step i (by omega) (by omega) d r (after.trans td)
      (ru.trans (earlier.le.trans (room.trans last))) call
    have eq := label.home
    exact out (live.waitFor (not_not.mp prior) (by omega)
      (lost d ⟨td,call.before.le.trans (ru.trans earlier.le)⟩))
  apply lost (t+2*H) ⟨le_self_add,le_rfl⟩
  exact flowMax turn (fun _ h => (run.legal _
    ⟨after.trans le_self_add,room.trans last⟩ h).stop) (by simpa using old) label.home (by omega)

include issued flame leaseFee size

/-- First appearances in the receiving row strictly follow each other. The
receiver may have arbitrary old dates, pending observations and phases. -/
theorem advance (on : q-1 ≤ i ∧ i+1 < 2*q-1) (room : t+2*H ≤ base) :
    ∃ d ≤ t+2*H, Visit A axis takeAt clock q lo base p (i+1) d := by
  obtain ⟨r,dates,showing⟩ := sendNext run last label here (by omega) room
  have clear := here.after.le.trans dates.1
  have rh := dates.2.trans (room.trans last)
  have young : ∀ z ∈ Set.Icc (shelf q lo H) (clearBy q lo H), L z (i+1) ≠ some p := by
    intro z h hit
    have before := throughShelf run issued flame leaseFee size (clear.trans rh) h label.home hit on.2
    rw [label.home] at before
    exact label.new.not_ge before
  obtain ⟨u,d,low,dr,near,call,gone,tag,step,prior⟩ :=
    broke (run.run (i+1) (by omega) (by omega)) (ack:=fun x => takeAt (i+1) x = some p)
      (le_self_add.trans (beforeClear q lo H)) (young _ ⟨le_self_add,le_rfl⟩) clear rh showing
  have start := (lt_of_add_lt_add_right near).le
  have early := (beforeShelf q lo H).trans start
  have fromLeft : L u i = some p := by
    simpa using supplied run (i:=i+1) (p:=p) (by omega) early (dr.trans rh) call gone tag
  have tu := le_of_not_gt (fun e => here.prior _ ⟨start,e⟩ fromLeft)
  have td := tu.trans call.before.le
  refine ⟨d,dr.trans dates.2,low,step,tag,?_,
    carry run issued (by omega) (early.trans call.before.le) last step ?_ (by simpa only [add_sub_cancel_right] using here.dated.after td)⟩
  · intro z h
    rcases le_total z (clearBy q lo H) with e|e
    · exact young _ ⟨h.1,e⟩
    exact prior _ ⟨e,h.2⟩
  intro x h
  have eq := Option.some.inj (h.symm.trans tag)
  rw [eq]
  exact here.dated u ⟨tu,call.before.le.trans (dr.trans (dates.2.trans room))⟩ _ fromLeft
end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


