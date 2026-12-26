module

public import Gacs.Paper.Time19.Printed

/-! Read the address-zero random vote back through the physically
written packet. A unanimous retirement cannot leave a present row. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open WorkBand WorkBand.Cycle WorkBand.Loading Stage Stage.Pending
open scoped Classical ENNReal
noncomputable section

set_option maxHeartbeats 1500000
theorem header : Header := by
  intro g j e h init live clear interval
  obtain ⟨b,date,paid,last⟩ := interval
  let a := Ribbon.receiver305 g
  have room := Assembly.receiver.room g
  have cap := Post.firstCut a j e room init
  have home := (machineHome a j b date cap (taskOld g e init)).trans (Nineteen.retained_at j.gridline cap.self).symm
  have good := machineClean a j (o:=e.x) (lo:=seedAt j.s e.u) (hi:=h)
  let arg := atMachine a j e.x (seedAt j.s e.u) h
  have data := actualFeeds a j b
  have dry := rimSafe j e room init clear
  have safe := directGuard j e room init clear
  have alive : (j.U.Tr arg).1.kind ≠ .vac := by
    intro gone
    have bye : Doom.agreed j e.x h :=
      fun _ on => (Cycle.gate g e b data good on).trans (decide_eq_true (.inr gone))
    obtain ⟨v,found,_⟩ := Nineteen.actual j.r j.h j.gridline live
    exact expiry j e b room init date.2 last paid dry bye ⟨v,found.1,found.2.1,found.2.2.1⟩
  have up : j.undoomed e.x h := fun _ on =>
    (Cycle.gate_home g e b data good home on).trans (decide_eq_false alive)
  have stop := safeTerminal g e b init date data good home paid clear alive
  have clip : Caller.Clip j e.x (seedAt j.s e.u) h e.v (j.s.Q/2) :=
    ⟨room,b.strip,paid,b.late,up,last,.inr stop,dry,safe⟩
  have final := terminal j e room init clear (clip.alive e.v ⟨last,le_rfl⟩).1
  have old : arg.center.2.1.kind ≠ .vac := by
    change (atMachine a j e.x (seedAt j.s e.u) h).center.2.1.kind ≠ .vac
    rw [home];change (fromRow j.r j.h e.x e.u).2.1.kind ≠ .vac
    rw [← e.before.2.2];exact e.event.2.1
  have code := ending g e b data good init old alive ⟨paid,last,.inr stop,dry,safe,final⟩
  exact appears g e _ rfl code.2

theorem fromPeriod : FromPeriod := by
  intro timing g j e init _ live clear
  obtain ⟨h,b,date,paid,last⟩ := firstHigh j e (Assembly.receiver.room g) init clear
  have cycle : Period g e h := ⟨b,date,paid,last⟩
  obtain ⟨z,copy⟩ := header g j e h init live clear cycle
  obtain ⟨i,k,t,pick,times,here,bit⟩ := timing g j e h init clear cycle
  rw [bit] at copy
  exact ⟨i,pick,k,t,z,times,here,copy⟩

end
end Gacs.Paper.Frontier.Time19
