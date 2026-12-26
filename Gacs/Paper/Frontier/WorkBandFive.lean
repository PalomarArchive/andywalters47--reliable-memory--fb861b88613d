module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandStampGate

/-! §§19–20. The five actual clear tests and the reusable cycle agree on one selected run, its exact physical time map and its output. Every premise is about input coverage or end geometry. No run, vote or interpreter result remains as a premise. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
variable (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val} (e : j.Task)
   (b : Stretch j e.x lo hi pivot) {arg : Ten.Input j.U.S}

def neighborhoodAt (arg : Ten.Input j.U.S) :=
  Twenty.guarded j.r j.h e.x e.a true →
  ∃ t, e.u < t ∧ t+j.s.next.low/4 ≤ e.v ∧
    arg = Ten.neighborhood j.U.L j.s.next.B (atTime (decoded j.r j.h) t) e.x

variable (init : j.startBirth) (date : e.u ∈ Set.Icc lo hi)
    (data : Two j e.x lo hi arg) (clean : j.proper arg)
    (alive : (j.U.Tr arg).1.kind ≠ .vac) (endAt : Landing (goal:=goal) e lo hi)
include b init date data clean alive endAt

theorem five (home : arg.center = fromRow j.r j.h e.x e.u) :
    ∃ out : j.Output, out.input = arg ∧ out.output = carried (lo:=lo) (hi:=hi) goal e arg ∧
      Five Assembly.receiver goal e out ∧
      Ribbon.encoded (p:=(Ribbon.receiver305 goal).frame) (n:=j.n)
        (Ribbon.receiver305 goal).scale (block j.s j.L j.h e.x e.v) out.output := by
  let a := Ribbon.receiver305 goal
  have hit := Loading.Post.firstCut a j e (Assembly.receiver.room goal) init
  have old : arg.center.2.1.kind ≠ .vac := by rw [home,←e.before.2.2];exact e.event.2.1
  obtain ⟨finish,kept⟩ := ending goal e b data clean init old alive endAt
  have choice : ∃ r : Fin 3, Feeds j e.x lo hi r arg := by
    rcases data.1 0 1 (by decide) with h|h
    · exact ⟨0,h⟩
    exact ⟨1,h⟩
  obtain ⟨r,feed⟩ := choice
  let q := b.period r
  have dates := Loading.Post.enclosed a j e q hit date.2 endAt.first
  obtain ⟨boot,steps,time,action⟩ :=
    work305 goal q e arg (Finish.toss a j e.x lo hi) dates feed clean
  exact ⟨⟨arg,carried (lo:=lo) (hi:=hi) goal e arg,q.dates,q.stop⟩,rfl,rfl,
    ⟨⟨arg,clean.1,rfl,boot⟩,steps,time,action,finish⟩,kept⟩

theorem repeated (home : arg.center = fromRow j.r j.h e.x e.u)
    (common : neighborhoodAt goal e arg) :
    ∃ out, Run Assembly.receiver goal e out ∧ out.input = arg ∧
      Ribbon.encoded (p:=(Ribbon.receiver305 goal).frame) (n:=j.n)
        (Ribbon.receiver305 goal).scale (block j.s j.L j.h e.x e.v) out.output := by
  obtain ⟨out,same,_,proof,encoded⟩ := five goal e b init date data clean alive endAt home
  subst arg
  exact ⟨out,composed Assembly.receiver goal e out init home clean.1 proof common,rfl,encoded⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
