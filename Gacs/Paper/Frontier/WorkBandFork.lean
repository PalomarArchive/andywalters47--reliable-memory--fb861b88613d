module

public import Gacs.Paper.Frontier.WorkBandAllJobsRetire
public import Gacs.Paper.Frontier.WorkBandWait
public import Gacs.Paper.Frontier.WorkBandAllJobs
public import Gacs.Paper.Frontier.WorkBandScar

/-! §16.4. On the installed receiver a repeated packet and a split retirement each require an actual strike. Raw inputs need not be codewords. -/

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

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}


open Stage.Pending


def remainingWait (e : j.Pending) :=
  e.remaining ∧ ∃ w v, e.Record e.v w v ∧ 3*j.s.high ≤ w ∧
    j.protectedBand e.y e.a (leadIn j.s w) e.v ∧
    ((¬e.roomAt w ∧ ∃ u z, e.Successive u z w ∧ scar e u w) ∨
     (e.roomAt w ∧ e.Focus w ∧ scar e w e.v))

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
open _root_.Gacs.Paper.Frontier.WorkBand.Cycle
variable (e : j.Pending) {v₀ : Time}

variable (f : Gap15.funded j.s) (wide : Lift21.wideEnough ≤ j.s.plan.R)
include f wide

theorem cleanEarly (d : e.Record e.v w v₀) (cost : 3*j.s.high ≤ w)
    (early : e.roomAt w) (dry : j.clearBand e.y (leadIn j.s w) e.v) :
    ¬ e.unresolved := by
  intro debt
  obtain ⟨t,dis⟩ := d.dry_dissent f wide debt cost early dry
  have start := (d.settled_before cost _ ⟨le_rfl,le_self_add.trans (seed_date cost).le⟩).2
  have pass : Stretch j e.y (seedAt j.s w) t (j.s.Q/2) :=
    ⟨(e.body f dis.2.1.1.2).localize,room_of_width _ wide,start.opening,Ballot.lead_time dis.2.1.2.1,dis.2.1.2.2⟩
  exact trueRetirement a j pass dis.2.2

theorem casesLeft (h : e.traceWork) : remainingWait e := by
  obtain ⟨rem,w,v,rec₀,early,guard,why⟩ := h
  refine ⟨rem,w,v,rec₀,early,guard,?_⟩
  rcases why with ⟨late,u,z,s⟩|⟨timely,focus⟩
  · refine .inl ⟨late,u,z,s,located e s.guard rec₀.order ?_⟩
    intro dry
    obtain ⟨t,_,go,miss⟩ := repeatedInput a j e f wide s dry rec₀.order
    have path : Stretch j e.y (seedAt j.s u) t (j.s.Q/2) :=
      ⟨(e.body f go.1.2).localize,room_of_width _ wide,(Caller.early e s s.initial).opening,
        Caller.firstTime e s go,go.2.2⟩
    have here : u ∈ Set.Icc (seedAt j.s u) t :=
      ⟨le_self_add.trans (seed_date s.initial).le,go.1.1⟩
    exact miss ⟨_,congrArg (fun x : j.U.S => x.2.1)
      (machineHome a j path here s.repeated.old.1.1 s.repeated.active),actualFeeds a j path⟩
  exact .inr ⟨timely,focus,located e guard le_rfl
    (fun dry => cleanEarly a j e f wide rec₀ early timely dry rem.1)⟩

end Loading

end
end Gacs.Paper.Frontier.WorkBand
