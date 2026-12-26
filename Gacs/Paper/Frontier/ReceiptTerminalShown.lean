module

public import Gacs.Paper.Frontier.ReceiptTerminalSame
public import Gacs.Paper.Frontier.ReceiptFenceShown

/-! §18.1 through §20.7. The active guard keeps the first agreed input even if the next wave meets the trailing receipt of a previous wave at its destination. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Loading Loading.Post Caller.Field ClearLine Reserve Reserve.Mouth

namespace Landing
set_option maxRecDepth 3000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)
  {o : ℤ} {k : Bool} {f : Live.Field} {lo hi beginAt base : Time}

theorem priorAt (p : Prior a j o k f lo base hi) :
    Checkpoint.Prior a j o k f lo base hi := by
  refine ⟨p.1,p.2.1,?_⟩
  rintro ⟨i,u,t,h,b,c,on,left,last,read,atSide,here,there,notDone,bad⟩
  exact ((p.2.2 i u t h b c on left last read atSide here there).resolve_left notDone) bad

theorem passAt {start finish anchor cut : Time} {n head : ℕ} {ink : Ribbon.Ink}
    (p : Passage a j o lo k n start finish head beginAt anchor cut ink) :
    Checkpoint.Passage a j o lo k n start finish head beginAt anchor cut ink :=
  ⟨p.path,p.first,p.entered,p.till,p.seed,priorAt a j p.age,priorAt a j p.flag,
    priorAt a j p.data,p.upper,p.lower,p.aliveAt,p.stable⟩

theorem supported {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
    {e : j.Task} {l : Log j.s j.L.S} (src : Supports g j e l) :
    Checkpoint.Supports g j e l := by
  intro i first hi b up cost last
  obtain ⟨n,cut,base,cal,ready,both⟩ := src i first hi b up cost last
  refine ⟨n,cut,base,cal,ready,?_⟩
  intro d
  rcases both d with ⟨u,v,m,s,t,x,p,ink,r,a,h⟩|silent
  · exact Or.inl ⟨u,v,m,s,t,x,passAt _ _ p,ink,r,a,h⟩
  exact Or.inr silent

end Landing

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

