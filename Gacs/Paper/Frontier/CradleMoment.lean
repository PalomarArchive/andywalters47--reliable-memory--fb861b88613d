module

public import Gacs.Paper.Frontier.CradleCall

/-! The first departure above an intervening age is an installation with that exact input age. It cannot have read before the continuous strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}
open Nineteen

open Uniform.Live
variable {d : Bool}

theorem moment : MomentGoal := by
  intro p δ r o d a b i k studio site start stop
  let x := pitch r o i
  have low := (studio.low i site).le.trans start
  have high := stop.trans_le (studio.high i site)
  obtain ⟨t,l,h,stamp,pass,previous⟩ := Seventeen.firstExit
    (P:=fun z => (r.cell z).2.core.val.age.val ≤ k) (x:=x)
    r.ground.regular.right r.ground.regular.finite studio.inside.le low high.not_ge
  obtain ⟨u,act,_,step,warm⟩ := Splice.read r studio site t ⟨l,h⟩ stamp
  change ¬posAge r (pitch r o i) t ≤ k at pass
  have spent : k ≤ posAge r (pitch r o i) u := by omega
  have date := warm (start.trans spent)
  have before : posAge r (pitch r o i) u ≤ k := previous _ date.le act.before
  exact ⟨u,t,date,h,⟨stamp,act,le_antisymm before spent,by omega⟩,fun _ wt => previous _ wt.1 wt.2⟩

end
end Gacs.Paper.Frontier.Cradle.Splice

