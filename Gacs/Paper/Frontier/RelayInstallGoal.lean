module

public import Gacs.Paper.Frontier.RelayPhysicalGoal
public import Gacs.Paper.Frontier.CallerAperture
public import Gacs.Paper.Uniform.LiveCopyPass

/-! §19.3 → §20.4. Execution of the installed adjacency instruction on
an actual passage. No data, alignment, or prior memory hypothesis. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot

def slotStart (s : Level) (r : Fin 3) (d : Bool) :=
  let V : Live.Visit := ⟨s,0,305⟩
  Wave.origin s r + Eval.unit s + Live.Systematic.pre V r.val + (if d then 4 else 2)*V.code

/-- The rail of the voted row, and the rail a pass loads from it. -/
def rowRail (d : Bool) : ℕ := 2*Live.Slot.flag d

theorem rails (d : Bool) : rowRail d ≠ Live.Ribbon.arg d := by cases d <;> decide

def InstallGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi : Time} {pivot : ℕ} {r : Fin 3}
    (d : Bool), Passage j o lo hi pivot r →
    Performs j o lo hi (slotStart j.s r d) (rowRail d) (Live.Ribbon.arg d)
      (fun z => (Caller.bank a.frame j.n z).narrow (rowRail d))
      (fun z => (Caller.bank a.frame j.n z).narrow (Live.Ribbon.arg d))
end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj