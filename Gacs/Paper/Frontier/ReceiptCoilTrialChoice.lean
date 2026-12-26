module

public import Gacs.Paper.Frontier.ReceiptCoilTrialAges

/-! §19.4. One physical test survives all the charged age intervals. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
variable {both : Bool}

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi cut u b : Time}
  {pivot i n base m : ℕ}
variable (strip : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)
  (cal : Reserve.Mouth.Agenda j o lo hi n cut) (large : Live.margin j.s ≤ base)
include strip on cal large

theorem trialChoice (bill : paidRisks j o lo hi cut i base n) :
    ∃ m, base ≤ m ∧ m ≤ n ∧
    ∀ u, Risk j o lo hi cut i base n u → heightAt j o i u ≤ m →
      heightAt j o i u + Live.quiet j.s ≤ m := by
  obtain ⟨count,beginAt,length,budget,cover⟩ := bill
  let start (k : Fin count) := heightAt j o i (max (EarlyStrip.margin j lo) (beginAt k))
  let plot (k : Fin count) := Finset.Ico (start k) (start k + blockCost j.s (length k))
  have someAge : ∃ m ∈ Finset.Icc base n, m ∉ Finset.univ.biUnion plot := by
    by_contra! h
    have subset : Finset.Icc base n ⊆ Finset.univ.biUnion plot := fun x hx => h x hx
    have bound := (Finset.card_le_card subset).trans Finset.card_biUnion_le
    simp [plot,Nat.card_Ico,Nat.card_Icc] at bound
    omega
  obtain ⟨m,days,outside⟩ := someAge
  obtain ⟨left,right⟩ := Finset.mem_Icc.mp days
  refine ⟨m,left,right,?_⟩
  intro v risk cap
  by_contra! fresh
  obtain ⟨k,span⟩ := cover v risk
  exact outside (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,
    Finset.mem_Ico.mpr (chargeTrial strip on cal large risk span cap fresh)⟩)

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
