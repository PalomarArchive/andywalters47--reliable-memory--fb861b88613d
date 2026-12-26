module

public import Vote.Held
public import Vote.Bridge

/-! CLAUDE_1, 23 December 2026. §§19.11, 20.2. The vote of two undamaged passes with the mask chosen by
the caller, so that the same mask can also avoid a strike after the vote. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}


open Banks.Patch
variable {h : Plan e} {i : ℕ} {u t v : Time} {bit value : Bool} {m : Fin 3}

open Live.Desk
variable {z₀ : Ten.Input j.U.S} {p : Banks.Place j.s} {d : Banks.Digit j.s (picked g).degree}

variable {scar : Fin 2 → ℕ}

/-- `four` with the mask given beforehand. -/
theorem fourAt (h : Plan e) (both : Twin h z₀ m) (space : Covered h scar) :
    ∃ snap, Four h z₀ snap scar ∧
      ∀ p : Banks.Place j.s, Twenty.outside scar p.val → ∀ d : Banks.Digit j.s (picked g).degree, Path h (Banks.column p d) snap := by
  obtain ⟨snap,seen⟩ := reading h
  have regs := receipts both space
  refine ⟨snap,⟨seen,?_,fun k dry => accepted h dry,?_,?_,?_⟩,?_⟩
  · intro p away d t date
    obtain ⟨u,pair⟩ := regs p away d
    exact pair.station seen date.1 date.2
  · rintro ⟨k,wet⟩ l dry
    have early : ¬risk e (h.ca 2) (h.cb 2) := fun hit => h.across 2 k hit (not_not.mp wet)
    refine nearWord (scar:=scar) (coin h) _ fun p away => ?_
    refine symbolAt _ Slot.buffer p _ fun d => ?_
    obtain ⟨u,pair⟩ := regs p away d
    exact buffered early (space p away d) pair dry
  · intro p away
    refine (congrFun (Banks.observedRail (picked g) j _) p).trans (symbolAt _ markedSlot p _ fun d => ?_)
    obtain ⟨u,pair⟩ := regs p away d
    exact pair.marked seen
  · intro k dry p away
    refine (congrFun (Banks.observedRail (picked g) j _) p).trans (symbolAt _ (Slot.vote k.val) p _ fun d => ?_)
    obtain ⟨u,pair⟩ := regs p away d
    exact vote dry pair seen z₀
  · intro p away d
    obtain ⟨u,pair⟩ := regs p away d
    exact pair.path.later (((pair.early 2).trans ((h.process 2).order.trans seen.past)).le) seen.until

/-- **The vote with a given mask.** -/
theorem voteAt (h : Plan e) (both : Twin h z₀ m) (space : Covered h scar) :
    ∃ snap b, Reading h snap ∧ inHold h z₀ b snap scar := by
  obtain ⟨snap,f,path⟩ := fourAt h both space
  obtain ⟨b,ok⟩ := held h f path
  exact ⟨snap,b,f.seen,ok⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any.voteAt
