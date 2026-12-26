module

public import Gacs.Paper.Uniform.LiveCallerLast

/-! §19.1. The literal three-age expansion issues the chosen local copy at one paid age, with no later instruction to that destination in the same pass. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun
open Systematic.ReadBack Twenty
variable {w : Visit} {n k t r : ℕ}
namespace Last

def date (a : Parity.Shape) (i : ℕ) (b : Bool) := 2*a.N+3*tick a i b+1

variable (a : Parity.Shape) (lo i : ℕ) (b : Bool) (pre : Orders)

theorem budget (valid : b = true → a.target i < 8) :
    date a i b < 2*a.N + 3*a.duration := by
  have := limit a i b valid
  unfold date; omega

theorem exactTick (valid : b = true → a.target i < 8) :
    Syntax.execute a lo (date a i b) i pre =
      write (sink a lo b) (.copy (none,source a b)) := by
  have h := limit a i b valid
  have u : Syntax.stamp a.N (date a i b) = 3*tick a i b+1 := by
    unfold date Syntax.stamp;omega
  rw [Syntax.execute,ite_eq_right (show ¬date a i b < 2*a.N by unfold date;omega)]
  simp only [u,show (3*tick a i b+1)%3=1 by omega,show (3*tick a i b+1)/3=tick a i b by omega,
    h,and_self,ite_true,output]

theorem afterTick (ok : Dedicated a lo) (pos : i < a.N)
    (past : date a i b < t) :
    clearAt (Syntax.execute a lo t i pre) (sink a lo b) := by
  unfold date at past
  rw [Syntax.execute,ite_eq_right (show ¬ t < 2*a.N by omega)]
  dsimp only
  split
  next live =>
    have r := dedicated ok (Syntax.stamp a.N t / 3) i pos
    exact ⟨r.1.1,r.1.2.2 _,silent _ _ _ _ ok.slots
      (by unfold Syntax.stamp at *;omega) live.2⟩
  exact ⟨rfl,rfl,rfl⟩

end Last

end
end Gacs.Paper.Uniform.Live.Caller

