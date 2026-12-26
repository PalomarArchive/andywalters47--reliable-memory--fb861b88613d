module

public import Gacs.Paper.Frontier.ReceiptRecord

/-! §19.4. While the latch listens, a stated age must be backed by a read. On simultaneous stop the old accepted word survives and suppression clears exactly the rejected side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post

def covered (s : Level) (d : Bool) (z : Latch) :=
  !((z.port d).age.isNone || Live.mask s (z.port d))

def evidence (s : Level) (d : Bool) (z : Latch) (bit expected : Bool) :=
  if z.receiving then (z.port d).age.isSome = true → bit = expected
  else bit = (covered s d z && expected)

def twin (s : Level) (v : Ten.Input View) (d : Bool) :=
  (offer s v d).age.isSome = true → (offer s v d).util.isSome = true

theorem empty (s : Level) (d bit expected : Bool) : evidence s d {} bit expected := by
  intro h
  contradiction

variable {s : Level} {v : Ten.Input View} {d bit wanted : Bool}

theorem lock (done : v.center.old.latch.receiving = false)
    (ok : (Store.latch s).ok v.center.old.latch) :
    snapshot s v = v.center.old.latch := by
  simp only [snapshot,hear,done,Bool.not_false,Bool.true_or,ite_true]
  exact (Store.latch s).read _ ok

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading
