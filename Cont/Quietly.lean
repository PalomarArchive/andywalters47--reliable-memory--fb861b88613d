module

public import Cont.Lock

/-! The raw request of the library with the rule for a caller which is not bold: a request which is up is marked first and taken back
at the next such call. All other calls are the calls of the old rule. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open Twelve Seventeen

def requestStep' (near seen offering : Bool) (q : Request) : Request := guardedStep near seen offering q

/-- A call without a live offer in sight of a neighbour. -/
theorem idle_shut (near : Bool) (q : Request) : requestStep' near true false q = shut near q := by
  simp [requestStep',guardedStep]

/-- **Two such calls lock.** -/
theorem shut_twice (n n' : Bool) (q : Request) : shut n (shut n' q) = rearmed := by
  have a : ¬settled (shut n' q) := by
    unfold shut
    split
    · exact fun h => h.2 rfl
    · exact fun h => absurd h.1 (by decide)
  rw [shut,ite_eq_right (fun h => a h.2)]

/-- No change for a cell with a live offer. -/
theorem offer_same (near seen : Bool) (q : Request) : requestStep' near seen true q = requestStep near seen q :=
  guarded_free _ _ (.inl rfl)

/-- The bounds of `request_bounds`. -/
theorem bounds_same (q : Request) (near seen offering : Bool) :
    hard q ≤ hard (requestStep' near seen offering q)+1 ∧ quick q ≤ quick (requestStep' near seen offering q)+1 ∧
      (near = true → hard (requestStep' near seen offering q) = 603) := guarded_bounds q near seen offering

end Gacs.Paper.SteadyBirth
