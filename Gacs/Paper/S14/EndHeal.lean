module

public import Gacs.Paper.S14.Healing

/-! Algorithms 14.19 and 14.21, including the
printed modulus U. Consequences for the central
gap in part 4 and a live obstacle in part 5 of the
proof of 17.2. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Repair s)) (j : Bool)

def edgeDistance (x : Head s) := |endAddr s j - x.addr.val % (s.U:ℤ)|

def endGuard :=
  exposed (repairCells u) j ∧ 0 < edgeDistance j u.center.toHead ∧
    edgeDistance j u.center.toHead ≤ healSpan ∧ u.center.kind = .member

def endOffer : Option Bool :=
  if endGuard u false then some false
  else if endGuard u true then some true
  else none

def endHeal (old : Bool → Kind) : Bool → Kind :=
  match endOffer u with
  | none => old
  | some d => Function.update old d .member

/-- Despite its use of U instead of Q, the end
test gives exactly the usual distance for every
valid member address. -/
theorem actual_end (x : Cell s) (k : x.kind = .member) (a : valid x) :
    edgeDistance j x.toHead = |endAddr s j-index x.toHead| := by
  have p := a.1
  simp only [Twelve.legal,k,innerAddr] at p
  have l : s.Q < s.U := by
    have := (stages s).1
    unfold Level.U
    omega
  unfold edgeDistance index
  rw [Int.emod_eq_of_lt p.1 (by omega),Int.emod_eq_of_lt p.1 p.2]

/-- The end-healing assignment advertises a
Member wish, changing no other wish. It makes no
assignment to the live rival's state. -/
theorem advertises (old : Bool → Kind) (w : endOffer u = some j) :
    endGuard u j ∧ endHeal u old j = .member ∧ endHeal u old (!j) = old (!j) := by
  unfold endHeal
  rw [w]
  refine ⟨?_,by simp,by cases j <;> simp⟩
  unfold endOffer at w
  split_ifs at w <;> simp_all

/-- No live rival invokes Adapt through the
literal 14.19 caller of 14.20, regardless of the
preceding End-heal advertisement. -/
theorem blocked_heal (w : Counter p₁) (l : u.center.kind.live) :
    healAction u j w = .none := by
  simp [healAction,healCall,l.2]

/-- If the missing member is at Q/2 with both
neighbors in the correct positions, the "towards"
test fails on both sides. This test already prevents
either side from reviving the center. -/
theorem broken_center (w : Counter p₁) (p : (u.side j).addr.val = center s+sign j) :
    ¬acceptHeal u j ∧ healAction u j w = .none := by
  have a : ¬towards j (u.side j).toCell := by
    cases j <;> simp [towards,p,sign]
  simp [healAction,healCall,picks_heal,acceptHeal,a]

/-- Also the member immediately beside
the missing center is too far from either end for
End-heal to signal at that gap. -/
theorem central_distance (x : Cell s)
    (p : x.addr.val = center s + sign j) (b : Bool) :
    (healSpan:ℤ) < edgeDistance b x.toHead := by
  have l := (stages s).1
  have u : s.Q < s.U := by unfold Level.U; omega
  unfold edgeDistance
  rw [p,Int.emod_eq_of_lt (by cases j <;> simp [center,sign] <;> omega)
    (by cases j <;> simp [center,sign] <;> omega)]
  rw [lt_abs]
  cases j <;> cases b <;> simp [endAddr,center,sign,healSpan,delta] <;> omega

/-- A left-hand donor still advertising Latent
does not beat a latent center in (14.1). -/
theorem weak_heal (l : u.center.kind = .latent)
    (p : (u.side false).wish true = .latent) : ¬acceptHeal u false := by
  intro g
  have h := g.2.2.2.2.2.2.1
  simp [stronger,repairActors,intended,l,p] at h

end
end Gacs.Paper.Fourteen
