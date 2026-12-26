module

public import Gacs.Paper.Uniform.LiveRecoverForms
public import Gacs.Paper.Uniform.BitBill

/-! §19.5. Legal address tests, with each signed threshold shifted by two colony lengths. In particular, a channel must leave one further position free at the corresponding outside end. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Eleven Twelve Thirteen Fourteen
open Frontier.Binary
set_option synthInstance.maxSize 1024

variable {s : Level} {w : Line}
def tag (k : ℕ) := Gate.upper 0 3 k
def vacant := tag 1

def range (s : Level) (k l u : ℕ) :=
  let addr := Gate.upper 3 (Nat.clog 2 (5*s.Q))
  Gate.both (Gate.both (.invert (tag k)) (tag (k+1)))
    (Gate.both (.invert (addr l)) (addr u))

def allowed (s : Level) :=
  Gate.any (tag 3)
    (.any (range s 3 (s.Q+1) (2*s.Q))
    (.any (range s 4 (3*s.Q) (4*s.Q-1))
    (.any (range s 5 s.Q (2*s.Q))
    (.any (range s 6 (3*s.Q) (4*s.Q))
          (range s 7 (2*s.Q) (3*s.Q))))))

private theorem enough : 3 + Nat.clog 2 (5*s.Q) ≤ Frontier.Binary.width s := by
  rw [Fabric.control_width]
  omega

theorem rangeFits (k l u : ℕ) (a : k < 8) (b : l ≤ 5*s.Q) (c : u ≤ 5*s.Q) :
    Gate.fits (Frontier.Binary.width s) (range s k l u) := by
  have h := enough (s:=s)
  have e := Nat.le_pow_clog (b:=2) (by decide) (5*s.Q)
  exact ⟨⟨⟨by omega,a.le⟩,by omega,a⟩,⟨h,b.trans e⟩,h,c.trans e⟩

theorem allowedFits (s : Level) : Gate.fits (Frontier.Binary.width s) (allowed s) := by
  have h := enough (s:=s)
  have positive := (stages s).1
  refine ⟨⟨by omega,by decide⟩,?_,?_,?_,?_,?_⟩
  all_goals apply rangeFits <;> omega

set_option maxHeartbeats 600000 in
theorem permitted (c : Head s)
    (rank : amount w 0 3 = c.kind.strength)
    (position : amount w 3 (Nat.clog 2 (5*s.Q)) = (c.addr.val+2*s.Q).toNat) :
    Gate.apply w (allowed s) = true ↔ Twelve.legal c := by
  have h := (stages s).1
  have e := c.addr.property
  rw [Set.mem_Ico] at e
  simp only [allowed,range,tag,Gate.any_ok,Gate.both_ok,Gate.invert_ok,Gate.upper_ok,
    rank,position]
  unfold Twelve.legal
  cases c.kind with
  | channel j | growth j =>
    cases j <;> simp only [Kind.strength,usual,arm,↓reduceIte,Bool.false_eq_true] <;> omega
  | member => simp only [Kind.strength,innerAddr];omega
  | _ => simp [Kind.strength]

end Gacs.Paper.Uniform.Live.Recover.Test

