module

public import Gacs.Paper.Uniform.LiveAdjRead
public import Gacs.Paper.Uniform.LiveColour
public import Gacs.Paper.Uniform.LiveRecoverQuietValidate
public import Gacs.Paper.Uniform.LiveRecoverSchedule
public import Gacs.Paper.Uniform.LiveParityLiteral

/-! §§13.3,19.1. Isolated candidate dispatcher, leaving the broad bank and every other operation unchanged. This is a Plan, before proving its instruction text or promoting it to the machine. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

namespace Receiver
open Parity Recover.Tree
variable {s : Level} {u H t z l b i k : ℕ} {d : Test.Point.Addr}

def narrow (u : Need) := if pending u then launch u else if u.scope.number = 7 then HomeBand.write u else RelayVote.direct u
def program (u : Need) : Rows := ⟨Syntax.broad u,narrow u⟩
def plan (setup : ℕ) : Access.Plan := ⟨.guarded,setup,program⟩

theorem small (h : b < 30) : (out b).val = 2*b := by
  rw [out];dsimp [Live.low,Slot.box];exact Nat.mod_eq_of_lt (by unfold Slot.boxes;omega)

theorem below (h : b < 30) : (out b).val < 60 := by rw [small h];omega

theorem quietOrder (free : Reserved k) (h : d.val < 60) (away : k ≠ d.val) :
    Still k (orders s H l d) :=
  free.raw.join (Test.finalQuiet free h away _ _)

theorem quietAt (free : Reserved k) (h : d.val < 60) (away : k ≠ d.val) :
    (atAge s H l d t i).action k = .keep := by
  rw [atAge]
  split
  · rw [gated];split
    · exact quietOrder free h away _ _
    rfl
  rfl

theorem before (h : t ≤ 2*s.Q) : atAge s H l d t i = {} := by
  rw [atAge,Nat.sub_eq_zero_of_le h]
  exact ite_eq_right (by omega)

theorem after (h : 2*s.Q+3*limit s H ≤ t) : atAge s H l d t i = {} := by
  unfold atAge;dsimp only
  exact ite_eq_right (by omega)

theorem between (e : z < limit s H) (lft : 2*s.Q + 3*z ≤ t) (rgt : t < 2*s.Q+3*(z+1)) :
    atAge s H l d t i = if t = 2*s.Q+3*z+1 then gated s H l d z i else {} := by
  unfold atAge;dsimp only
  rw [show (t-2*s.Q)/3=z by omega];split_ifs <;> first | rfl | omega

theorem chosen (e : u < 30) (f : b < 30) (t : ℕ) (i : ℤ) :
    (program ⟨s,i,t,.complement,true,whole u,whole b⟩).narrow =
      atAge s (panel s Access.fixed) u (out b) t i.toNat := by
  let q : Need := ⟨s,i,t,.complement,true,whole u,whole b⟩
  change narrow q = _
  rw [narrow,ite_eq_left (show pending q from ⟨rfl,rfl,e,f⟩)]
  rfl

end Receiver

end
end Gacs.Paper.Uniform.Live.Recover

