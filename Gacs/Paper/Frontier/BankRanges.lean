module

public import Gacs.Paper.Frontier.BankPass

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}

def sentTo (s : Level) (r : Fin 3) (u i : ℕ) : Need :=
  ⟨s,i,u,.complement,false,whole resultSlot,whole (Slot.vote r.val)⟩
def commit (s : Level) (r : Fin 3) (u i : ℕ) :=
  (Recover.Receiver.program (sentTo s r u i)).narrow
def wipeRest (s : Level) (i : ℕ) : Orders :=
  if i = stem s then {} else ({} : Orders).constant resultSlot false
def routeAt (s : Level) (r : Fin 3) (d i : ℕ) :=
  if d < enter s r + (visit s 0).gap then {}
  else if d < duplex s r then copyPair
  else if d < fetch s r then {}
  else if d < reduceAt s r then Ribbon.requested s Slot.buffer resultSlot (d-fetch s r) i
  else if d < printFrom s r then wipeRest s i
  else commit s r (d-printFrom s r) i

theorem dispatch (l : enter s r ≤ d) : turn s r d i = routeAt s r d i := by
  have sep (u : ℕ) : d - enter s r < u ↔ d < enter s r + u := by omega
  have back (u : ℕ) : d - enter s r - u = d - (enter s r + u) := by omega
  unfold turn passWire
  simp only [sep,back]
  unfold routeAt duplex fetch reduceAt printFrom
  have loc : (visit s i).addr.toNat = i := Int.toNat_natCast _
  rw [loc];rfl

theorem available (s : Level) {d : ℕ} (l : opened s ≤ d) (h : d < Crossing.first s) :
    ∃ r : Fin 3, enter s r ≤ d ∧ d < leave s r := by
  change d < opened s + 3*spanOf s at h
  by_cases a : d < opened s + spanOf s
  · exact ⟨0,by simpa [enter] using l,by simpa [leave,enter] using a⟩
  by_cases m : d < opened s + 2*spanOf s
  · refine ⟨1,?_,?_⟩ <;> simp only [enter,leave,Fin.val_one] <;> omega
  refine ⟨2,?_,?_⟩ <;> simp only [leave,enter,show (2:Fin 3).val = 2 from rfl] <;> omega

theorem cutTwo (s : Level) (r : Fin 3) :
    leave s 2 = Crossing.first s ∧ (r=2 → enter s r < duplex s 2) := by
  constructor
  · change opened s + 2*spanOf s + spanOf s = opened s + 3*spanOf s
    omega
  rintro rfl
  exact (Nat.le_add_right _ _).trans_lt (sequence s _).copying

theorem assignTo (s : Level) (r : Fin 3) (u i : ℕ) :
    commit s r u i = Syntax.execute (Header.atLevel s (Slot.vote r.val)) (Live.low (Slot.vote r.val))
      u i (Syntax.prepareNarrow (sentTo s r u i)) := by
  unfold commit
  rw [writer (y:=sentTo s r u i) (.inl rfl) (slotBound (some r)) rfl,Syntax.narrowHeader]
  have addr : (sentTo s r u i).addr.toNat = i := Int.toNat_natCast _
  rw [addr];rfl

theorem cleanPrint (s : Level) (r : Fin 3) (t i : ℕ) (scale : Height.Scale s.plan n)
    (on : i < s.Q) (away : Warp.away k (Slot.vote r.val)) :
    clearAt (commit s r t i) k := by
  rw [assignTo]
  exact Warp.silentOn scale on (slotBound (some r)) _ away
    (Warp.prepared (sentTo s r t i) away).2

end
end Gacs.Paper.Frontier.WorkBand.Banks
