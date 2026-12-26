module

public import Gacs.Paper.Frontier.ChargeSeries

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

variable (b : Zone j o lo hi pivot α β)
variable {f : ℕ → Bool} {pre : ℕ → ℕ → Orders}
include b

theorem writeSeries (dst : l < 30 ∨ l = drawSlot)
    (first : α ≤ d) (last : d + Pulse.fee j.s ≤ β)
    (run : runs a j o lo hi d (d + Pulse.fee j.s) (accepts a j d l pre))
    (on : staged a j o lo hi d f) :
    stripe a j l (row a j o lo hi (d+Pulse.fee j.s)) =
      (packet a j).code.encode (group a j f) := by
  let A := Header.atLevel j.s l
  let n := d+2*j.s.Q
  have paid : Paid j.s A (Live.low l) (Pulse.fee j.s) := by
    rcases dst with h|rfl
    · exact Pulse.header a.scale h
    exact Pulse.draw a.scale
  have fits : n + 3*A.duration ≤ d + Pulse.fee j.s :=
    (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left paid.price d)
  have work : A.Phase (Live.low l) (series a j o lo hi n) 0 := by
    unfold Shape.Phase
    rw [paid.size]
    refine seriesSteps a j b run (by exact first.trans (Nat.le_add_right _ _))
      (fits.trans last) (Nat.le_add_right _ _) fits ?_ ?_
    · intro z _
      have good := dedicated paid.toDedicated z
      rwa [paid.size] at good
    intro z hz i w x y
    exact Pulse.gate paid.size z hz x y (pre w i)
  have bounds : Header.Bounds j.s.Q (54*j.s.P) (checks j.s) (Live.low l)
      (Live.high l) (degree j.s a.degree) := by
    rcases dst with h|rfl
    · exact Header.payable j.s a.scale (by omega)
    exact Pulse.drawBounds a.scale
  have w := Header.encoded (X:=fun _ : Fin 1 => series a j o lo hi n)
    (t:=0) bounds (fun _ => work)
  rw [unpack a j on] at w
  refine Eq.trans (sameStripe a j (l:=l) (m:=l) _ (series a j o lo hi n (0+A.duration)) ?_) w
  intro i yes bit
  rw [zero_add]
  apply holdIn a j b run yes (store _ dst _) (by omega) last (by omega) fits
  intro t left right
  have off : accepts a j d l pre t i = {} := by
    rw [accepts,Syntax.execute]
    simp only [show (Header.atLevel j.s l).N = j.s.Q from rfl,ite_eq_right (by unfold n at left;omega :
      ¬t-d < 2*j.s.Q)]
    exact ite_eq_right (by unfold Syntax.stamp;unfold n A at left;omega)
  rw [off];exact ⟨rfl,rfl,rfl⟩

theorem commission (c : Option (Fin 3)) :
    runs a j o lo hi (start j.s c) (start j.s c+Pulse.fee j.s)
      (accepts a j (start j.s c) (slot c) (prep j.s c)) := by
  intro i on q v l h call first last
  have p := paid j.s b.room c
  have := (stages j.s).1
  have y := beforeStep a j b on l h call (p.1.trans first) (by omega)
    (tick _ b.room i c first last)
  rw [issued] at y
  exact y

theorem prepareAt (c : Option (Fin 3)) (on : i < j.s.Q) (l : lo < q) (h : v ≤ hi)
    (call : PhysicalRead j.A (point j o i) q v)
    (first : start j.s c ≤ heightAt j o i q) (last : heightAt j o i q < start j.s c+2*j.s.Q) :
    EffectAt a j o i q v (prep j.s c (heightAt j o i q) i) := by
  have about : 2*j.s.Q ≤ Pulse.fee j.s := by simp only [Pulse.fee,Visit.code];omega
  have m := commission a j b c i on q v l h call first (by omega)
  rw [accepts,Syntax.execute,show (Header.atLevel j.s (slot c)).N = j.s.Q from rfl,ite_eq_left (show heightAt j o i q-start j.s c < 2*j.s.Q by omega)] at m
  exact m


theorem paidOps {p : Fin 3} :
    runs a j o lo hi (enter j.s p) (leave j.s p) (turn j.s p) := by
  intro i on q v l h call left right
  have bill := sequence j.s p
  rw [←running left right]
  exact afterStep a j b on l h call (bill.inTime.trans left)
    (right.trans_le (bill.endTime.trans (bill.combine.trans bill.full.le)))


end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
