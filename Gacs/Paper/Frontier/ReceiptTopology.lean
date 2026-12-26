module

public import Gacs.Paper.Frontier.ReceiptPeer

/-! §18.1. Index a directed word by distance from its rear. The physical link to the previous position stays on its lane. A link across a full common boundary can only join the outgoing to the incoming lane. -/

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
variable {s : Level} {d l m : Bool} {v : Ten.Input View}

def index (s : Level) (d : Bool) (n : ℕ) := if d then s.Q-1-n else n

theorem within (d : Bool) (h : i < s.Q) : index s d i < s.Q := by
  unfold index
  split <;> omega

theorem reflect (d : Bool) (h : i < s.Q) : index s d (index s d i) = i := by
  cases d <;> simp [index]; omega

def body (j : Stage D δ) (o : ℤ) (d : Bool) := Ten.shift o d j.s.next.B

theorem ahead (j : Stage D δ) (o : ℤ) (d : Bool) (h : i+1 < j.s.Q) :
    Gap15.near j.A (point j o (index j.s d (i+1))) d = point j o (index j.s d i) := by
  cases d
  · exact (j.pitch_next o i).2
  simp only [index,ite_true]
  rw [show j.s.Q-1-i = j.s.Q-1-(i+1)+1 by omega]
  exact (j.pitch_next o _).1

theorem across (j : Stage D δ) (o : ℤ) (d : Bool) :
    Gap15.near j.A (point j o (index j.s d 0)) d =
      point j (body j o d) (index j.s d (j.s.Q-1)) := by
  have h := (stages j.s).1
  cases d <;>
    simp only [Gap15.near,point,Nineteen.place,body,index,Ten.shift,ite_true,Bool.false_eq_true,
      ite_false,show j.A.M.B = j.s.B from rfl,(limits j.s).1,Nat.sub_zero,Nat.sub_self,
      Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,Nat.cast_zero] <;> ring

theorem sameBand (route : pathFrom s v d l m) (pos : i+1 < s.Q)
    (a : v.center.head.addr = index s d (i+1))
    (b : (v.side d).head.addr = index s d i) : m = l := by
  have ord : (v.side d).head.addr = v.center.head.addr + Live.dir d := by
    rw [a,b]
    cases d <;> simp [index,Live.dir]; omega
  unfold pathFrom Live.edge at route
  simp only [ord,ite_true] at route
  split at route
  · contradiction
  exact (Option.some.inj route).symm

theorem fromBody (route : pathFrom s v d l m)
    (a : v.center.head.addr = index s d 0)
    (b : (v.side d).head.addr = index s d (s.Q-1)) : l = true ∧ m = false := by
  have ord : (v.side d).head.addr ≠ v.center.head.addr + Live.dir d := by
    rw [a,b]
    cases d <;> simp [index,Live.dir]; omega
  unfold pathFrom Live.edge at route
  simp only [ord,ite_false] at route
  split_ifs at route <;> cases l <;> cases m <;> first | contradiction | exact ⟨rfl,rfl⟩

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

