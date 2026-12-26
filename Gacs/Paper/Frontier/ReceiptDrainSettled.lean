module

public import Gacs.Paper.Frontier.ReceiptDrainLag

/-! §18.1. The asynchronous analog of the m + 2d induction applied to a closing route. Five upper dwells pay for a read at each of the two cells and one earlier observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

def distance (q i : ℤ) (p : Token) := (i+1+2*(q-1-p.home)).toNat

theorem speed {b d : ℕ} (e : b < d) (late : lo+(d:Time)*v ≤ t) (mark : t < u+v) :
    lo+(b:Time)*v ≤ u := by
  have cost : lo+((b+1:ℕ):Time)*v ≤ t := by
    refine le_trans ?_ late
    gcongr; exact e
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc] at cost
  exact le_of_add_le_add_right (cost.trans mark.le)

local notation "L" => lane A axis takeAt
variable (b : Window A axis takeAt lo hi q)
include b

theorem settled {i : ℤ} {t : Time} {p : Token} (seen : L t i = some p) (last : t ≤ hi)
    (budget : lo+(distance q i p:Time)*(5*A.M.P.upper) ≤ t) :
    i = q+p.home := by
  have info := b.legal t ⟨le_self_add.trans budget,last⟩ _ _ seen
  by_contra e
  have m := lt_of_le_of_ne info.coming e
  have pos : 1 ≤ distance q i p := by
    have := info.range
    have := info.stop
    unfold distance;omega
  have long : lo+5*A.M.P.upper ≤ t := by
    simpa using (show lo+((1:ℕ):Time)*(5*A.M.P.upper) ≤ t by
      refine le_trans ?_ budget
      gcongr)
  obtain ⟨u,l,r,price,old⟩ := traceMobile b long last seen m
  have ut := r.le.trans last
  have f : ∃ y z, L u y = some z ∧ y < q+z.home ∧ distance q y z < distance q i p := by
    rcases old with prev | ⟨c,next,order⟩
    · refine ⟨i-1,p,prev,by omega,?_⟩
      unfold distance at *;omega
    refine ⟨i+1,c,next,by omega,?_⟩
    unfold distance at *;omega
  obtain ⟨y,z,got,mob,less⟩ := f
  exact mob.ne (settled got ut (speed less budget price))
termination_by distance q i p

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

