module

public import Gacs.Paper.Frontier.ReceiptDrainSettled

/-! §18.1. After the moving traffic, a front of blanks clears occupied destination pitches. Charge 15Q upper dwells for all mobile labels and a further 2Q for these terminal labels. -/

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

def lateDate (lo H : Time) (q : ℤ) := lo+((3*q).toNat:Time)*(5*H)

local notation "L" => lane A axis takeAt
variable (b : Window A axis takeAt lo hi q)
include b

theorem terminal (late : lateDate lo A.M.P.upper q ≤ t)
    (last : t ≤ hi) (seen : L t i = some p) :
    i = q+p.home := by
  have e := b.legal _ ⟨le_self_add.trans late,last⟩ _ _ seen
  apply settled b seen last
  refine le_trans ?_ late
  unfold lateDate
  have h : distance q i p ≤ (3*q).toNat := by
    have := e.start
    have := e.coming
    unfold distance;omega
  gcongr

theorem bare {i : ℤ} {t : Time}
    (late : lateDate lo A.M.P.upper q+((i+1-q).toNat:Time)*(2*A.M.P.upper) ≤ t)
    (last : t ≤ hi) : L t i = none := by
  by_contra active
  obtain ⟨d,seen⟩ := Option.ne_none_iff_exists'.mp active
  have long := (le_self_add.trans late : lateDate lo A.M.P.upper q ≤ t)
  have dest := terminal b long last seen
  have e := b.legal _ ⟨le_self_add.trans long,last⟩ _ _ seen
  have h := e.start
  have positive : 1 ≤ (i+1-q).toNat := by omega
  have room : lo+2*A.M.P.upper ≤ t := by
    have m : lo+((1:ℕ):Time)*(2*A.M.P.upper) ≤ t := by
      refine le_trans ?_ late
      exact add_le_add le_self_add (by gcongr)
    simpa using m
  obtain ⟨u,_,ut,price,action⟩ := result b e.range room last
  have dec : (i-1+1-q).toNat < (i+1-q).toNat := by omega
  have gone := bare (i:=i-1) (speed dec late price) (ut.le.trans last)
  rcases action.source d seen with old|⟨_,⟨forward,_⟩|⟨_,bad⟩⟩
  · rw [gone] at old;contradiction
  · exact forward.ne dest
  exact bad gone
termination_by (i+1-q).toNat

theorem clears (late : lo+17*(q.toNat:Time)*A.M.P.upper ≤ t)
    (last : t ≤ hi) (i : ℤ) : L t i = none := by
  by_contra h
  obtain ⟨p,stamp⟩ := Option.ne_none_iff_exists'.mp h
  have e := (b.legal _ ⟨le_self_add.trans late,last⟩ _ _ stamp).range
  apply h
  apply bare b _ last
  refine le_trans ?_ late
  unfold lateDate
  have eq : (3*q).toNat = 3*q.toNat := by omega
  have l : (i+1-q).toNat ≤ q.toNat := by omega
  rw [eq,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ lo+3*(q.toNat:Time)*(5*A.M.P.upper)+(q.toNat:Time)*(2*A.M.P.upper) := by gcongr
    _ = _ := by ring
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

