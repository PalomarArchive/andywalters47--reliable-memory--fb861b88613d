module

public import Gacs.Paper.Frontier.ReceiptCoilPrimePin

/-! §18.4. At a changed sender commitment, the actual reading must be after the warm start. The witness is supplied by the floor grid below. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace Coil
open ClearLine Spool.Mark
set_option maxRecDepth 3200
set_option maxHeartbeats 600000
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t w z : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token} {p b m : Token}
  {d q i y : ℤ} {book : Time → Sheet}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper


def NoCarry (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (d q : ℤ) : Prop :=
  ∀ i, inside d q i → ∀ v u t, lo ≤ v → v < t → t ≤ hi →
    PhysicalRead A (axis i) u t → lane A axis takeAt t i ≠ lane A axis takeAt v i → lo < u

/-- A posted symbol whose observation can be in the first dwell. -/
def Lit (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo z : Time) (i : ℤ) (deadline : Time) : Prop :=
  ∃ u v p, lo ≤ u ∧ v ∈ Set.Ioc z deadline ∧ Birth A axis takeAt i p u v

variable (a : Sender A axis takeAt lo hi d q book) (old : NoCarry A axis takeAt lo hi d q)
include a old

theorem Sender.firstLight (first : lo ≤ z) (free : L z (q-1)=none)
    (after : z < w) (last : w ≤ hi) (lit : L w (q-1) ≠ none) :
    Lit A axis takeAt lo z (q-1) w := by
  have width := a.span (first.trans (after.le.trans last))
  have run := a.run (q-1) (by omega) (by omega)
  obtain ⟨u,v,zv,vw,_,call,off,has,sw,_⟩ :=
    broke run (ack:=fun x => takeAt (q-1) x ≠ none) first (not_not.mpr free)
      after.le last lit
  have stop := vw.trans last
  have prior := (old (q-1) ⟨by omega,by omega⟩ z u v first zv stop call
    (fun eq => has (eq.trans free))).le
  have openAt : L u (q-1) = none := not_not.mp off
  have pre := (a.log.data u ⟨prior,call.before.le.trans stop⟩).chart
  have act := a.step (q-1) (by omega) (by omega) u v prior stop call
  rcases act.choice with move|⟨_,_,p,hit,home⟩|rest
  · have empty := pre.clean (i:=q-1-1) (by omega) (by omega) openAt
    apply False.elim;apply has
    change L v (q-1) = none
    rw [move];simp [coast,openAt,empty]
  · exact ⟨u,v,p,prior,⟨zv,vw⟩,home,call,sw,openAt,hit⟩
  exact False.elim (rest.old openAt)

theorem Sender.oldBirth (on : d ≤ i) (near : i<q) (low : lo ≤ z) (past : z ≤ t)
    (last : t ≤ hi) (out : L t i = some p) (noneYet : L z i ≠ some p)
    (home : p.home=i) : Lit A axis takeAt lo z i t := by
  have width := a.span (low.trans (past.trans last))
  obtain ⟨u,v,zv,vt,_,call,off,put,actual,_⟩ :=
    broke (a.run i on (by omega)) (ack:=fun x => takeAt i x = some p) low noneYet past last out
  have early := (old i ⟨on,by omega⟩ z u v low zv (vt.trans last) call
    (fun eq => noneYet (eq.symm.trans put))).le
  exact ⟨u,v,p,early,⟨zv,vt⟩,home,call,actual,
    (a.put on near early (vt.trans last) call put off home).1,put⟩

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
