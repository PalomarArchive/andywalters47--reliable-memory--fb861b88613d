module

public import Gacs.Paper.Frontier.RainGlassPeerGoal

/-! Every inner wire reads exactly the physical neighbor at the current pitch on the read date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}

open Splice

theorem peers : PeerGoal := by
  intro g K a δ j o b i u v q row site date d h edge target
  let x := pitch j o i
  have eq : Gap15.near j.A x d = pitch j o h := by
    unfold h x
    cases d
    · cases i with
      | zero => exact False.elim ((Nat.lt_irrefl 0) (edge rfl))
      | succ l => exact (j.pitch_next o l).2
    exact (j.pitch_next o i).1
  have live := (row.live q date i site).1.live
  have other : (atCell j.A ⟨Gap15.near j.A x d,q⟩).kind.live := by
    rw [eq]
    exact (row.live q date h target).1.live
  have test := (row.clear i site q date q le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  have adj := observesSide (j:=d) j.issuer (j.ground.regular.legal q) test
    (j.ground.letters _ live).1 (j.ground.letters _ other) (a.design.fits_ink j.n
      ((row.live q date i site).2.2.trans ((congrArg (fun z => (atCell j.A ⟨z,q⟩).color) eq).trans
        (row.live q date h target).2.2).symm))
  have act : (Gap15.Fields.nearby (A:=j.A) x q).adjacent d = true := by
    change (Fourteen.ports j.M.L (readAt a j x q)).adjacent d = true at adj
    simp only [Fourteen.ports] at adj
    split at adj
    · exact adj
    contradiction
  have same : (readAt a j x q).side d = j.h (Gap15.near j.A x d) q :=
    Gap15.contactSite act
  have seen := window a.frame j.n (readAt a j x q) d (by rw [same];exact other)
  rw [same,eq] at seen
  exact seen

end
end Gacs.Paper.Frontier.Cradle.Glass

