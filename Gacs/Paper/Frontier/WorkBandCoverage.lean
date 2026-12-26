module

public import Gacs.Paper.Frontier.WorkBandContacts
public import Gacs.Paper.Frontier.WorkBandAction
public import Gacs.Paper.Gap15.Handover

/-! §19.5 → §20.2. A protected task whose strip reaches the late pivot before the second switch includes every charged pass. Its initial structural capture and all the early-to-late cuts follow from the physical history. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

open Caller.Field
namespace Post
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


theorem firstCut (e : j.Task) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (init : j.startBirth) : captures j.r j.h e.x e.u := by
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover room init)
  exact Twenty.captured_first j.gridline safe e.openAt e.event

theorem enclosed (e : j.Task) (q : Pass j e.x lo hi pivot r)
    (cap : captures j.r j.h e.x e.u)
    (date : e.u ≤ hi) (last : hi ≤ e.v) : q.Inside e := by
  refine ⟨rfl,?_,q.endDate.trans last⟩
  intro i on
  have low : heightAt j e.x i e.u < j.s.compute := Caller.young a j cap on
  by_contra! earlier
  have high := q.span.strip.monotone on (q.launch i on).warm.le earlier.le date
  exact low.not_ge (((interval j.s r q.span.room).1.trans (Nat.le_succ _)).trans
    ((q.launch i on).post.symm.le.trans high))

end Post
end Loading

end
end Gacs.Paper.Frontier.WorkBand
