module

public import Gacs.Paper.Frontier.Sample23
public import Gacs.Paper.Frontier.Deaf23

/-! CLAUDE_1, 24 December 2026. §18.3. **A silent side.** If no cell of any colony on side `d` of the task may send during the sample, every open cell of
the task holds a blank for that side at its end. Nothing is asked about the colony itself, the gap, or arms. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Sample23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Road23
open Cradle.Glass
set_option maxRecDepth 4600
set_option maxHeartbeats 800000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {x : ℤ} {n i : ℕ} {L H : Time} {call : Time → Time → Prop}

/-- Some cell of the colony at `o` may send. -/
def Loud (j : Stage a.design δ) (o : ℤ) (t : Time) : Prop :=
  ∃ x, Gap15.belonging j.A o x t ∧ safe j.s (some (j.data x t).core.val.age.val) = true

theorem Cell.silent {e : j.Task} (c : Cell a j (point j e.x i) n L H call) (on : i < j.s.Q) (d : Bool)
    (place : ∀ t ∈ Set.Icc L H, Back23.addr j (point j e.x i) t = i)
    (guards : ∀ x, Back23.strip j.s e.x x → ∀ t ∈ Set.Icc L H, Fourteen.guard j.M j.h x t true)
    (wait : ∀ u ∈ Set.Icc L H, ageAt j (point j e.x i) u+1 = n+4096*j.s.Q → L+Back23.six j+j.M.P.upper < u)
    (none : ∀ t ∈ Set.Icc L H, ∀ o, Ten.nearSide j.s.next.B e.x d o → ¬Loud j o t) :
    Seal23.localPair (store a j (point j e.x i) H) d = ⟨false,false,false⟩ := by
  refine c.blank d fun u du h => ?_
  have w := wait u du h
  have role : (Back23.data j (point j e.x i) u).kind = .member := c.role u du
  rw [Back23.heard_flag (by rw [role]; decide) d]
  have back (v : Time) (vu : v ≤ u) (uv : u ≤ v+Back23.six j) : v ∈ Set.Icc L H := by
    refine ⟨?_,vu.trans du.2⟩
    have : L+Back23.six j ≤ v+Back23.six j := (le_self_add.trans w.le).trans uv
    exact le_of_add_le_add_right this
  refine Back23.silent ?_ (fun x sx v pv => guards x sx v (back v pv.1 pv.2)) on role (place u du) ?_
  · exact (add_le_add_left le_add_self _).trans_lt w
  rintro ⟨o,y,v,vu,uv,side,_,ye,_,_,m,ad,ok⟩
  rw [Bool.not_not] at side
  refine none v (back v vu.le uv.le) o side ⟨y,⟨?_,m⟩,ok⟩
  change y-(Back23.addr j y v)*(j.s.B:ℤ) = o
  rw [ad,ye]; ring

#print axioms Cell.silent
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Sample23
