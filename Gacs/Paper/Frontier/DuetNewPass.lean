module

public import Gacs.Paper.Frontier.DuetGapSource

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

def DatedSource : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {b t : Time}, j.startBirth →
    Dry (g:=g) j o t → LastOwner (g:=g) j o x b t →
    ∃ a w d, 2*j.s.high ≤ a ∧ a+267*j.s.high < w ∧
      w+1033*(j.s.Q:Time)*j.s.high = b ∧ b = a+1200*(j.s.Q:Time)*j.s.high ∧
      Cradle.Splice.Voted j o a w d ∧
      ∃ u, u+500*(j.s.Q:Time)*j.s.high = b ∧ u < b ∧
        Twelve.colony x (atCell j.A ⟨x,u⟩).toHead = o ∧
        Mature (atCell j.A ⟨x,u⟩) (768*j.s.Q) ∧ beforeFinish (atCell j.A ⟨x,u⟩)

theorem datedSource : DatedSource := by
  intro g j o x b t init dry owner
  have bt := owner.2.1
  have first := owner.1
  obtain ⟨i,on,atP⟩ := Cradle.Splice.spot first.1
  have seen : deepPast j.s j.L j.h x b := by
    rw [atP]
    exact dry b bt i on
  have lag := captureLag (y:=o) init seen first.1.2 (fun _ _ => first.1)
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  unfold reachSpan at lag
  rw [mul_assoc] at lag
  change 10000000*M < b at lag
  have pos : 0 < M := lt_of_lt_of_le (by positivity) wide
  obtain ⟨a,aa⟩ := exists_add_of_le (by
    rify at lag pos ⊢;linarith only [pos,lag] : 1200*M ≤ b)
  obtain ⟨u,uu⟩ := exists_add_of_le (by
    rify at lag pos ⊢;linarith only [pos,lag] : 500*M ≤ b)
  have floor : 2*j.s.high ≤ a := by rify at lag aa wide high pos ⊢;linarith only [lag,aa,wide,high,pos]
  have span : b ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change b ≤ a+10000000*M
    rify at aa pos ⊢;linarith only [aa,pos]
  have prev : u < b := by rify at uu pos ⊢;linarith only [uu,pos]
  have price : b+j.s.high ≤ u+512*j.s.Q*j.s.high := by
    rw [mul_assoc]
    change b+j.s.high ≤ u+512*M
    rify at uu pos wide high ⊢;linarith only [uu,pos,wide,high]

  let v := a+600*M
  let w := a+167*M
  have cost : b = v+600*(j.s.Q:Time)*j.s.high := by
    rw [mul_assoc];change b = v+600*M
    rw [aa];unfold v;ring
  have paid : v+j.s.high < u := by
    unfold v
    rify at wide aa uu high pos ⊢;linarith only [wide,aa,uu,high,pos]
  have history₀ : Survey j o v b :=
    fun i on => ⟨dry b bt i on,floor.trans le_self_add,span.trans (add_le_add_left le_self_add _)⟩
  obtain ⟨base,old,role⟩ := sourceOfGap (Ridge.Sprout.funds j) history₀ first cost paid prev price
  have back : a+267*j.s.high < w := by
    unfold w
    rify at wide high ⊢;linarith only [wide,high]
  have near : w+oldLag j.s j.s.Q = u := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq]
    unfold w
    rify at aa uu ⊢;linarith only [aa,uu]
  have paidRow : Survey j o a u :=
    fun i on => ⟨dry u (prev.le.trans bt) i on,floor,prev.le.trans span⟩
  refine ⟨a,w,_,floor,back,?_,?_,Cradle.Splice.dated j (Ridge.Sprout.funds j)
    paidRow base old back near,u,?_,prev,base,old,role⟩
  · rw [mul_assoc];change w+1033*M = b
    rw [aa];unfold w;ring
  · rw [mul_assoc];exact aa.trans (add_comm _ _)
  rw [mul_assoc];exact (add_comm _ _).trans uu.symm

theorem newPass : NewPass := by
  intro g j o x b t init dry owner
  obtain ⟨a,w,d,h₁,h₂,h₃,h₄,vote,_⟩ := datedSource init dry owner
  exact ⟨a,w,d,h₁,h₂,h₃,h₄,vote⟩

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

