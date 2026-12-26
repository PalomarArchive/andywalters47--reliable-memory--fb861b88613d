module

public import Gacs.Paper.Uniform.LiveParityFunds

/-! §19.3. The same plan pays for every level before any data
are read. The three payload locations fit even at the rightmost
update offset. The size premises here exclude the timing and
mail-history obligations. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


open Twelve Eleven Frontier Template Access Desk
open scoped Template.Eval

namespace Height

theorem available {p : Plan} (v : Literal p 128) (c : ℝ) (hc : 1 < c)
    (K : ℕ) (positive : 2^19 ≤ K) (cutoff : ℕ) :
    ∃ g : Eleven.Layout, ∃ r, Scale g r ∧ Lift21.Margins c g ∧ g.K = K ∧
      g.h = 129 ∧ cutoff ≤ g.R ∧
      ∀ n, let s : Level := ⟨g,n⟩
        (stem Access.fixed s + 1 ≤ checks s*(54*s.P)) ∧
          ∀ y : Wave.Triple s, Funded v (Wave.task y) := by
  let C := Store.coefficient Access.fixed 129
  let B := max (max cutoff (calendarFee p.setup)) (max (2*SelfOrg.cost) Lift21.wideEnough)
  have pos : 0 ≤ Lift21.speed := by
    have := Lift21.spare_pos
    unfold Lift21.speed; positivity
  obtain ⟨g,r,scale,k,h,bound,rich,ok,big,slack⟩ :=
    supported (machine v) C K Access.fixed B (by omega)
      (Lift21.speed*(2*c+17)) (mul_nonneg pos (by linarith))
  obtain ⟨⟨extra,fee⟩,large,wide⟩ := (show (cutoff ≤ g.R ∧ calendarFee p.setup ≤ g.R) ∧
      2*SelfOrg.cost ≤ g.R ∧ Lift21.wideEnough ≤ g.R from by
        simpa only [B,max_le_iff] using bound)
  refine ⟨g,r,scale,⟨⟨rich,large⟩,?_,wide⟩,k,h,extra,?_⟩
  · rw [SelfOrg.rate,← mul_assoc];exact slack
  intro n s
  refine ⟨scalar s scale rich Access.fixed big,fun _ => ⟨rfl,?_,rich,?_,fee,k.ge.trans' positive⟩⟩
  · change g.h-1=128;omega
  change Fabric.threshold ((machine v).rules calls) (Store.coefficient Access.fixed g.h) g.h ≤ g.R
  rw [show Store.coefficient Access.fixed g.h = C by rw [h]]
  exact ok

def staging (s : Level) (A src dst : ℕ) : Parity.Layout.Spread :=
  ⟨s.Q,s.P,count s,A,half s,Live.low src,Live.high dst,Live.low dst⟩

theorem allowed (s : Level) (ok : Scale s.plan r) {A src dst : ℕ}
    (a : A ≤ 2*Live.span s) (x : src < 40) (y : dst < 40) (distinct : src ≠ dst) :
    (staging s A src dst).Allowed (degree s r) := by
  have u := ratio s
  have w : A+s.P*(2*half s) ≤ s.Q := by
    rw [← twice s ok,← Live.span]
    omega
  refine ⟨⟨(show 2 ≤ s.P from (by have := few s;omega)),long s ok,width s ok,
    length s ok,room s ok,place s ok,w,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [staging,Live.high,Live.low,Slot.box,Bool.toNat_true,Bool.toNat_false,
    Shape.Safe,vacant,held,ready,Slot.boxes,left,result];omega

end Height


end
end Gacs.Paper.Uniform.Live.Parity

