module

public import Gacs.Paper.Frontier.DuetStandWalk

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

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

open Sprout
variable {τ : ℕ → Time}

theorem Stand.force (r : Stand (g:=g) j o i a w v t)
    (left : 700 < i) (right : (i:ℤ)+700 < center j.s)
    (hot : Growing (g:=g) j (pitch j o i) v 44) : False := by
  obtain ⟨D,τ,run⟩ := r.walk hot
  let k := baseIdx i D
  let Y := pitch j o k
  have near : i-43 ≤ k ∧ k ≤ i := by unfold k baseIdx;split <;> omega
  have site : k < j.s.Q := by unfold Twelve.center at right;omega
  obtain ⟨y,period,span,terminal⟩ := r.pay Y (by
    refine ⟨(k:ℤ)-i,abs_le.mpr ⟨by omega,by omega⟩,?_⟩
    unfold Y pitch Nineteen.place
    ring)
  have scanned (m) (l : m ≤ 120) := r.scan ((Locus.ray j.s Y true).place m) (by
    refine ⟨(k:ℤ)+m-i,abs_le.mpr ⟨by omega,by omega⟩,?_⟩
    simp only [Y,Locus.ray,pitch,Nineteen.place,sign,ite_true]
    ring)
  refine continuity (D:=true) (τ:=fun m => τ (flipIdx D m)) (p:=τ 43) (q:=v) (a:=a)
    (i:=k) site terminal ⟨?_,r.first.trans_le (run.days _ le_rfl).1,period.1,
      ?_,span,?_,?_,?_,?_,?_⟩
  · refine ⟨(k:ℤ),rfl,⟨by omega,by omega⟩,?_⟩
    simp only [ite_true]; omega
  · exact (run.lag 43 le_rfl).trans (by norm_num; gcongr; norm_num)
  · exact fun m l => ⟨(scanned m l).1.short period.2,
      fun _ h => (scanned m l).2 _ ⟨h.1,h.2.trans period.2⟩⟩
  · exact fun m l => ⟨Sprout.past run _ (Sprout.flip D l),(run.days _ (Sprout.flip D l)).2⟩
  · intro m l
    rw [placeFlip j o i left D l]
    have date := run.days _ (Sprout.flip D l)
    obtain ⟨z,ready,prior⟩ := r.visit run le_rfl (Sprout.flip D l)
    obtain ⟨c,s⟩ := r.scan _ (Sprout.around _ _ _ (Sprout.flip D l))
    exact Sprout.broken (c.short r.done) (fun _ e => s _ ⟨e.1,e.2.trans r.done⟩)
      (r.first.trans_le ready.1) ⟨ready.2,date.2⟩ r.span prior
      (run.present _ (Sprout.flip D l))
  · intro m l
    dsimp only
    rw [placeFlip j o i left D l,(run.present _ (Sprout.flip D l)).1]
    decide
  · intro m l u date
    rw [placeFlip j o i left D (show m+1 ≤ 43 from l)]
    exact linkBack run _ l date

theorem longGerm : LongGerm := by
  intro g j o i a w t ed v date
  dsimp only
  intro kind low high
  obtain ⟨u,b,r⟩ := ed.stand date
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have highBound := Sprout.slack (s:=j.s) (Ribbon.receiver305 g).scale room
    ⟨j.s,(j.data (pitch j o i) v).core.val.addr.val,305⟩ rfl rfl
  have size := (Twelve.stages j.s).1
  have floor : 400000000*j.s.Q ≤ j.s.compute := by
    have k : 0 < j.s.plan.K := j.s.plan.positive
    have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    unfold Level.compute
    exact Nat.mul_le_mul_right _ (room.trans ((Nat.le_mul_of_pos_left _ k).trans
      (Nat.le_mul_of_pos_right _ p)))
  exact r.force ed.left (by have := ed.right;omega) ⟨kind,(by unfold Level.process at low;omega),
    (by omega)⟩

#print axioms longGerm


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

