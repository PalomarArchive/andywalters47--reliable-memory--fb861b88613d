module

public import Soundings23.FromStart
public import Wait.WindowBorn

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 3600000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o x : ℤ}
  {s t u v a b z T : Time}

open Stage Gap15 Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
set_option exponentiation.threshold 6000

variable {c : Time}

/-- A structural recording alone suffices to apply the intact launches
to the damaged issuer. No successful representation or second switch
is assumed. Use CLAUDE_1’s unrestricted relight argument. -/
theorem compactCycle
    (init : j.startBirth)
    (near : |o-e.x| ≤ (j.s.next.B:ℤ))
    (reachAt : j.reach o x) (hit : j.h x z ∈ j.L.L.bad)
    (lo : e.a < z+3*j.s.high) (hi : z ≤ e.v)
    (cost : 3*j.s.high ≤ c) (cap : captures j.r j.h o c)
    (late : c ≤ z+21*j.s.high) (soon : z ≤ c+j.s.next.high+603*halfRead j.s) :
    ∃ p : j.RecoveryWindow, p.y = o ∧ p.u = c ∧ p.a=p.u ∧
      p.v+3*j.s.high ≤ z+j.s.next.high ∧ p.v≤c+2*j.s.next.high ∧
      Harbor.nearGuard j o p.a ∧ Nonempty (Six.Schedule p) := by
  have fee := passage_room j.s (Assembly.receiver.room g)
  have size := Tide.large_half j
  have pos := Damage.positive j.s
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  let a := z+100000000*j.s.high
  obtain ⟨b,same⟩ := exists_add_of_le (show
      10000000000000000000000000000000*halfRead j.s ≤ a+j.s.next.high by
    apply le_trans _ (le_add_self : j.s.next.high ≤ _)
    rify at fee size pos ⊢;linarith only [fee,size,pos])
  rw [add_comm _ b] at same
  have upper : b+3*j.s.high ≤ z+j.s.next.high := by
    unfold a at same
    rify at same size pos ⊢;linarith only [same,size,pos]
  have nextTime : b ≤ c+2*j.s.next.high := by
    unfold a at same
    rify at same size pos soon ⊢;linarith only [same,size,pos,soon]
  have wall : b+3*j.s.high ≤ c+3*j.s.next.high := by
    rify at upper soon size pos fee ⊢;linarith only [upper,soon,size,pos,fee]
  have inside : 10*e.x-21*(j.s.next.B:ℤ) ≤ 10*x ∧ 10*x < 10*e.x+31*(j.s.next.B:ℤ) := by
    unfold Stage.reach at reachAt
    rw [abs_le] at near
    omega
  have active : Ten.active j.s.next.high e.a z := by
    constructor
    · rify at lo fee size pos ⊢;linarith only [lo,fee,size,pos]
    · rify at hi right fee size pos ⊢;linarith only [hi,right,fee,size,pos]
  have anchored : Ten.active j.s.next.high c z := by
    constructor
    · rify at late fee size pos ⊢;linarith only [late,fee,size,pos]
    · rify at soon fee size pos ⊢;linarith only [soon,fee,size,pos]
  have paid := guard (e:=e) active inside reachAt hit anchored
  let p : j.RecoveryWindow := {
    y:=o,a:=c,u:=c,v:=b,guarded:=paid.direct,
    early := fun v h => by
      rify at h fee size pos ⊢;linarith only [h,fee,size,pos]
    past := fun f v h => h.trans_le (add_le_add_right
      (show attribSpan j.s ≤ 2*j.s.next.high from
        (le_add_self.trans (history_paid f)).trans (by rw [two_mul];exact le_self_add)) _)
    stop:=wall
    after_start:=fun _ => by
      rify at cost pos ⊢;linarith only [cost,pos] }
  have start : c ≤ a := by
    unfold a;rify at late pos ⊢;linarith only [late,pos]
  have cash : j.protectedBand o c (min z c) b := by
    apply paid.watch _ wall
    rcases le_total z c with l|l
    · rw [min_eq_left l]
      rify at late pos fee size ⊢;linarith only [late,pos,fee,size]
    rw [min_eq_right l]
    rify at pos fee size ⊢;linarith only [pos,fee,size]
  have mark : j.strike o (min z c) b x z := by
    refine ⟨reachAt,(min_le_left _ _).trans_lt (lt_add_of_pos_right _ (by positivity)),?_,hit⟩
    unfold a at same
    rify at same fee size pos ⊢;linarith only [same,fee,size,pos]
  have quiet : j.clearBand o a b := by
    intro y dist t left edge bad
    have fall := (j.near_hit cash mark ⟨dist,(min_le_right _ _).trans_lt (start.trans_lt left),edge,bad⟩).2.1
    unfold a at left
    rify at fall left pos;linarith only [fall,left,pos]
  refine ⟨p,rfl,rfl,rfl,upper,nextTime,paid,ascentFromTail p cap (GTargets.Any23.every_window g j init p) start same.symm quiet ?_⟩
  rintro t ⟨ltc,y,zone,_,bad⟩ endAt
  change c < t at ltc
  change y ∈ Ten.I j.s.next.B o false at zone
  have small : j.reach o y := by
    rw [Ten.in_I] at zone
    simp only [Bool.false_eq_true,ite_false] at zone
    unfold Stage.reach;omega
  have fall := (j.near_hit cash mark
    ⟨small,(min_le_right _ _).trans_lt (ltc.trans_le le_self_add),endAt,bad⟩).2.1
  unfold a
  rify at fall pos ⊢;linarith only [fall,pos]
open Duet
/-- For the actual damaged neighbor of a real New event the two undamaged
launches read the center from this capture. No decoded presence is assumed.
Use schedule.top itself as the end bound. -/
theorem firstPair (init : j.startBirth) {p : j.RecoveryWindow}
    (cap : captures j.r j.h p.y p.u) (hp : p.v ≤ p.u+2*j.s.next.high)
    (l : Six.Schedule p) :
    ∃ skip : Fin 3, ∀ r, r ≠ skip → ∃ f : Any.Record p r,
      Any.fitsSix p l r f ∧ f.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h p.y p.u) := by
  obtain ⟨skip,good⟩ := Any.records l
  refine ⟨skip,fun r ne => ?_⟩
  obtain ⟨f,ok⟩ := good r ne
  have top := l.above.date.2
  have case : Any.Born p l := by
    intro late prior
    have strike := late
    unfold Any.NotEarly at strike
    push Not at strike
    obtain ⟨t,⟨after,y,hit⟩,limit⟩ := strike
    have wet : Any.Struck p y t := ⟨after,limit.trans (add_le_add_left
      (((l.compute 0).right.hi.le.trans top).trans hp) _),hit⟩
    exact Any.born init wet l cap late prior
  exact ⟨f,ok,Any.home init cap l top hp case f ok⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
