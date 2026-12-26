module

public import Passage22.Lift

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Drift
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain
open Control
theorem pull (spent : Spent (g:=g) j o a t) (date : u ∈ Set.Icc a t)
    (read : PhysicalRead j.A x u v) (now : belonging j.A o x v) :
    (belonging j.A o x u ∧ (j.data x u).core.val.addr = (j.data x v).core.val.addr ∧
      |offset (j.data x u).core.val.age (j.data x v).core.val.age| ≤ 1) ∨
    ∃ b : Bool, let y := Ten.shift x b j.s.B
      belonging j.A o y u ∧ (j.data y u).core.val.addr.val = (j.data x v).core.val.addr.val + sign b ∧
        (j.data y u).core.val.age = (j.data x v).core.val.age := by
  have act : Control.Follows (j.inputAt x u) (j.data x v) :=
    j.physical (atTime j.h u) x (j.h x v) read.called
  have mem : (j.data x v).kind = .member := now.2
  have active : (j.data x v).kind.live := by rw [mem]; trivial
  by_cases blank : (j.data x u).kind = .vac
  · exact False.elim (Kind.noConfusion ((act.fresh blank active.1).1.symm.trans mem))
  by_cases asleep : (j.data x u).kind = .latent
  · right
    obtain ⟨b,c,i,rule,_,ad,eq,fit,child⟩ :=
      act.nongerm asleep active (by rw [mem];decide)
    have zz : (j.data x v).kind = c := congrArg (fun y : Cell j.s => y.kind) child
    have birth : c = .member := zz.symm.trans mem
    have grant := rule.2.2.resolve_right (by
      rintro ⟨k,h,_⟩
      cases k <;> exact False.elim (Kind.noConfusion (birth.symm.trans h)))
    let y := Ten.shift x b j.s.B
    have adj : (j.inputAt x u).adjacent b = true := ((animate_iff _ _).mp ad).2.2
    have rd : ((Control.front (j.inputAt x u)).side b).toCell = headAt j.r j.h ⟨y,u⟩ :=
      congrArg (fun z => z.repair.toCell) (nearby adj).2
    have src : (j.data y u).kind = .member := by
      change (headAt j.r j.h ⟨y,u⟩).kind = _
      rw [← rd]; exact grant.2.1
    have link : (j.data y u).core.val.addr.val = (j.data x v).core.val.addr.val + sign b := by
      change (headAt j.r j.h ⟨y,u⟩).addr.val = (j.data x v).repair.toCell.addr.val + sign b
      rw [← rd,child];exact eq
    have loc : y = x+sign b*j.s.B := by
      change Ten.shift x b j.s.B = _
      cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
    refine ⟨b,⟨?_,src⟩,link,?_⟩
    · change y - (j.data y u).core.val.addr.val*j.s.B = o
      rw [link,add_mul,loc,add_sub_add_right_eq_sub]
      exact now.1
    · change (headAt j.r j.h ⟨y,u⟩).age = (j.data x v).repair.toCell.age
      rw [← rd,child];rfl
  have live : (atCell j.A ⟨x,u⟩).kind.live := ⟨blank,asleep⟩
  have final : (atCell j.A ⟨x,v⟩).kind.live := active
  have f : funded j.s := affordable (le_trans (by decide) (Assembly.receiver.room g))
  have motion := (j.table f).switch _ _ (Table.vertical read.called live final)
  have prior : (j.data x u).kind = .member := by
    by_contra no
    have finish := motion.resolve_left (fun stay => no (stay.1.trans mem))
    change liveFinish (atCell j.A ⟨x,u⟩) (atCell j.A ⟨x,v⟩) at finish
    obtain ⟨age,_,addr,_⟩ := finish_survives finish final
    refine spent _ date x ?_ ⟨live,no,?_⟩
    · unfold Twelve.colony
      rw [← addr]
      exact now.1
    exact age.ge.trans (Nat.le_add_right _ _)
  have addr : (j.data x u).core.val.addr = (j.data x v).core.val.addr := by
    rcases motion with stay | finish
    · exact stay.2
    have reg := j.legal_read x u
    have ins : innerAddr j.s (j.data x u).core.val.addr.val := by
      have mark : (headAt j.r j.h ⟨x,u⟩).toHead.kind = .member := prior
      unfold Twelve.legal at reg
      rw [mark] at reg
      exact reg
    apply Subtype.ext
    change (j.data x u).core.val.addr.val = (atCell j.A ⟨x,v⟩).addr.val
    exact ((Int.emod_eq_of_lt ins.1 ins.2).symm).trans (finish_survives finish final).2.2.1.symm
  left
  refine ⟨⟨?_,prior⟩,addr,j.unit_on (w:=j.inputAt x u) (z:=j.data x v) act prior mem⟩
  change x - (j.data x u).core.val.addr.val*j.s.B = o
  rw [addr]
  exact now.1
open Twenty (age radius)
theorem throughTurn {s : Level} (α β : Age s) (k : ℕ)
    (move : |Fourteen.offset α β| ≤ 1) (pos : 0 < β.val + k*s.U) :
    ∃ l : ℕ, β.val+k*s.U ≤ α.val+l*s.U+1 ∧ α.val+l*s.U ≤ β.val+k*s.U+1 := by
  rcases ordinary_upper move with step|back
  · rcases ordinary_upper (reverse_amount move) with tight|wrap
    · exact ⟨k,by omega,by omega⟩
    obtain ⟨bz,ap⟩ := wrap
    cases k with
    | zero => simp [bz] at pos
    | succ m =>
      refine ⟨m,?_⟩
      rw [Nat.succ_mul]
      omega
  obtain ⟨az,bp⟩ := back
  refine ⟨k+1,?_⟩
  rw [Nat.succ_mul]
  omega

theorem ramp (spent : Spent (g:=g) j o a t) (date : u ∈ Set.Icc a t)
    (read : PhysicalRead j.A x u v) (lag : u+j.s.low/4 ≤ v)
    (mem : (headAt j.r j.h ⟨x,v⟩).kind = .member)
    (now : j.liftOK o d ⟨x,v⟩ k) (lo : d ≤ v)
    (charge : p+1000*j.s.high ≤ q)
    (prev : ∀ y l, j.liftOK o d ⟨y,u⟩ l → j.liftPrice p ⟨y,u⟩ l 0) :
    j.liftPrice q ⟨x,v⟩ k (j.calls x v) := by
  have member : belonging j.A o x v := by
    refine ⟨?_,mem⟩
    exact sub_eq_iff_eq_add.mpr now.1.2.2
  have source : ∃ y, belonging j.A o y u ∧
      Twenty.radius j.r j.h ⟨y,u⟩ ≤ Twenty.radius j.r j.h ⟨x,v⟩+1 ∧
      |Fourteen.offset (j.data y u).core.val.age (j.data x v).core.val.age| ≤ 1 := by
    rcases pull spent date read member with ⟨home,addr,age⟩|⟨b,home,addr,age⟩
    · refine ⟨x,home,?_,age⟩
      change ((j.data x u).core.val.addr.val-Twelve.center j.s).natAbs ≤
        ((j.data x v).core.val.addr.val-Twelve.center j.s).natAbs+1
      rw [addr]
      omega
    let y := Ten.shift x b j.s.B
    refine ⟨y,home,?_,?_⟩
    · change ((j.data y u).core.val.addr.val-Twelve.center j.s).natAbs ≤
        ((j.data x v).core.val.addr.val-Twelve.center j.s).natAbs+1
      change (j.data y u).core.val.addr.val = _ at addr
      rw [addr]
      cases b <;> simp [sign] <;> omega
    change (j.data y u).core.val.age = _ at age
    rw [age,(offset_zero _ _).mpr rfl]
    decide
  obtain ⟨y,home,dist,move⟩ := source
  obtain ⟨l,hi,low⟩ := throughTurn _ _ k move (now.2.2.positive lo)
  change Twenty.age j.r j.h ⟨x,v⟩ k ≤ Twenty.age j.r j.h ⟨y,u⟩ l + 1 at hi
  change Twenty.age j.r j.h ⟨y,u⟩ l ≤ Twenty.age j.r j.h ⟨x,v⟩ k + 1 at low
  have res : resident j.r j.h o ⟨y,u⟩ := by
    have mk : (headAt j.r j.h ⟨y,u⟩).kind = .member := home.2
    exact ⟨by rw [mk]; trivial,by rw [mk];decide,sub_eq_iff_eq_add.mp home.1⟩
  have paid := prev y l ⟨res,.inr home.2,now.2.2.move lag hi⟩
  have spare := cutCalls_cap (headAt j.r j.h ⟨x,v⟩) (show j.calls x v ≤ 133 from (march_range _).2) (by decide)
  have cost : (134*Twenty.age j.r j.h ⟨y,u⟩ l+67*Twenty.radius j.r j.h ⟨y,u⟩)+cutCalls (headAt j.r j.h ⟨x,v⟩) (j.calls x v)+1 ≤
      (134*Twenty.age j.r j.h ⟨x,v⟩ k+67*Twenty.radius j.r j.h ⟨x,v⟩)+1000 := by omega
  have pay := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr cost)
    (zero_le : (0:Time) ≤ j.s.high)
  have limit : v ≤ u+j.s.high := read.short.le
  unfold liftPrice at paid ⊢
  rw [cutCalls_zero] at paid
  push_cast at pay paid ⊢
  rify at paid pay limit charge ⊢
  linarith only [paid,pay,limit,charge]
end
end Gacs.Paper.Frontier.Cradle.Glass.Drift
