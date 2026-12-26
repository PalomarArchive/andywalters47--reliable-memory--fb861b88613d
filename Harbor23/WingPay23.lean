module

public import Harbor23.WingRead23
public import Gacs.Paper.Frontier.CastHue
public import Harbor23.SenderTail23
public import Gacs.Paper.Frontier.BirthGoal
public import Gacs.Paper.Frontier.BirthLifetimeGoal
public import Gacs.Paper.Gap15.Handover
public import Gacs.Paper.S20.Before
public import Gacs.Paper.S19.Separation

@[expose] public section

namespace Gacs.Paper.Frontier.Newborn
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
variable {g : Frontier.Goal} (j : Stage (Assembly.receiver.design g) g.val) (e : j.New)
def paperWord (y : ℤ) (t : Time) : j.U.S := content j.r.tracks (Nineteen.block j.s j.L j.h y t)
def permitAt (b : Bool) (z : j.U.S) :=
  z ∉ j.U.L.latent ∧ (z.2.1.req (!b)).on = true ∧
    z.2.1.core.val.color = e.read.2.1.core.val.color

theorem twoReads (init : j.startBirth) (b : Bool) {y : ℤ} {s : Time}
    (side : y = Ten.shift e.x b j.s.next.B)
    (stamp : captures j.r j.h y s) (before : s < e.v)
    (date : e.v ≤ s+2*j.s.next.high)
    (link : linkedDates j.r j.h y s e.v)
    (paid : ∀ u ∈ Set.Icc s e.v, captures j.r j.h y u →
      j.U.L.present (paperWord j y u) ∧ (u < e.v → permitAt j e b (paperWord j y u))) :
    (∃ z, ArmAt j e (b,z)) ∧ standing j.r j.h y e.v := by
  have wide : Twenty.guarded j.r j.h y e.a false := by
    apply e.wideAt.side
    rw [side]
    cases b <;> simp [Ten.shift]
  have clear : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular (j.guarded_handover (Assembly.receiver.room g) init)
  have early : e.a < e.v := le_self_add.trans_lt e.late
  have paidRead (t : Time) (at₀ : e.a ≤ t) (after : s ≤ t) (last₀ : t ≤ e.v) :
      ∃ z, shows j.r j.h y t z ∧ (t < e.v → permitAt j e b z) := by
    obtain ⟨v,sv,vt,life,cd⟩ := link t ⟨after,last₀⟩
    obtain ⟨i,rfl⟩ := grid_candidate _ _ _ j.gridline cd
    have choice : i ∈ choices j.r j.h y ⌊t⌋₊ := (in_choices ..).mpr ⟨vt,life,cd⟩
    let p := (show (choices j.r j.h y ⌊t⌋₊).Nonempty from ⟨i,choice⟩)
    let r : Time := ((choices j.r j.h y ⌊t⌋₊).max' p : ℕ)
    have lt₀ : Nineteen.last j.r j.h y r t := latest j.r j.h y j.gridline t p
    have sr : s ≤ r := sv.trans (Nat.cast_le.mpr (Finset.le_max' _ _ choice))
    have rt := lt₀.1.trans last₀
    have old : Nineteen.supported j.r j.h y s r :=
      ⟨stamp,sr,rt.trans date,fun u h => link _ ⟨h.1,h.2.trans rt⟩⟩
    obtain ⟨n,rfl⟩ := grid_candidate _ _ _ j.gridline stamp.1
    have inc : n ∈ commits j.r j.h y r := (in_commits ..).mpr old
    let pub := (show (commits j.r j.h y r).Nonempty from ⟨n,inc⟩)
    have chosen := last_capture j.gridline pub
    have prior := chosen.1.2.1.trans rt
    have license := paid _ ⟨Nat.cast_le.mpr (Finset.le_max' _ _ inc), prior⟩ chosen.1.1
    have ok := Twenty.read_prior j.r j.h clear wide at₀ (last₀.trans e.soon)
      t le_rfl (by
        have pos : 0 < Nineteen.lookback j.s := by
          have := (stages j.s).1
          have := (scales_pos j.s.plan.large j.s.n).2.2
          unfold Nineteen.lookback
          positivity
        exact lt_add_of_pos_right _ (by exact_mod_cast pos : (0:Time) < Nineteen.lookback j.s))
    have eq := retained_at j.gridline chosen
    refine ⟨_,⟨ok.1,ok.2,r,lt₀,?_,eq⟩,fun h => license.2 ((chosen.1.2.1.trans lt₀.1).trans_lt h)⟩
    exact (congrArg j.U.L.present eq).mpr license.1
  constructor
  · obtain ⟨i,vi⟩ := grid_candidate _ _ _ j.gridline e.cap.1
    cases i with
    | zero => simp at vi;exact (before.not_ge (vi.le.trans zero_le)).elim
    | succ n =>
      have nv : (n:Time) < e.v := by rw [vi,Nat.cast_succ]; exact lt_add_one _
      let a := max (max e.a s) (n:Time)
      have av : a < e.v := max_lt (max_lt early before) nv
      obtain ⟨q,k,lt₀⟩ := exists_between av
      have dateAt (t : Time) (lo : a < t) (hi : t < e.v) : ⌊t⌋₊ = n :=
        Nat.floor_eq_iff zero_le |>.mpr ⟨(le_max_right _ _).trans lo.le,by rw [vi,Nat.cast_succ] at hi;exact hi⟩
      have aq := (le_max_left _ _).trans k.le
      obtain ⟨z,pub,auth⟩ := paidRead q ((le_max_left _ _).trans aq)
        ((le_max_right _ _).trans aq) lt₀.le
      have vq := Twenty.seen j.r j.h j.gridline pub
      obtain ⟨live,req,hue⟩ := auth lt₀
      refine ⟨z,fun h => vq.1 (j.U.L.holes (vq.2.symm ▸ h)),live,req,hue,a,av,?_⟩
      intro t at₁ tv
      change shows j.r j.h (Ten.shift e.x b _) t _
      rw [←side]
      have ta := (le_max_left _ _).trans at₁.le
      obtain ⟨l,obs,_⟩ := paidRead t ((le_max_left _ _).trans ta) ((le_max_right _ _).trans ta) tv.le
      have eq : l = z := by
        rw [← (Twenty.seen j.r j.h j.gridline obs).2, ←vq.2,decoded_grid j.r j.h j.gridline y t,
          decoded_grid j.r j.h j.gridline y q,dateAt t at₁ tv,dateAt q k lt₀]
      exact eq ▸ obs
  obtain ⟨z,h,_⟩ := paidRead e.v early.le before.le le_rfl
  exact ⟨z,h⟩
end
end Gacs.Paper.Frontier.Newborn
namespace Gacs.Paper.Frontier.Cradle.Glass.Wings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.WindowCost Stage.Pending
open Gacs.Paper.Uniform Live Live.Parity Live.Access Template
open WorkBand WorkBand.Cycle
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {c D v u a : Time} {bit : Bool}

open Newborn

/-- The real approval reads the two request bits from the very same
upper transition. The write-back only changes the decision register. -/
theorem dualVote {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}
    (f : Control.Follows i z) (active : z.kind ≠ .vac)
    (ok : z.approval bit = true) :
    i.center.2.kind.live ∧ z.kind.live ∧ (i.center.2.req bit).on = true ∧
      (z.req bit).on = true := by
  obtain ⟨v,h⟩ := f.on active
  have install : z.approval = Control.approve i (Control.change i) := by
    rw [h,Control.put,ite_eq_right (show (Control.assembled i (Control.change i)).kind ≠ .vac from
      fun m => active (f.kind.trans m))]
    rfl
  rw [install,Control.approve,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1,?_,ok.1.2,?_⟩
  · rw [f.kind]; exact ok.1.1.2
  rw [h,Control.put_req]
  exact ok.2

theorem reachBirth (init : j.startBirth) (e : j.New) (r : Bool)
    (side : o = Ten.shift e.x r j.s.next.B)
    (stamp : captures j.r j.h o c) (cost : 3*j.s.high ≤ c)
    (dry : j.clearBand o (leadIn j.s c) (max (c+j.s.next.high) e.v))
    (T : Time) (before : c ≤ T) (next : T ≤ c+j.s.next.high)
    (seen : belonging j.A o x T)
    (late : j.s.process < (j.data x T).core.val.age.val)
    (signal : (j.data x T).core.val.growing (!r) = true)
    (soon : e.v ≤ T+10000000000000000000000*halfRead j.s)
    (thenAt : T < e.v)
    (badge : (j.data x T).core.val.color =
      e.read.2.1.core.val.color) :
    (∃ z, ArmAt j e (r,z)) ∧ standing j.r j.h o e.v := by
  let a := Ribbon.receiver305 g
  have clear (v : Time) (up : v ≤ max (c+j.s.next.high) e.v) : j.clearBand o (leadIn j.s c) v :=
    fun z h t l y => dry z h t l (y.trans (add_le_add_left up _))
  obtain ⟨t,fee,early,_,b,keep,live,approval⟩ :=
    actualVote (g:=g) (j:=j) stamp cost (clear _ (le_max_left _ _)) before next seen late signal
  let arg := atMachine a j o (seedAt j.s c) t
  have act : Control.Follows (Fourteen.ports (Control.alphabet j.s.next) (Upper.select arg)) (j.U.Tr arg).1 := by
    change Control.Follows _ (Upper.rule (s := atLevel a.design.base j.n) (a.design.slots j.n) a.design.program.rules (a.design.args j.n) arg).1
    rw [Upper.rule_head (s := atLevel a.design.base j.n) (a.design.slots j.n) a.design.program.rules (a.design.args j.n) arg]
    exact Control.with_result _ _
  obtain ⟨⟨_,oldReady⟩,⟨_,newReady⟩,inReq,pay⟩ := dualVote act live approval
  have ink : (j.data x T).core.val.color = (j.U.Tr arg).1.core.val.color := by
    apply sendTail (g:=g) (j:=j) (Stage.SingleFlag.localEcho j.s) stamp cost b fee early before
      (clear _ (le_max_left _ _)) next arg rfl keep live seen late
    intro u y interval own high
    obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) own
    exact cast_hue a j (b.strip.rows u interval) ((b.passage 0).rowHue_eq (ink_on a j) interval) on act ⟨keep,oldReady⟩ live
  have hue := ink.symm.trans badge
  have sameHue := (act.live_hue ⟨keep,oldReady⟩ live).symm.trans hue
  have nd := before.trans_lt thenAt
  have limit := soon.trans (add_le_add_left next _)
  have endAt : e.v ≤ c+2*j.s.next.high := by
    have bound : 10000000000000000000000*halfRead j.s ≤ j.s.next.high :=
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (passage_room j.s (Assembly.receiver.room g))
    rw [two_mul,←add_assoc]
    exact limit.trans (add_le_add_right bound _)
  obtain ⟨link,letters⟩ := wholeRead (g:=g) (j:=j) stamp cost b early nd.le
    (clear _ (le_max_right _ _)) limit arg rfl keep live
  refine twoReads j e init r side stamp nd endAt link ?_
  intro u interval result
  rcases letters u interval result with past|future
  · change paperWord j o u = arg.center at past
    rw [past]
    exact ⟨keep,fun _ => ⟨oldReady,inReq,sameHue⟩⟩
  change (paperWord j o u).2 = j.U.Tr arg at future
  change ((paperWord j o u).2.1.kind ≠ .vac) ∧
      (u < e.v → (paperWord j o u).2.1.kind ≠ .latent ∧
      ((paperWord j o u).2.1.req (!r)).on = true ∧
      (paperWord j o u).2.1.core.val.color = e.read.2.1.core.val.color)
  rw [future]
  exact ⟨live,fun _ => ⟨newReady,pay,hue⟩⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Wings
