module

public import Pace22.Temperature
public import Pace22.Rate

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Pace
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

variable {w s p : Time}

open Phase.TouchStrip

theorem reverseLinks (on : Stage.inside j.s i Twelve.reach)
    (support : ∀ k, Stage.around i 64 k → j.contact (pitch j o k) true v)
    (r : Bool) (l : k < Twelve.reach) :
    Gap15.neighborsAt j.A (pitch j o (pitchSide i r k)) r v := by
  have left : Stage.around i Twelve.reach (pitchSide i r k) := pitchSide.around_center _ l.le
  have right : Stage.around i Twelve.reach (pitchSide i r (k+1)) := pitchSide.around_center _ l
  have bond (d : ℕ) (loc : Stage.around i Twelve.reach d) :
      siblings (atCell j.A ⟨pitch j o d,v⟩) (atCell j.A ⟨pitch j o (d+1),v⟩) true := by
    have pass : Gap15.neighborsAt j.A (pitch j o d) true v :=
      support d (by unfold Stage.around at loc ⊢; unfold Twelve.reach delta at loc;omega)
    unfold Gap15.neighborsAt pitch at pass
    rw [(j.pitch_next o d).1] at pass
    exact pass
  unfold Gap15.neighborsAt pitch
  rw [pitchSide.reach on r l]
  cases r
  · have h := on.1
    simp only [pitchSide,Bool.false_eq_true,ite_false] at left right ⊢
    rw [show i-k=i-(k+1)+1 by omega]
    exact Thirteen.swap _ _ _ (bond _ right)
  exact bond _ left

theorem guardAt (ed : Edition (g:=g) j o i a w t)
    (loc : Stage.around i 64 k) (av : a ≤ v) (vt : v ≤ t) :
    Fourteen.guard j.M j.h (pitch j o k) v true := by
  have nearX := Phase.TouchStrip.near (i:=i) j o (k:=k) (by unfold Stage.around at loc ⊢;omega)
  exact ((ed.stretch.sc _ nearX).2.1 v ⟨av,vt⟩ v le_rfl
    (lt_add_of_pos_right _ (Damage.positive j.s))).2

theorem thawed (ed : Edition (g:=g) j o i a w t)
    (floor : floorAt j a+20000000000*j.s.high ≤ s) (good : paidSpan j o i s t)
    (early : s ≤ v+131000000*j.s.high) (late : v ≤ s+131000000*j.s.high) (done : v ≤ t) :
    (j.A.F (j.A.h (pitch j o i) v)).frozen.val = 0 := by
  have pos := Damage.positive j.s
  have origin : a+3000*j.s.high ≤ v := by
    have up : a ≤ floorAt j a := le_self_add.trans le_self_add
    rify at floor early up pos ⊢; linarith only [floor,early,up,pos]
  have base : 3000*j.s.high ≤ v := le_add_self.trans origin
  obtain ⟨u,span⟩ := exists_add_of_le base
  rw [add_comm] at span
  have uv : u ≤ v := le_self_add.trans span.ge
  have au : a ≤ u := by rify at span origin ⊢;linarith only [span,origin]
  have long : j.pinTime u Twelve.reach ≤ v := by
    change u + (((21:ℕ):Time)*tau (128+1) j.s.high+((42:ℕ):Time)*tau 1 j.s.high) ≤ v
    norm_num [tau]
    rify at span pos ⊢;linarith only [span,pos]
  have on : Stage.inside j.s i Twelve.reach := by
    have l := ed.left
    have r := ed.right
    unfold Twelve.center at r
    unfold Stage.inside Twelve.reach delta
    omega
  have row (m) (loc : Stage.around i 64 m) (z) (date : z ∈ Set.Icc u v) :=
    actual ed floor good (v:=z)
      (by have h := date.1; rify at h early span pos ⊢;linarith only [h,early,span,pos])
      (date.2.trans late) (date.2.trans done) loc
  have run (m) (loc : Stage.around i 64 m) : MemberRun j.A (pitch j o m) u v :=
    ⟨j.ground,uv,fun z date => (row m loc z date).1.2,
      fun _ date => guardAt ed loc (au.trans date.1) (date.2.trans done)⟩
  have freed (r : Bool) :
      ¬shortPin r Twelve.reach (j.A.F (j.h (pitch j o i) v)).frozen := by
    have no := j.rear_empty (r:=r) (fun m => pitch j o (pitchSide i r m))
      long (fun m l => run _ (pitchSide.around_center (k:=m) r (by unfold Twelve.reach delta at l;omega)))
      (fun _ l => pitchSide.reach on r l)
      (fun _ l _ d => reverseLinks on (fun m loc => (row m loc _ d).2) r l)
    simpa only [pitchSide,Nat.sub_zero,Nat.add_zero,ite_self] using no
  exact Stage.thaw (freed false) (freed true)

theorem ordered (run : MemberRun j.A x u t)
    (free : ∀ w ∈ Set.Icc u t, (j.A.F (j.A.h x w)).frozen.val = 0)
    (early : ∀ w ∈ Set.Icc u t, posAge j x w < j.s.U-1) :
    posAge j x u ≤ posAge j x t := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have step (k) (l : k < grid.n) :
      posAge j x (grid.date k) ≤ posAge j x (grid.date (k+1)) := by
    by_cases c : j.A.h x (grid.date (k+1)) = j.A.h x (grid.date k)
    · change (j.A.F (j.A.h x _)).age.val ≤ (j.A.F (j.A.h x _)).age.val
      rw [c]
    obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) grid run l c
    have h := grid.point l.le
    have old : (j.A.F (j.A.h x v)).kind = .member := by
      rw [eq]
      exact run.live _ ⟨h.1,h.2.1⟩
    have cold : (j.A.F (j.A.h x v)).frozen.val = 0 := by
      rw [eq]
      exact free _ ⟨h.1,h.2.1⟩
    have low : (j.A.F (j.A.h x v)).age.val < j.s.U-1 := by
      rw [eq]
      exact early _ ⟨h.1,h.2.1⟩
    have l' := grid.point (i:=k+1) l
    change (j.A.F (j.A.h x _)).age.val ≤ (j.A.F (j.A.h x _)).age.val
    rw [←eq]
    exact Stage.cold_increase (j.physical (atTime j.A.h v) x _ e.called)
      old (run.live _ ⟨l'.1,l'.2.1⟩) cold low
  have bound (k) (l : k ≤ grid.n) : posAge j x u ≤ posAge j x (grid.date k) := by
    induction k with
    | zero => rw [grid.first]
    | succ k ih => exact (ih (Nat.le_of_succ_le l)).trans (step k l)
  have total := bound grid.n le_rfl
  rwa [grid.last] at total

def block (j : MachineStage g) := 131000000*j.s.high

def LocalRate (j : MachineStage g) (o x : ℤ) (s t : Time) : Prop :=
  ∀ u v, u ≤ v → v ≤ t → s ≤ u+block j → v ≤ s+block j → v ≤ u+block j →
    belonging j.A o x u ∧ belonging j.A o x v ∧ posAge j x u ≤ posAge j x v ∧
      posAge j x v ≤ posAge j x u+1000000

theorem localRate (ed : Edition (g:=g) j o i a w t)
    (floor : floorAt j a+20000000000*j.s.high ≤ s) (done : s ≤ t)
    (here : belonging j.A o (pitch j o i) s)
    (hot : threshold j.s ≤ Phase.phase j (pitch j o i) s) :
    LocalRate j o (pitch j o i) s t := by
  intro u v uv vt su vs vu
  unfold block at su vs vu
  have pos := Damage.positive j.s
  have good := paid ed floor done here hot
  have loc : Stage.around i 64 i := by unfold Stage.around;omega
  have early (z) (date : z ∈ Set.Icc u v) : s ≤ z+131000000*j.s.high :=
    su.trans (add_le_add_left date.1 _)
  have late (z) (date : z ∈ Set.Icc u v) : z ≤ s+131000000*j.s.high := date.2.trans vs
  have inTime (z) (date : z ∈ Set.Icc u v) := date.2.trans vt
  have seen (z) (date : z ∈ Set.Icc u v) :=
    (actual ed floor good (v:=z) (by have h := early z date;rify at h pos ⊢;linarith only [h,pos])
      (late z date) (inTime z date) loc).1
  have run : MemberRun j.A (pitch j o i) u v := by
    refine ⟨j.ground,uv,fun z date => (seen z date).2,?_⟩
    intro z date
    apply guardAt ed loc _ (inTime z date)
    have h := early z date
    have up : a ≤ floorAt j a := le_self_add.trans le_self_add
    rify at up h floor pos ⊢;linarith only [up,h,floor,pos]
  have free (z) (date : z ∈ Set.Icc u v) :=
    thawed ed floor good (early z date) (late z date) (inTime z date)
  refine ⟨seen u ⟨le_rfl,uv⟩,seen v ⟨uv,le_rfl⟩,ordered run free ?_,
    MailTime.Coil.paceRate run free vu⟩
  intro z date
  exact young ed floor done here hot (by unfold Stage.around;omega)
    (by have h := early z date;rify at h pos ⊢;linarith only [h,pos])
    (by have h := late z date;rify at h pos ⊢;linarith only [h,pos])
    (inTime z date) (seen z date)

end
end Gacs.Paper.Frontier.Cradle.Glass.Pace
