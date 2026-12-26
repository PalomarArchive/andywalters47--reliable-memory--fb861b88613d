module

public import Cont32.Pay

@[expose] public section

#carry Gacs.Paper.Frontier.Stage.A Gacs.Paper.Frontier.Stage.upReliable
  Gacs.Paper.Frontier.Stage.initialRise Gacs.Paper.Frontier.Stage.startFloor Gacs.Paper.Frontier.Stage.riseAfter
  Gacs.Paper.Frontier.Stage.activated Gacs.Paper.Frontier.Assembly.Sized.design

namespace Moved.Gacs.Paper.Eleven
open _root_.Gacs.Paper _root_.Gacs.Paper.Ten _root_.Gacs.Paper.Eleven
open _root_.Gacs.Strong (Word)
open scoped Classical
/-- Which letters are latent and which fit does not change what a neighbourhood produces. -/
theorem sameRead {q : ℕ} (sleep : Set (Word (q+1))) (fit : Word (q+1) → Word (q+1) → Prop)
    (Tr : _root_.Gacs.Paper.Seven.MarkedRule q) (h : Config ℤ (Base q)) (x : ℤ) (z : Base q) :
    produced (firstAlphabet sleep fit) (baseTr Tr) (neighborhood (firstAlphabet sleep fit) 1 h x) z ↔
      produced (base q) (baseTr Tr) (neighborhood (base q) 1 h x) z := by
  have near (j : Bool) : ((neighborhood (firstAlphabet sleep fit) 1 h x).side j) = ((neighborhood (base q) 1 h x).side j) := by
    change (port (firstAlphabet sleep fit) 1 _ x j).1 = (port (base q) 1 _ x j).1
    by_cases e : ∃ y, neighbor (base q) 1 h x j y
    · have e' : ∃ y, neighbor (firstAlphabet sleep fit) 1 h x j y := e
      rw [port,port,dite_eq_left e,dite_eq_left e']
      rfl
    have e' : ¬∃ y, neighbor (firstAlphabet sleep fit) 1 h x j y := e
    rw [port,port,dite_eq_right e,dite_eq_right e']
    rfl
  unfold produced clean baseTr
  rw [funext near]
  exact Iff.rfl
end Moved.Gacs.Paper.Eleven

namespace Moved.Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Frontier _root_.Gacs.Paper.Seventeen
open _root_.Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
/-- At level zero a clock cell reads its neighbours early in each of its dwells. -/
theorem baseQuick (G : Ground) {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K (_root_.Gacs.Paper.Uniform.Live.Recover.Receiver.literal 305 128)) {δ : ℝ}
    (j : Carried.Gacs.Paper.Frontier.Stage G a.design δ) {x : ℤ} {lo hi : Time}
    (r : MemberRun (Carried.Gacs.Paper.Frontier.Stage.A G j) x lo hi) (atZero : j.n = 0) :
    Quick (Carried.Gacs.Paper.Frontier.Stage.A G j) x lo hi := by
  revert r atZero
  refine Carried.Gacs.Paper.Frontier.Stage.rec (motive := fun j => MemberRun (Carried.Gacs.Paper.Frontier.Stage.A G j) x lo hi → j.n = 0 →
    Quick (Carried.Gacs.Paper.Frontier.Stage.A G j) x lo hi) (fun m n w k e r atZero => ?_) j
  change n = 0 at atZero
  subst n
  intro u t low high initial final
  have active := r.run.occupied u low (final.1.le.trans high)
  have g := r.tests t ⟨low.trans final.1.le,high⟩
  have marked := (a.design).base.marked
  obtain ⟨v,l,r,c⟩ := G.quick marked k x u t initial final (Bool.eq_false_iff.mpr active) g
  refine ⟨v,l,?_,?_⟩
  · exact r
  exact (Eleven.sameRead a.design.base.latent a.design.base.fit _ _ _ _).mpr c
end Moved.Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

namespace Moved.Gacs.Paper.Frontier.Stage
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Frontier _root_.Gacs.Paper.SelfOrg
local notation "Stage" => Carried.Gacs.Paper.Frontier.Stage
local notation "evaluated" => Carried.Gacs.Paper.Frontier.Stage.evaluated
local notation "startBirth" => Carried.Gacs.Paper.Frontier.Stage.startBirth
theorem climbWith (G : Ground) {owner : Installation} {g : Goal}
    (seen : Stage G (owner.design g) g.val → Prop)
    (base : ∀ j : Stage G (owner.design g) g.val, j.n = 0 → seen j)
    (step : ∀ j : Stage G (owner.design g) g.val, startBirth G j → seen j → evaluated G owner g j)
    (cold : ∀ j : Stage G (owner.design g) g.val, startBirth G j → seen j → evaluated G owner g j → Carried.Gacs.Paper.Frontier.Stage.activated G j)
    (next : ∀ j : Stage G (owner.design g) g.val, startBirth G j → seen j → evaluated G owner g j →
      ∀ ok : Carried.Gacs.Paper.SelfOrg.reliable G (Carried.Gacs.Paper.Frontier.Design.orbit G (owner.design g)) j.trial (j.n+1) j.w,
        seen (Carried.Gacs.Paper.Frontier.Stage.riseAfter G j ok))
    (trial : SelfOrg.Trial G (owner.design g).base g.val)
    (w : SelfOrg.Sample G (owner.design g).base) (initial : w ∈ SelfOrg.starts G trial) (n : ℕ) :
    ∃ ok : Carried.Gacs.Paper.SelfOrg.reliable G (Carried.Gacs.Paper.Frontier.Design.orbit G (owner.design g)) trial n w,
      let r : Stage G (owner.design g) g.val := ⟨trial,n,w,initial,ok⟩
      startBirth G r ∧ seen r := by
  induction n with
  | zero =>
    have ok := SelfOrg.ground G (Carried.Gacs.Paper.Frontier.Design.orbit G (owner.design g)) trial initial
    exact ⟨ok,Carried.Gacs.Paper.Frontier.Stage.startFloor G rfl,base _ rfl⟩
  | succ n ih =>
    obtain ⟨test,first,obs⟩ := ih
    let a : Stage G (owner.design g) g.val := ⟨trial,n,w,initial,test⟩
    have played := step a first obs
    have good := Carried.Gacs.Paper.Frontier.Stage.upReliable G owner g a played
    exact ⟨good,Carried.Gacs.Paper.Frontier.Stage.initialRise G a good played.exchange (cold a first obs played),
      next a first obs played good⟩
end Moved.Gacs.Paper.Frontier.Stage
