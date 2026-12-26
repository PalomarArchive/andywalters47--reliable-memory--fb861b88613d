module

public import Survey23.OneCore
public import Reach22.Window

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


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage

open Seventeen.Locus
namespace OneCore

/-- The observation interval may cross exceptional exits.
No PaidExit is needed for the story of a single surviving member. -/
structure Trail (j : MachineStage g) (o x : ℤ) (a b : Time) : Prop where
  covered : FrontTests j.A x a b
  column : Seventeen.Locus.Column j.A x a b
  see : ∀ z ∈ Set.Icc a b, viewed j.A x z
  older : ∀ z ∈ Set.Icc a b,
    Twelve.colony x (atCell j.A ⟨x,z⟩).toHead = o →
    ¬Mature (atCell j.A ⟨x,z⟩) (15000000*j.s.Q)
  short : b ≤ a+reachSpan j.s

theorem trail (area : Coverage (g:=g) j o a t) (floor : 4*j.s.high ≤ a)
    (spent : Spent (g:=g) j o a t) (on : i < j.s.Q)
    (au : a ≤ u) (uv : u ≤ v) (roof : v ≤ t) (span : v ≤ u+reachSpan j.s) :
    Trail (g:=g) j o (pitch j o i) u v := by
  have start : 2*j.s.high ≤ u :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (floor.trans au)
  have band := (area.paid au roof start span).check i on (pitch j o i) (by simp)
  exact ⟨sightTests area floor au uv roof _ on,band.1,band.2,
    fun z h => spent z ⟨au.trans h.1,h.2.trans roof⟩ _,span⟩

namespace Trail
variable (R : Trail (g:=g) j o x a b)
include R

theorem lane (paid : ∀ z ∈ Set.Icc a b, belonging j.A o x z → j.PaidExit x z) :
    Lane (g:=g) j o x a b := ⟨R.covered,R.column,R.see,R.older,paid,R.short⟩

theorem scan (done : t ≤ b) : Seventeen.Locus.Column j.A x (startRim j.s a) t := by
  have d := R.column.short done
  have e : a ≤ startRim j.s a := le_self_add
  exact {d with ready := d.ready.trans e, check := fun _ h => d.check _ ⟨e.trans_lt h.1,h.2⟩, other := fun side _ h => d.other side _ ⟨e.trans h.1,h.2⟩}

theorem story (_early : beginRim j.s a ≤ t) (done : t ≤ b)
    (on : belonging j.A o x t) :
    (∀ u ∈ Set.Icc (beginRim j.s a) t, belonging j.A o x u) ∨
      ∃ u v dir, Taken j.A x (startRim j.s a) t o u v dir := by
  have law := j.table (Sprout.funds j)
  have col := R.scan done
  by_cases whole : Seventeen.Locus.Column.unbroken j.A x (startRim j.s a) t
  · left
    intro u range
    have h := initial_segment col law whole on
      ((warmRim j.s a).2.trans_le range.1) range.2
    have before := ((warmRim j.s a).1.trans (geared j.s a)).trans_le range.1
    have au := le_self_add.trans before.le
    have seen := R.see u ⟨au,range.2.trans done⟩
    have seen' := R.see t ⟨au.trans range.2,done⟩
    rw [←R.column.high] at before
    by_cases mem : (atCell j.A ⟨x,u⟩).kind = .member
    · exact (h.current R.column law before done seen' seen mem).1
    obtain ⟨hold⟩ := h.history R.column before done seen R.short
    have old := hold.old law mem on.2
    exact (R.older u ⟨au,range.2.trans done⟩ (h.colony R.column law before done seen')
      ⟨h.2.2 _ ⟨le_rfl,range.2⟩,mem,old.trans (Nat.add_le_add_left hold.charges _)⟩).elim
  right
  have lim : t ≤ startRim j.s a + attribSpan j.s :=
    (done.trans R.short).trans (add_le_add le_self_add (le_self_add.trans (inside_full j.s)))
  exact col.broken law j.orders (within_J lim) (by
    have prior := law.budget.cover
    unfold lossJ at prior
    omega) on whole

theorem donorLife
    (end' : v ≤ b) (gift : Taken j.A x (startRim j.s a) v o p q D) :
    Chain.staysOn (g:=g) j o (near j.A x D) p q := by
  have f := Sprout.funds j
  have restore : Restored j.A x D p q v :=
    ⟨gift.prior,gift.early,gift.change,gift.grant,gift.latest,fun z h => (gift.kept z h).2⟩
  have keep := (restore.parent j.ground (j.protocol f)
    R.covered (le_self_add.trans_lt (gift.first.trans gift.prior)) (gift.latest.trans end')).1
  have donor := gift.parent (j.table f) (R.scan end')
  intro z h
  exact stillHere (keep.during le_rfl h.1 h.2) donor

theorem coreGrant
    (here : mid (g:=g) j o x) (tb : t ≤ b)
    (e : Taken j.A x (startRim j.s a) t o p w D) :
    mid (g:=g) j o (near j.A x D) := by
  have parent := e.parent (j.table (Sprout.funds j)) (R.scan tb)
  have z := (e.grant.issued (e.kept w ⟨le_rfl,e.latest⟩).2 (j.protocol (Sprout.funds j)).heal).2.2.1
  have give := z.2.2.1
  change directionOK D (j.fields.repair _).toActor.toCell at give
  rw [j.fields.actor] at give
  obtain ⟨k,pos,side⟩ := here
  have hr := matchPitch (c:=atCell j.A ⟨near j.A x D,p⟩) pos parent.1 _ (offsetPitch j x D)
  change directionOK (s:=j.s) D (atCell j.A ⟨near j.A x D,p⟩) at give
  unfold directionOK towards at give
  rw [hr] at give
  refine ⟨k+sign D,?_,?_⟩
  · rw [offsetPitch,pos,add_mul,add_assoc]
  cases D <;> simp [sign,Twelve.delta,abs_le] at give side ⊢ <;> omega



end Trail

/-- Follow the real grant read whenever it is still later than v.
A switch occurs at an integer, so each such read strictly lowers the floor. -/
theorem return_mid (area : ∀ y, mid (g:=g) j o y → Trail (g:=g) j o y a b)
    (beg : beginRim j.s a ≤ v) (vt : v ≤ t) (tb : t ≤ b)
    (here : mid (g:=g) j o x) (seen : belonging j.A o x t) :
    ∃ y, mid (g:=g) j o y ∧ belonging j.A o y v := by
  suffices h : ∀ m : ℕ, ∀ t x, ⌊t⌋₊ ≤ m → v ≤ t → t ≤ b → mid (g:=g) j o x →
      belonging j.A o x t → ∃ y, mid (g:=g) j o y ∧ belonging j.A o y v from
    h _ t x le_rfl vt tb here seen
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t x cap low high hx hit
    have L := area x hx
    rcases L.story (beg.trans low) high hit with old|⟨p,q,D,gift⟩
    · exact ⟨x,hx,old v ⟨beg,low⟩⟩
    rcases le_or_gt q v with early|late
    · exact ⟨x,hx,gift.kept v ⟨early,low⟩⟩
    have parent := L.coreGrant hx high gift
    have live := L.donorLife high gift
    rcases le_or_gt p v with prior|after
    · exact ⟨_,parent,live v ⟨prior,late.le⟩⟩
    have small : ⌊p⌋₊ < m := by
      obtain ⟨n,eq⟩ := switches_integer j.gridline gift.change
      exact ((Nat.floor_lt zero_le).mpr (gift.prior.trans_eq eq)).trans_le
        ((Nat.le_floor (eq.ge.trans gift.latest)).trans cap)
    exact ih _ small p _ le_rfl after.le (gift.prior.le.trans (gift.latest.trans high))
      parent (live p ⟨le_rfl,gift.prior.le⟩)
end OneCore

end Passage
end Spine
end FirstInk
end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
