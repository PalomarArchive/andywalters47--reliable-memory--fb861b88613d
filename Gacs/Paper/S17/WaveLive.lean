module

public import Gacs.Paper.Control.Donor
public import Gacs.Paper.S17.Wave

/-! 17.2 → paid prehistory of Finish. On a member row satisfying the original edge tests, the coupled control table cannot cause a death, a new mark or a hidden miss of the March count. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

/-- Interior member links are intact. The only missing links
permitted here are the protected colony ends. -/
structure Quiet (i : Input (Control.S s)) : Prop where
  here : i.center.2.kind = .member
  cold : (cells i).center.frozen.val = 0
  near : ∀ j, (i.side j).2.kind = .member
  free : ∀ j, ((cells i).side j).frozen.val = 0
  active : ∀ j, ((cells i).side j).doomed = false
  linked : ∀ j, paired (cells i) j ∨ endCell j (cells i).center.toHead
  firm : ∀ j, ¬lacks i j

namespace Quiet
variable (q : Quiet i)
include q

/-- Every effective port on this member row is the unmasked
port, for the complete record and the adjacency bit. -/
theorem present : masked i = i := by
  have p : i.center.2.kind ≠ .vac := by simp [q.here]
  have v : ∀ j, (i.side j).2.kind.live := by intro j; rw [q.near]; trivial
  simp [masked,p,v]

/-- The only missing edges are ordinary protected ends. -/
theorem sheltered (j : Bool) : ¬exposed (cells i) j := by
  rintro ⟨_,a,b⟩
  apply b
  exact Or.inl ⟨q.here,(q.linked j).resolve_left a⟩

/-- The guard for a new Freeze mark and both propagation
guards fail, so this call keeps the pin at zero. -/
theorem stays_clear : (freezeStep i).pin.val = 0 := by
  have h (j : Bool) : ¬blindPulse (pulseRead i) j :=
    fun l => q.sheltered j l.1
  have e (j : Bool) : ¬discrepancy (rows (pulseRead i)) j :=
    fun l => q.sheltered j l.1
  have k (j : Bool) : ¬receives (rows (pulseRead i)) j := by
    intro g
    have a : 1 ≤ |((cells i).side j).frozen.val| := g.2.1.1
    simp [q.free] at a
  have short : ¬farPulse (frost (pulseRead i).center i.center.2.thawWait).pin := by
    change ¬delta < ((cells i).center.frozen).val.natAbs
    rw [q.cold]; decide
  simp only [freezeStep,lackSide_none i q.firm,propped,pinWrite,ite_eq_right (h _),ite_eq_right (e _),
    dite_eq_right (fun g : leftNearer (rows (pulseRead i)) => k _ g.1),dite_eq_right (k _),clear_near short]
  simp only [frost,thaw]
  change (if (waitStep true i.center.2.thawWait).1 = true then Fourteen.blank else (cells i).center.frozen).val = 0
  rw [show (cells i).center.frozen = Fourteen.blank from Subtype.ext q.cold,ite_self]
  rfl

/-- One call on this row raises the supported distance by one on each side. -/
theorem deeper {n : ℕ} (side : ∀ j, Control.holds n (i.side j).2 j)
    (awake : ∀ j, (i.side j).2.death.dying = false) (j : Bool) :
    min (min ((n+1:ℕ):ℤ) healSpan) (roomAt s i.center.2.core.val.addr.val j) ≤
      ((depthStep i j).val:ℤ) :=
  depth_grows i q.here ((q.linked j).symm.imp_right fun l => ⟨l,q.near j,awake j,side j⟩)

/-- None of Purge, Decay, live contests or passive arm
requests can force this member to spend a Die call. -/
theorem stable : ¬charged i := by
  rintro (p|⟨j,r⟩|⟨j,no,cover,_⟩|⟨_,j,g⟩|⟨_,j,w,n⟩|⟨⟨j,c⟩,_⟩|timeout)
  · exact p.1 q.here
  · have m : i.center.2.kind = .germ := r.1.1
    simp [q.here] at m
  · rcases q.linked j with edge|e
    · exact no ⟨edge,fun _ => q.near _⟩
    exact purge_member i q.here cover (.inl ⟨q.here,e⟩)
  · exact q.sheltered j ((member_edge _ j q.here).mp g)
  · have f : stronger j ((front i).side j |>.wish (!j)) (front i).center.kind :=
      n.1.2.2.1.1
    rw [n.1.2.2.2.1,show (front i).center.kind = .member from q.here] at f
    cases w <;> cases j <;> exact absurd f (by decide)
  · simp [q.here] at c
  exact timeout.1.2.1 q.here

/-- Up to, but excluding, the last age, the table applies
the ordinary clock write and no competing death or Finish. -/
theorem before (pre : (cells i).center.age.val < s.U-1) :
    Control.step s i = assembled i (proceed i (fresh p₁)) := by
  have alive : i.center.2.kind.live := by rw [q.here]; trivial
  have stop : ¬ending i := fun f => pre.ne f.1
  rw [Control.step,q.present,Control.update,Control.change,ite_eq_right alive.1,ite_eq_right alive.2,living,
    timerOut,ite_eq_right q.stable]
  dsimp only
  rw [ite_eq_right stop,Control.commit,ite_eq_right (show (proceed i (fresh p₁)).kind ≠ .vac from alive.1)]

/-- A continuing member with an outstanding countdown or
a blocking sibling stays a member, even at the last age. -/
theorem held (stop : ¬ending i) :
    Control.step s i = assembled i (proceed i (fresh p₁)) := by
  have alive : i.center.2.kind.live := by rw [q.here]; trivial
  rw [Control.step,q.present,Control.update,Control.change,ite_eq_right alive.1,ite_eq_right alive.2,living,
    timerOut,ite_eq_right q.stable]
  dsimp only
  rw [ite_eq_right stop,Control.commit,ite_eq_right (show (proceed i (fresh p₁)).kind ≠ .vac from alive.1)]

/-- After paying the clock and checking the neighboring old
members, a true Finish writes the expected member and age. -/
theorem finishes (last : (cells i).center.age.val = s.U-1)
    (live : (cells i).center.doomed = false)
    (safe : safeCut i) (due : i.center.2.marchWait.val = 1) :
    Control.step s i = assembled i
      ⟨finishCore i,fresh p₁,i.center.2.passive,(controlStep i).1⟩ := by
  have alive : i.center.2.kind.live := by rw [q.here]; trivial
  have stop : ending i :=
    ⟨last,fun f => f.1 q.here,by simp [channel,q.here],.inl q.cold,safe,fun _ _ => due,
      fun _ h => (Bool.false_ne_true (live.symm.trans h)).elim⟩
  have stay : ¬Control.terminal i := by simp [Control.terminal,q.here,live]
  rw [Control.step,q.present,Control.update,Control.change,ite_eq_right alive.1,ite_eq_right alive.2,living,
    timerOut,ite_eq_right q.stable]
  dsimp only
  rw [ite_eq_left stop,finish,ite_eq_right stay,Control.commit]
  rfl

end Quiet

/-- The low half of the March countdown starts only after support is fully counted. -/
theorem owed_firm {z : D s} (phase : z.marchWait.val = owed d t) (deep : Control.holds (t+1) z j) :
    ¬(z.marchWait.val ≤ pause ∧ (z.depth j).val < healSpan ∧
      ((z.depth j).val:ℤ) < roomAt s z.core.val.addr.val j) := by
  rintro ⟨a,b,c⟩
  have wide : healSpan = 43 := rfl
  have p : pause = 65 := rfl
  have late : 67 ≤ t := by
    rw [phase,p] at a
    unfold owed at a
    split_ifs at a <;> omega
  unfold Control.holds at deep
  omega

end
end Gacs.Paper.Seventeen.Turn
