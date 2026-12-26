module

public import Ports.Lanes
public import Wait.WindowBorn

/-! CLAUDE_1, 24 December 2026. §§18.3, 19.6, 20.2. **What a row captures is a codeword.** With a strike soon after the
capture, there is one mask of two short stretches that covers it, off which the captured bank spells one clean letter:
the output of the finished period, or the print of a new row. With `Lanes`, it does so to the end of Process. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
noncomputable section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Legal Live.Parity Start.LiftSlot
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {t : Time} {y : ℤ} {s : Six.Schedule e} {scar : Fin 2 → ℕ} {z : j.U.S}

/-- Rails which carry the symbols of `z` spell `z`. -/
theorem Spells.ofRails (rails : ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
      (Caller.bank (Ribbon.receiver305 g).frame j.n
        (j.h (Nineteen.place j.s e.y (Caller.offset j.s f k)) e.u)).narrow (Slot.box Slot.util (Scalar.rail j.s f)) =
      Ribbon.symbols j.s (Ribbon.receiver305 g).scale z f k) : Spells g j scar z (oldAt e) := by
  let A := Ribbon.receiver305 g
  intro f away
  funext k
  have same : Ribbon.canonical (s:=j.s) A.scale z = Ribbon.symbols j.s A.scale z :=
    congrArg (RS.binaryCode (n:=checks j.s) (t:=4) (degree j.s A.degree) (header_room j.s A.scale)).encode
      (Ribbon.labels A.scale z)
  let i := Caller.offset j.s f k
  have on : i < j.s.Q := Scalar.inside (s:=j.s) A.scale f k
  have eq := Caller.link A.frame j.n (Nineteen.block j.s j.L j.h e.y e.u) i on
    (Slot.box Slot.util (Scalar.rail j.s f))
  have done := (eq.trans (rails f away k)).trans (congrFun (congrFun same f) k).symm
  have width := Height.width j.s A.scale
  dsimp only [Ribbon.wordAt]
  rw [show RS.width (degree j.s A.degree)*f.val = 54*j.s.P*f.val from congrArg (· * f.val) width]
  by_cases l : f.val < checks j.s
  · rw [ite_eq_left l]
    erw [Scalar.rail,decide_eq_false (not_not.mpr l)] at done
    exact done
  rw [ite_eq_right l]
  erw [Scalar.rail,decide_eq_true l] at done
  exact done

/-- The captured word of a row which finished a period before is that period's output. -/
theorem existing_spelled (init : j.startBirth) (h : Struck e y t) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) (previous : Prior e) :
    ∃ scar x b, Ten.clean j.U.L x ∧ (j.U.Tr x).1.kind ≠ .vac ∧ Shield e s scar ∧ Spells g j scar (b,j.U.Tr x) (oldAt e) := by
  obtain ⟨w,z,b,c⟩ := findCut init h s cap previous
  have hold := stays e c cap
  obtain ⟨scar,shield,trace⟩ := transfer e c cap hold s
  let A := Ribbon.receiver305 g
  let x := atMachine A j e.y (seedAt j.s w) b
  have ridge := c.stretch
  have data : Two j e.y (seedAt j.s w) b x := actualFeeds A j ridge
  have on : 0 < j.s.Q := by have := (stages j.s).1; omega
  have kept : (issued A j x).kind ≠ .vac := by
    intro dead
    have die := (WorkBand.retire A j ridge data on).trans (decide_eq_true (Or.inr dead))
    exact Bool.false_ne_true ((hold 0 on).symm.trans die)
  have empty : x.center.2.1.kind ≠ .vac := fun no =>
    Bool.false_ne_true ((hold 0 on).symm.trans
      ((WorkBand.retire A j ridge data on).trans (decide_eq_true (Or.inl no))))
  have clean : j.proper x := WorkBand.Cycle.machineClean A j
  have live : (j.U.Tr x).1.kind ≠ .vac := fun bad =>
    kept (by rw [WorkBand.Finish.issuedExact A j clean];exact bad)
  refine ⟨scar,x,WorkBand.Finish.toss A j e.y (seedAt j.s w) b,clean.1,live,shield,Spells.ofRails fun f away k => ?_⟩
  obtain ⟨alive,age⟩ := trace f away k
  have after := Caller.deliverHold A j alive age (Caller.young A j cap (Scalar.inside (s:=j.s) A.scale f k))
    (Scalar.rail j.s f)
  refine (after.trans (WorkBand.Banks.holdWord A j ridge data clean empty live f k)).trans ?_
  exact congrFun (congrFun (congrArg (RS.binaryCode (n:=checks j.s) (t:=4) (degree j.s A.degree)
    (header_room j.s A.scale)).encode (Ribbon.labels A.scale _)) f) k

theorem asleep_clean (j : Stage (Assembly.receiver.design g) g.val) (d : Bool) :
    Solid (asleep j.s d : j.U.S) :=
  fun gone => ((idle j.s.next d).property gone).elim

/-- The captured word of a new row is its print. -/
theorem born_spelled (init : j.startBirth) (h : Struck e y t) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) (fresh : ¬Prior e) :
    ∃ scar d, Shield e s scar ∧ Spells g j scar (asleep j.s d) (oldAt e) := by
  obtain ⟨d,scar,shield,ink⟩ := bornLetters init h s cap fresh
  exact ⟨scar,d,shield,Spells.ofRails fun f away k => ink f away k⟩

/-- **A strike soon after a capture finds a codeword, and one mask covers it.** -/
theorem spelled (init : j.startBirth) (h : Struck e y t) (s : Six.Schedule e) (cap : captures j.r j.h e.y e.u) :
    ∃ scar, ∃ z : j.U.S, Solid z ∧ Shield e s scar ∧ Spells g j scar z (oldAt e) := by
  by_cases previous : Prior e
  · obtain ⟨scar,x,b,_,live,shield,word⟩ := existing_spelled init h s cap previous
    exact ⟨scar,_,fun gone => (live gone).elim,shield,word⟩
  obtain ⟨scar,d,shield,word⟩ := born_spelled init h s cap previous
  exact ⟨scar,_,asleep_clean j d,shield,word⟩

/-- **The captured word stands, strike or not, to the end of Process.** -/
theorem spelled_stands (init : j.startBirth) (h : Struck e y t) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) : ∃ scar,
    ∃ z : j.U.S, Solid z ∧
      Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util (oldAt e) = z ∧
      ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
      ∀ l : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
      ∀ v ∈ Set.Ico e.u s.summit,
        heightAt j e.y (posAt j.s (Ribbon.receiver305 g).degree p l) v+1 < j.s.process →
        Serving.plane j e.y v (posAt j.s (Ribbon.receiver305 g).degree p l) (Slot.box Slot.util (laneAt j.s p)) =
          Ribbon.canonical (Ribbon.receiver305 g).scale z p l := by
  obtain ⟨scar,z,clean,shield,word⟩ := spelled init h s cap
  exact ⟨scar,z,clean,word.read clean,fun p away l v date late =>
    shield.stands cap word clean p away l date late⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.spelled_stands
