module

public import Ports.Lone
public import Ports.Broad
public import Ports.Empty
public import Finish.Stay

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.11–12, 20.2. **A strike inside the period before a capture.** The capture
finds the codeword of that period's output, off a mask chosen in advance. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Deposit.Charge
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {a b t u z w snap : Time} {i m n : ℕ}
  {q : j.RecoveryWindow} {scar : Fin 2 → ℕ} {r : Fin 3}


/-- All used columns off the mask are away from the strikes of the waiting period. -/
def MaskAway (j : MachineStage g) (oY : ℤ) (oV : Time) (q : j.RecoveryWindow) (u : Time) (scar : Fin 2 → ℕ) : Prop :=
  ∀ p, Twenty.outside scar p → p < Live.Parity.Height.checks j.s+8 →
    ∀ bit, bit < 54*j.s.P → Away oY oV q u (54*j.s.P*p+bit)

/-- Hold has the codeword of `z`, off a given mask, ready to be copied at `t`. -/
def HoldAt (j : MachineStage g) (scar : Fin 2 → ℕ) (o : ℤ) (t : Time) (z : j.U.S) : Prop :=
  ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val → ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
    let y := Nineteen.place j.s o (Caller.offset j.s f k)
    ∃ u, Caller.Protected (Ribbon.receiver305 g) j y u t ∧ j.s.growing ≤ (j.cell (j.h y u)).2.core.val.age.val ∧
      (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h y u)).narrow (Slot.box Slot.hold (Scalar.rail j.s f)) =
        Ribbon.symbols j.s (Ribbon.receiver305 g).scale z f k

/-- **The voted word is there at the next capture**, off the given mask. -/
theorem voted_at (init : j.startBirth) (H : Between j oY oA oV u w)
    (qy : q.y = oY) (qu : q.u = u) (qv : q.v = w)
    (away : MaskAway j oY oV q u scar)
    (h : Six.Schedule q) (both : Any.Twin h z₀ r) :
    ∃ b, HoldAt j scar oY w (Any.output z₀ b) := by
  obtain ⟨snap,b,seen,held⟩ := Any.voteAt h both (covered h away)
  have raw := held.raw
  let hits := fun c => ∃ X, j.strike oY (leadIn j.s u) oV X c
  obtain ⟨M,sM,Ms,row,late,long',apart⟩ := late_row (hits:=hits)
    (fun c d ⟨_,x⟩ ⟨_,y⟩ => (j.near_hit H.band x y).2.2) (by
      rintro c uc cv ⟨X,on,_,bad⟩
      rw [qu] at uc
      rw [qv] at cv
      refine ⟨X,?_,(tsub_le_self.trans_lt uc).trans_le le_self_add,
        cv.trans (add_le_add_left H.stop _),bad⟩
      rw [qy] at on
      change _ ≤ X ∧ X < _ at on
      unfold Ten.lo Ten.hi Ten.pad at on
      simp only [Bool.false_eq_true,ite_false] at on
      unfold Stage.reach
      omega) h seen
  have long : q.u+8*length j.s ≤ (M:Time) := by
    refine le_trans (add_le_add_right ?_ _) long'
    unfold length halfRead
    rw [←mul_assoc (8:Time)]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have Mw : (M:Time) ≤ w := Ms.le.trans (h.above.date.2.trans_eq qv)
  refine ⟨b,fun f out k => ?_⟩
  have A := away f.val out f.isLt k.val (k.isLt.trans_eq (Height.width j.s (Ribbon.receiver305 g).scale))
  have keep := column init H A (qy ▸ row) Mw (qy ▸ late) (qu ▸ long) (fun X c st => apart c ⟨X,st⟩)
  refine ⟨M,keep.1,keep.2,?_⟩
  have word := raw f out k M sM Ms
  rw [qy] at word
  exact (word keep.2).trans (bit_symbol _ f k)

/-- **The new vacant letter is there at the next capture**, off the given mask. -/
theorem quit_at (init : j.startBirth) (H : Between j oY oA oV u w)
    (qy : q.y = oY) (qu : q.u = u) (qv : q.v = w)
    (away : MaskAway j oY oV q u scar)
    (h : Six.Schedule q) {z₀ : Ten.Input j.U.S} (both : Any.Quit.Twin h z₀ r) :
    HoldAt j scar oY w (Any.output z₀ false) := by
  obtain ⟨snap,seen⟩ := Any.reading h
  have raw := Any.Quit.raw both (covered h away) seen
  let hits := fun c => ∃ X, j.strike oY (leadIn j.s u) oV X c
  obtain ⟨M,sM,Ms,row,late,long',apart⟩ := late_row (hits:=hits)
    (fun c d ⟨_,x⟩ ⟨_,y⟩ => (j.near_hit H.band x y).2.2) (by
      rintro c uc cv ⟨X,on,_,bad⟩
      rw [qu] at uc
      rw [qv] at cv
      refine ⟨X,?_,(tsub_le_self.trans_lt uc).trans_le le_self_add,
        cv.trans (add_le_add_left H.stop _),bad⟩
      rw [qy] at on
      change _ ≤ X ∧ X < _ at on
      unfold Ten.lo Ten.hi Ten.pad at on
      simp only [Bool.false_eq_true,ite_false] at on
      unfold Stage.reach
      omega) h seen
  have long : q.u+8*length j.s ≤ (M:Time) := by
    refine le_trans (add_le_add_right ?_ _) long'
    unfold length halfRead
    rw [←mul_assoc (8:Time)]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have Mw : (M:Time) ≤ w := Ms.le.trans (h.above.date.2.trans_eq qv)
  refine fun f out k => ?_
  have A := away f.val out f.isLt k.val (k.isLt.trans_eq (Height.width j.s (Ribbon.receiver305 g).scale))
  have keep := column init H A (qy ▸ row) Mw (qy ▸ late) (qu ▸ long) (fun X c st => apart c ⟨X,st⟩)
  refine ⟨M,keep.1,keep.2,?_⟩
  have word := raw f out k M sM Ms
  rw [qy] at word
  exact (word keep.2).trans (bit_symbol _ f k)

/-- The capture copies it. -/
theorem HoldAt.spells {o : ℤ} {z : j.U.S} (held : HoldAt j scar o t z) (cap : captures j.r j.h o t)
    (qy : q.y = o) (qu : q.u = t) : Duet.Any.Spells g j scar z (Duet.Any.oldAt q) := by
  subst qy qu
  refine Duet.Any.Spells.ofRails fun f away k => ?_
  obtain ⟨u,alive,age,word⟩ := held f away k
  exact (Caller.deliverHold (Ribbon.receiver305 g) j alive age
    (Caller.young (Ribbon.receiver305 g) j cap (Scalar.inside (s:=j.s) (Ribbon.receiver305 g).scale f k))
    (Scalar.rail j.s f)).trans word

/-- The word of a row at its capture, as its decoder reads it. -/
theorem row_reads {o : ℤ} (cap : captures j.r j.h o t) : j.paints (fromRow j.r j.h o t)
    (Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util
      (Ribbon.bands (Ribbon.receiver305 g).frame j.n (Nineteen.block j.s j.L j.h o t))) :=
  ⟨j.r.tracks.hue (Nineteen.block j.s j.L j.h o t),(Nineteen.retained_at j.gridline cap.self).trans
    (congrArg (Upper.stain (j.r.tracks.hue (Nineteen.block j.s j.L j.h o t)))
      (Ribbon.installedReads (p:=(Ribbon.receiver305 g).frame) (n:=j.n)
        (Ribbon.receiver305 g).scale ((Ribbon.receiver305 g).headerWidth j.n) (Nineteen.block j.s j.L j.h o t)).symm)⟩

/-- Two undamaged passes with one input that resets the letter print the same data and the leave tag. -/
theorem reset_twin {s : Six.Schedule q} {z₀ : Ten.Input j.U.S}
    (gone : z₀.center.2.1.kind = .vac ∨ (Shelter.Any.issuedBy (g:=g) z₀).kind = .vac)
    (pass : ∀ k, k ≠ r → ∃ p : Duet.Any.Record q k, Duet.Any.fitsSix q s k p ∧ p.vote.arg = z₀) :
    Any.Quit.Twin s z₀ r := by
  rcases gone with empty|gone
  · intro k ne
    obtain ⟨p,ok,eq⟩ := pass k ne
    have lv := p.vote.leaving_empty (by rw [eq]; exact empty)
    have lv' : Any.Leaving q k (s.ca k) (s.cb k) := by
      rw [← ok.2.1,← ok.2.2.1]; exact lv
    have pr' : Any.Printed q z₀ k (s.ca k) (s.cb k) := by
      rw [← ok.2.1,← ok.2.2.1,← eq]; exact p.vote.printed
    exact ⟨ok.2.2.2,pr',lv',p.vote.toFlight,ok.1,ok.2.1,ok.2.2.1⟩
  exact quit_twin gone pass

/-- **Two linked captures of a colony: the second finds a codeword**, off the given mask. Nothing is asked about the
first word, about the inputs, or about the date of the strike. -/
theorem struck_period {p : j.RecoveryWindow} (init : j.startBirth) (away : MaskAway j p.y p.v p p.u scar)
    (capU : captures j.r j.h p.y p.u) (capF : captures j.r j.h p.y p.v) (uv : p.u < p.v)
    (H : Between j p.y p.a p.v p.u p.v) :
    ∃ z : j.U.S, Shelter.Duet.Any.Solid z ∧ HoldAt j scar p.y p.v z := by
  obtain ⟨z,uz,zw,_,_,row,high⟩ := Nineteen.another_capture j.gridline capU capF uv H.link
  obtain ⟨s,_⟩ := Duet.Any.plan (e:=p) init capU uz.le zw.le row high
  obtain ⟨m,k,z₀,_,pass⟩ := Duet.Any.one_input s (Duet.Any.tags_stay s)
  by_cases out : z₀.vote.arg.center.2.1.kind = .vac ∨ (Shelter.Any.issuedBy (g:=g) z₀.vote.arg).kind = .vac
  · refine ⟨_,fun gone => ?_,quit_at init H rfl rfl rfl away s (reset_twin out pass)⟩
    exact vacant_tr _ _ _ _ _ gone
  rw [not_or] at out
  obtain ⟨b,held⟩ := voted_at init H rfl rfl rfl away s (r:=m) (Any.twin s (fun r ne => by
    obtain ⟨f,ok,eq⟩ := pass r ne
    refine ⟨f.vote,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,⟨?_,?_⟩,congrArg j.U.Tr eq⟩
    · rw [eq]; exact out.1
    rw [eq]; exact out.2))
  have proper : j.proper z₀.vote.arg :=
    ⟨Upper.dress_clean _ ⟨fun bad => out.1 bad.1,fun _ => Ribbon.interpreted_clean _⟩,Upper.tone_dress _ _,
      Upper.dress_matched _ _⟩
  refine ⟨_,fun gone => ?_,held⟩
  have k := out.2
  change (WorkBand.issued (Ribbon.receiver305 g) j z₀.vote.arg).kind ≠ .vac at k
  rw [WorkBand.Finish.issuedExact (Ribbon.receiver305 g) j proper] at k
  exact (k gone).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.struck_period
