module

public import Gacs.Paper.Frontier.DuetLatestGoal
public import Harbor23.StudioTone
public import Gacs.Paper.Frontier.DuetLetterRead
public import Gacs.Paper.Frontier.DuetPaidDated
public import Gacs.Paper.Frontier.DuetImpactShoulders

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height
open Caller.Field Live.Access
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a b w t : Time} {x o : ℤ} {d : Bool} {scar : Fin 2 → ℕ}

/-- A physical vote on this child's actual strip. This does not presume where the
candidate came from or that any nearby member ever issued it. -/
def stampTone (j : MachineStage g) (e : j.New) (b : Time) :=
  ∃ r t, t ≤ e.v ∧ b ≤ t+500050*halfRead j.s ∧ r+267*j.s.high < t ∧
    ∀ i < j.s.Q, Splice.Watched j (Splice.pitch j e.x i) e.x r t

/-- A mask which leaves only columns far from all damage since any recent date. -/
def Fits {g : Goal} (j : MachineStage g) (e : j.New) (scar : Fin 2 → ℕ) : Prop :=
  ∀ c : Time, e.v ≤ c+2*j.s.next.high → scar 0 = 0 ∧
    ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
      ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
        let i := Caller.offset j.s f k
        Stage.inside j.s i 1000000000000000 ∧ j.cleanStrip e.x i 1000000000000000 c e.v

/-- The vote of the print and its raw letters off one mask. -/
def Sealed {g : Goal} (j : MachineStage g) (e : j.New) (scar : Fin 2 → ℕ) : Prop :=
  (∀ x b, LastOwner (g:=g) j e.x x b e.v → stampTone j e b) ∧
  ∃ d, Duet.Letters (g:=g) j e.x e.v d scar

/-- The print does not depend on the mask: any one which fits will do. -/
def sealedRead {g : Goal} (j : MachineStage g) (e : j.New) : Prop :=
  ∀ scar, Fits (g:=g) j e scar → Sealed (g:=g) j e scar

theorem fits_some (e : j.New) : ∃ scar, Fits (g:=g) j e scar := by
  let A := Ribbon.receiver305 g
  have lo : e.a+j.s.next.high < e.v := e.late
  have hi : e.v ≤ e.a+2*j.s.next.high := e.soon
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Gap15.affordable
      (Stage.Pending.room_of_width j.s A.margins.smallGap)))
  have scale : 6*j.s.high ≤ j.s.next.high := by
    have room := Nineteen.anchor_room j.s (Stage.Pending.room_of_width j.s A.margins.smallGap)
    rify at room ⊢
    linarith only [room,NNReal.coe_nonneg j.s.high,NNReal.coe_nonneg (Nineteen.lookback j.s:Time)]
  let u := e.v-2*j.s.next.high
  have uv : e.v ≤ u+2*j.s.next.high := le_tsub_add
  let book : j.RecoveryWindow := {
    y := e.x
    a := e.a
    u := u
    v := e.v
    guarded := e.openAt
    early := by
      intro r past
      rify at lo uv scale past ⊢
      linarith only [lo,uv,scale,past]
    past := by
      intro _ r past
      rify at lo uv cost past ⊢
      linarith only [lo,uv,cost,past]
    stop := by
      rify at hi scale pos ⊢;linarith only [hi,scale,pos]
    after_start := fun cap => by
      by_contra! brief
      have edge : u ≤ 0+2*j.s.high := by simpa only [zero_add] using brief
      have row := (cap.2.1 0 zero_le edge).1
      have q := row.2.2 0 (show 0 < j.s.Q by have := (stages j.s).1; omega)
      have h : j.present (Nineteen.place j.s e.x 0) 0 := q.1
      have first := dormant_zero h
      exact Kind.noConfusion (first.1.symm.trans q.2) }
  obtain ⟨m,edge,dry⟩ := Curtain.largeShoulders book A.scale A.margins.smallGap A.width
    (Stage.patch_size (Stage.Pending.room_of_width j.s A.margins.smallGap))
  refine ⟨m,fun c late => ⟨edge,fun f away k => ?_⟩⟩
  obtain ⟨mid,safe⟩ := dry f.val away f.isLt k.val (k.isLt.trans_eq (Height.width j.s A.scale))
  exact ⟨mid,fun n near v date => safe n near v ⟨(tsub_le_iff_right.mpr late).trans date.1,date.2⟩⟩

theorem sealedRead.letters (h : sealedRead (g:=g) j e) : ∃ d scar, Duet.Letters (g:=g) j e.x e.v d scar :=
  let ⟨m,fits⟩ := fits_some (g:=g) e
  let ⟨d,ink⟩ := (h m fits).2
  ⟨d,m,ink⟩

theorem sealedRead.there (h : sealedRead (g:=g) j e) : j.U.L.present e.read :=
  let ⟨_,_,ink⟩ := h.letters
  ink.there

theorem sealedRead.stamp (h : sealedRead (g:=g) j e) (x : ℤ) (b : Time)
    (owner : LastOwner (g:=g) j e.x x b e.v) : stampTone j e b :=
  let ⟨m,fits⟩ := fits_some (g:=g) e
  (h m fits).1 x b owner

theorem paidWatch (bank : PaidRow (g:=g) j o a t) (wt : w ≤ t)
    (vote : Splice.Voted j o a w d) :
    ∀ i < j.s.Q, Splice.Watched j (Splice.pitch j o i) o a w := by
  intro i site
  obtain ⟨c,reads⟩ := bank.site (l:=i) (by unfold innerAddr;omega)
  exact ⟨(vote i site).1.1,c.short wt,fun v h => reads v ⟨h.1,h.2.trans wt⟩,
    wt.trans bank.span⟩

theorem from_vote (owner : LastOwner (g:=g) j e.x x b e.v)
    (warm : a+267*j.s.high < w) (soon : b ≤ a+1300*halfRead j.s)
    (stop : w ≤ e.v) (cover : ∀ i < j.s.Q, Splice.Watched j (Splice.pitch j e.x i) e.x a w)
    (ink : Duet.Letters (g:=g) j e.x e.v (Launch.tone (atCell j.A ⟨Splice.pitch j e.x 0,w⟩)) scar) :
    Sealed (g:=g) j e scar := by
  have eq : e.read = _ := ink.word
  refine ⟨?_,_,ink⟩
  intro y c last
  have ca := (owner.2.2 y c last.2.1 last.1).trans soon
  refine ⟨a,w,stop,ca.trans (add_le_add (le_self_add.trans warm.le)
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le)),warm,cover⟩

theorem noEmpty (both : ∀ d : Bool, Duet.Letters (g:=g) j o t d scar) : False := by
  have bad := (both false).stored.symm.trans (both true).stored
  have z : false = true := congrArg (fun r : j.U.S => r.2.1.core.val.color) bad
  contradiction

end
end Gacs.Paper.Frontier.Cradle.Glass

