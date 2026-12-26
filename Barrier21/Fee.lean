module

public import Barrier21.Source

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Barrier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New} {D : Bool}

def restart (s : Level) (b h : Time) := max b h + 40*s.high

theorem deadline (last : LastStamp j o c v) (h₀ : Collapse j o c r v l b)
    (small : h ≤ r+100000000*halfRead j.s) :
    bandStart j (restart j.s b h)+2400*(j.s.Q:Time)*j.s.high ≤ traceEnd j.s b := by
  have span : attribSpan j.s = 846302829*halfRead j.s := by
    have eq : attribSpan j.s = (attribUnits:Time)*j.s.Q*j.s.high := by
      unfold attribSpan destruction tau attribUnits
      push_cast
      ring
    rw [eq,show attribUnits=846302829 by decide]
    unfold halfRead
    push_cast
    ring
  have early := h₀.early last
  unfold Doom.expiry at early
  rw [two_halves] at early
  have scale := huge j
  have pos := positive j.s
  unfold bandStart restart traceEnd
  rw [span,show (2400:Time)*j.s.Q*j.s.high = 2400*halfRead j.s by unfold halfRead;ring]
  rcases le_total h b with le|le
  · rw [max_eq_left le]
    rify at pos scale ⊢
    linarith only [pos,scale]
  rw [max_eq_right le]
  rify at early pos scale small ⊢
  linarith only [early,pos,scale,small]

theorem Protected.broken (quiet : Protected j o D a b v) (dry : j.clearBand o d v)
    (bd : b ≤ d) (endAt : bandStart j d ≤ traceEnd j.s b) (last : bandStart j d ≤ v) :
    BrokenRow j o d (bandStart j d) v := by
  refine ⟨dry,le_rfl,?_⟩
  intro dye mark
  obtain ⟨k,on,_,site⟩ := corridor_site (i:=0) j o D (by decide)
  have lo : b ≤ bandStart j d := bd.trans (le_self_add.trans le_self_add)
  apply quiet.none (i:=0) (by decide) lo last endAt
  rw [site]
  obtain ⟨m,home,_⟩ := mark k on
  exact ⟨home,m.live,m.former,m.age.trans (Nat.add_le_add_left
    (show 12000*j.s.Q ≤ stepCost j.s by unfold stepCost;omega) _)⟩

theorem distant (last : LastStamp j o c v) (h₀ : Collapse j o c r v l b)
    (cluster : Cluster j o c v X h) (side : ClearSide j o X D)
    (current : Nineteen.cohort j.r j.h o v) (spent : SpentAfter j o v) :
    DistantStrike j o r v := by
  obtain ⟨a,quiet⟩ := h₀.protected cluster side
  obtain ⟨i,on,t,early,tv,old⟩ := h₀.source quiet current
  have late : r+100000000*halfRead j.s < h := by
    by_contra! small
    have fee := deadline last h₀ small
    have lo : b ≤ restart j.s b h := (le_max_left b h).trans le_self_add
    have dry : j.clearBand o (restart j.s b h) v :=
      fun y site q after endAt => cluster.dry y site q
        ((add_le_add_left (le_max_right b h) _).trans_lt after) endAt
    have span : bandStart j (restart j.s b h) ≤ traceEnd j.s b := le_self_add.trans fee
    have broken := quiet.broken dry lo span (span.trans (early.le.trans tv))
    exact spent _ _ broken t ⟨fee.trans early.le,tv⟩ _ old.home old.old
  have hit : Hit j o c v X h := by
    rcases cluster.anchor with eq|hit
    · exact ((h₀.gap.after.trans le_self_add).not_gt (late.trans_eq eq)).elim
    exact hit
  exact ⟨X,h,hit.1,late,hit.2.2.1,hit.2.2.2,D,side,i,on,t,
    (return_date last h₀).trans_lt early,tv,old⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Barrier
