module

public import Fork21.Coverage

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Damage
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New}


theorem band_fee (j : MachineStage g) (d : Time) :
    bandStart j d+2400*(j.s.Q:Time)*j.s.high ≤ traceEnd j.s d := by
  have span : attribSpan j.s = (attribUnits:Time)*j.s.Q*j.s.high := by
    unfold attribSpan destruction tau attribUnits
    push_cast
    ring
  unfold bandStart traceEnd halfRead
  rw [span,show attribUnits=846302829 by decide]
  rw [add_assoc,add_assoc,←mul_assoc,←add_mul,←add_mul]
  refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
  exact_mod_cast (show 846302829*j.s.Q+(56000010+2400*j.s.Q) ≤ 1000000000*j.s.Q by
    have := (stages j.s).1; omega)

/-- Before the one-billion-M deadline, back up the stock itself.
Past it, apply the already paid SpentAfter at the broken Mark. -/
theorem spent_from (dry : j.clearBand o d v) (later : SpentAfter j o v)
    (columns : FarColumns j o X l v) (floor : 2*j.s.high ≤ l) (eq : l+2*j.s.high = z)
    (zd : z ≤ d) (near : d ≤ z+80*j.s.high) (body : Nineteen.cohort j.r j.h o z) :
    Spent (g:=g) j o (traceStart j.s d) v := by
  have short {x : ℤ} {t : Time} (lo : traceStart j.s d ≤ t) (tv : t ≤ v)
      (horizon : t ≤ traceEnd j.s d) (old : Stock j o x t (stepCost j.s)) : False :=
    no_stock (checked_from dry) columns floor eq zd near body lo tv horizon old
  intro t date x base old
  rcases le_or_gt t (traceEnd j.s d) with h|h
  · exact short date.1 date.2 h ⟨base,old⟩
  have due := band_fee j d
  have broken : BrokenRow j o d (bandStart j d) v := by
    refine ⟨dry,le_rfl,?_⟩
    intro dye mark
    obtain ⟨m,home,_⟩ := mark 0 (by have := (stages j.s).1;omega)
    have horizon : bandStart j d ≤ traceEnd j.s d := le_self_add.trans due
    have lo : traceStart j.s d ≤ bandStart j d :=
      add_le_add le_self_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
    refine short lo (horizon.trans (h.le.trans date.2)) horizon ⟨home,m.live,m.former,?_⟩
    exact m.age.trans (Nat.add_le_add_left (show 12000*j.s.Q ≤ stepCost j.s by unfold stepCost;omega) _)
  exact later _ _ broken t ⟨due.trans h.le,date.2⟩ x base old

end
end Gacs.Paper.Frontier.Cradle.Glass.Damage
