module

public import Race.Remnant
public import Gacs.Paper.Time19.PressureEngaged
public import Gacs.Paper.Time19.PressureFlagNow

/-! §§14.3, 14.4. A whole home past its count shows one stage, one size and one bit in all its cells, up to the end of
the stage: those of its center. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k : Address e.j.s} {q t : Time}

/-- What the center k records at q. -/
def tally (e : Round g) (c : ℤ) (k : Address e.j.s) (q : Time) : Stamp := stamp (col e.j c k.val q).core.val

theorem tally.again (ok : Ordered e c t) (core : stands e c k q) (qt : q ≤ t)
    (gate : (tally e c k q).gate ≤ datedAge e c k q + 1) (st : stands e c i t)
    (lo : datedAge e c k q ≤ datedAge e c i t) (hi : datedAge e c i t < (tally e c k q).limit) :
    tally e c i t = tally e c k q := by
  obtain ⟨f,book⟩ := ok.rules
  unfold tally at gate hi ⊢
  rw [book q qt k core] at gate hi ⊢
  rw [book t le_rfl i st]
  exact Stamp.persist lo hi gate

/-- The center tosses only at the start of a stage. -/
theorem tally.bit (ok : Ordered e c t) (seed : Seeded) (mid : k.val = center e.j.s) (core : stands e c k q) (qt : q ≤ t)
    (young : (tally e c k q).start < datedAge e c k q) (hi : datedAge e c k t < (tally e c k q).limit) :
    flag e c k t = flag e c k q := by
  by_contra diff
  obtain ⟨u,ut,pulse,since,_⟩ := tapRead seed ok.cap ok.clear mid qt core (Ne.symm diff)
  have qu : datedAge e c k q ≤ datedAge e c k u :=
    since.elim (agesForward seed (ut.trans ok.cap) (ok.clear.earlier ut) core) (fun h => (datedAge.eq h).ge)
  have later := agesForward seed ok.cap ok.clear pulse.1 ut
  obtain ⟨f,book⟩ := ok.rules
  unfold tally at young hi
  rw [book q qt k core] at young hi
  have same := (Stamp.forward qu (later.trans_lt hi)).1
  have low : (stamp (col e.j c k.val u).core.val).start < (col e.j c k.val u).core.val.age.val := by
    rw [book u ut k pulse.1,same]
    exact young.trans_le qu
  rw [Pressure.raw low] at low
  exact low.ne (congrArg Fin.val pulse.2.1.symm)

/-- All cells of a whole home show the stage, the size and the bit of the center, past the count. -/
theorem settled (ok : Ordered e c t) (seed : Seeded) (mid : k.val = center e.j.s) (core : stands e c k q) (qt : q ≤ t)
    (gate : (tally e c k q).gate ≤ datedAge e c k q + 1) (young : (tally e c k q).start < datedAge e c k q)
    (st : stands e c i t) (lo : datedAge e c k q + dist e.j i ≤ datedAge e c k t)
    (hi : datedAge e c k t < (tally e c k q).limit) :
    face e c i t = ⟨datedAge e c i t,(tally e c k q).start,(tally e c k q).limit,(tally e c k q).width,flag e c k q⟩ ∧
      datedAge e c k q ≤ datedAge e c i t ∧ datedAge e c i t ≤ datedAge e c k t := by
  have now := ok.clear.stay seed ok.cap core qt le_rfl
  obtain ⟨z,label,_,below,above⟩ := centerAge seed ok.cap ok.clear (ok.paired t le_rfl) st
  obtain rfl : z = k := Subtype.ext (label.trans mid.symm)
  have same : drift e.j.s i = dist e.j i := congrArg Int.toNat (Int.abs_eq_natAbs _)
  have low : datedAge e c z q ≤ datedAge e c i t := by omega
  have mine := tally.again ok core qt gate st low (below.trans_lt hi)
  have his := tally.again ok core qt gate now (by omega) hi
  have rough : rawStamp (col e.j c i.val t).core.val = tally e c z q := by
    rw [←mine]
    refine (Pressure.raw ?_).symm
    change (tally e c i t).start < datedAge e c i t
    rw [mine]; omega
  refine ⟨Face.ext rfl (congrArg Stamp.start rough) (congrArg Stamp.limit rough) (congrArg Stamp.width rough) ?_,low,below⟩
  refine (flagNow seed ok mid now st ?_).trans (tally.bit ok seed mid core qt young hi)
  change (tally e c z t).start + drift e.j.s i < _
  rw [his]; omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.settled
