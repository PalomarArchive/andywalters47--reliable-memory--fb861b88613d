module

public import Gacs.Paper.Gap15.ClockVoteConflict

/-! G · §16.4 → §§19–20. If all but one of a pitch’s three rounds report the same vacancy at every effective read, any directly decided retirement bit has that value. Transfer across a boundary is treated separately. The discarded round may vary with the site and call. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

variable {panel : Panel j} {out : Bool}

def sound (j : Stage p e) (panel : Panel j) (x : ℤ) (a b : Time) (d : Bool) :=
  ∀ l m, a < l → m ≤ b → PhysicalRead j.A x l m →
    ageAt j x l+1 = j.s.process → ageAt j x m = j.s.process →
    ∃ bad : Fin 3, ∀ i, i ≠ bad → panel (j.h x l) i = d

theorem decided.agree (h : decided j panel x a b out)
    (good : sound j panel x a b d) : out = d := by
  obtain ⟨l,m,u,v,start,stop,s⟩ := h
  obtain ⟨bad,ok⟩ := good l m start (s.order.trans (s.second.call.before.le.trans stop))
    s.first.call s.first.phase s.first.rise
  obtain ⟨i,keep,win⟩ := representative (panel (j.h x l)) bad
  exact (win.trans s.first.input).symm.trans (ok _ keep)

structure VerifiedSite (j : Stage p e) (panel : Panel j) (x : ℤ)
    (a b : Time) (d : Bool) : Prop where
  run : MemberRun j.A x a b
  safe : ∀ t ∈ Set.Icc a b, ageAt j x t < j.s.U-1
  early : ∀ t ∈ Set.Ico a b, ageAt j x t + 2 < j.s.U
  low : ageAt j x a + 1 < j.s.process
  high : j.s.process < ageAt j x b
  good : sound j panel x a b d

theorem retirement (law : readsFrom j panel) (site : VerifiedSite j panel x a b d) :
    bit j x b = d ∨ copied j x a b (bit j x b) :=
  (record law site.run site.safe site.early site.low site.high).imp_left fun h => h.agree site.good

end Ballot
end Stage

end
end Gacs.Paper.Frontier
