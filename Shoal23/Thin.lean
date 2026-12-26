module

public import Shoal23.Entry
public import Gacs.Paper.Gap15.ClockIsland

/-! The existing arm guard gives the smaller spatial estimate directly
from the removed island, without changing the guard or its dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {r₀ : Time}

theorem shifted_hit (paid : j.protectedBand o r₀ a b)
    (first : j.strike o a b x u) (second : j.strike o a b y v) :
    Restore.near (9*(j.s.B:ℤ)+2*((j.s.B:ℤ)/2)-(j.s.B:ℤ)/2) x y := by
  obtain ⟨inside,lo,hi,hit⟩ := first
  obtain ⟨where₂,left,right,other⟩ := second
  obtain ⟨time,seen⟩ := paid _ inside _ lo hi
  have dates := common_time time (paid _ where₂ _ left right).1
  have close : Restore.near (Ten.grip (j.s.next.B:ℤ)) x y := by
    unfold reach at inside where₂
    unfold Restore.near Ten.grip;omega
  have cut : ¬ Nineteen.marked j.s j.L j.h x u :=
    fun w => seen ((marked_iff j.r j.h x u).mpr w)
  have own : Ten.point x u ∈ Ten.damage j.L.L.bad j.h := (Ten.damage_iff ..).mpr hit
  obtain ⟨I,island,base⟩ := Ten.removed_island own cut
  have adj : Ten.point y v ∈ I := by
    refine (Ten.far_iff ..).mp island.2.2 _ base _ ((Ten.damage_iff ..).mpr other) ⟨close,?_⟩
    change Ten.within (5*(Eleven.upper j.s.plan.R (j.s.n + 1) : ℝ)) (-(u:ℝ)) (-(v:ℝ))
    change Ten.within (5*((Eleven.upper j.s.plan.R (j.s.n + 1) : Time):ℝ)) (-(u:ℝ)) (-(v:ℝ)) at dates
    rwa [NNReal.coe_natCast] at dates
  exact island.2.1.2 _ base _ adj

end Stage

namespace Cradle.Glass.Shoal

theorem thin_at {g : Goal} {j : MachineStage g} {e : j.New} (r : Soundings.Row j e) : Thin r :=
  fun _ _ _ _ hit hit' => j.shifted_hit (watched r) hit hit'

end Cradle.Glass.Shoal

end
end Gacs.Paper.Frontier
