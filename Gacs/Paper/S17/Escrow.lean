module

public import Gacs.Paper.S17.DoomStone
public import Gacs.Paper.S17.GermCut

/-! §17.2 → first-loss timing. A genuine unexposed 14.22 write restarts the full two-phase Die service, leaving more than the 160 upper periods reserved for a meeting. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Control
variable {s : Level} {i : Ten.Input (Control.S s)} {w : Control.D s}

/-- Every supported internal edge of an unexposed member
is adequate for Purge too. The contrary straddling case
would require an age-zero nonmember on the younger side. -/
theorem watched_member (m : i.center.2.kind = .member)
    (calm : ¬anyExposed (Control.read i)) :
    braced (Control.cells i) := by
  intro r
  by_cases e : endCell r (cells i).center.toHead
  · exact .inr e
  have q : paired (cells i) r := by
    by_contra no
    apply calm
    refine ⟨r,?_,no,?_⟩
    · change i.center.2.kind.live
      rw [m]
      trivial
    change ¬legitimate (cells i).center r
    have k : (cells i).center.kind = .member := m
    simp [legitimate,k,Kind.extension,e]
  refine .inl ⟨q,?_⟩
  intro cut
  by_contra bad
  have y : ((cells i).side r).age.val < s.U-1 := by
    have long := Fifteen.long_age s
    rw [cut.1]
    omega
  exact missed i.center.2.core.property (i.side r).2.core.property m bad y e q.2

/-- The unexposed call that can first set Decay at a higher
sibling resets the whole death timer, regardless of previous
count and direction. -/
theorem reset_paid (f : Control.Follows i w) (m : i.center.2.kind = .member)
    (y : w.kind = .member) (calm : ¬anyExposed (Control.read i)) :
    Fourteen.left w.death = 264 := by
  have live : i.center.2.kind.live := by rw [m];trivial
  have now : w.kind.live := by rw [y];trivial
  have ca := no_call m (watched_member m calm)
  have a := (f.survivor live now).1
  rw [timerOut,ite_eq_right ca] at a
  rw [←Option.some.inj a]
  rfl

end
end Gacs.Paper.Seventeen
